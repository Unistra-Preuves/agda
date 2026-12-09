-- | Progressive unfolding of a goal: the type of a goal (and those of
--   its context) in which the user unfolds definitions one step at a
--   time, where they want, and folds them back.
--
--   An unfolding replaces an occurrence @f es@ of a defined name, at
--   some position of a type, by its unfolding by one step (see
--   'unfoldDefinitionStep'), when it reduces.
--
--   The command is stateless: the client sends the unfoldings done so
--   far, as a list of batches of positions, oldest first, together with
--   an action; Agda replays the unfoldings, applies the action and sends
--   back the new list and the types.  A position is @r : p@: the root
--   @r@ (0 is the goal type, the following ones the types of the
--   variables of the context, outermost first) and the position @p@ of
--   the occurrence in the root, at the time of the unfolding (see
--   'collectOccs').  Unfoldings that no longer apply (after a reload)
--   are dropped.
--
--   Folding an occurrence removes the last unfolding whose result
--   contains the occurrence, together with the later unfoldings made
--   inside its result.

module Agda.Interaction.GoalUnfold
  ( goalUnfold
  ) where

import Prelude hiding (null)

import Control.Monad
import Control.Monad.Except (catchError)

import Data.List qualified as List
import Data.Maybe (isJust)

import Agda.Interaction.Base (Rewrite, UnfoldAction(..))
import Agda.Interaction.BasicOps (normalForm)
import Agda.Interaction.GoalExplorer
import Agda.Interaction.Response.Base (UnfoldItem(..))

import Agda.Syntax.Abstract.Name (nameIsRecordName)
import Agda.Syntax.Common
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Internal
import Agda.Syntax.Translation.AbstractToConcrete (abstractToConcrete_)

import Agda.TypeChecking.Monad
import Agda.TypeChecking.Pretty (prettyTCM)
import Agda.TypeChecking.Reduce (instantiateFull, unfoldDefinitionStep)
import Agda.TypeChecking.Substitute
import Agda.TypeChecking.Telescope (piApplyM, telViewUpTo, teleArgs)

import Data.Text qualified as Text

import Agda.Syntax.Common.Aspect (definitionSite)
import Agda.Utils.Range qualified as R
import Agda.Utils.RangeMap qualified as RangeMap
import Agda.Utils.Size

import Agda.Utils.DocTree (renderToTree, treeToTextWithAnn)
import Agda.Utils.Null

import Agda.Utils.Impossible

-- | A position: the root, then the position in it.
type Pos = [Int]

-- | Unfoldings done together.
type Batch = [Pos]

---------------------------------------------------------------------------
-- * Positions

-- | Change the subterm at a position, in its context.
atPos :: [Int] -> (Term -> TCM (Maybe Term)) -> Term -> TCM (Maybe Term)
atPos [] f t = f t
atPos (k : ks) f t = case t of
  Pi a b
    | k == 0 -> fmap (\ v -> Pi (fmap (v <$) a) b) <$> atPos ks f (unEl $ unDom a)
    | k == 1 -> fmap (\ v -> Pi a (fmap (v <$) b)) <$> under a b (atPos ks f $ unEl $ unAbs b)
  Lam i b
    | k == 0 -> fmap (\ v -> Lam i (v <$ b)) <$> under __DUMMY_DOM__ b (atPos ks f $ unAbs b)
  DontCare v
    | k == 0 -> fmap DontCare <$> atPos ks f v
  Var x es    -> fmap (Var x) <$> elimAt es
  Def g es    -> fmap (Def g) <$> elimAt es
  Con c i es  -> fmap (Con c i) <$> elimAt es
  MetaV m es  -> fmap (MetaV m) <$> elimAt es
  _           -> pure Nothing
  where
    elimAt es = case splitAt k es of
      (pre, Apply a : post)      -> fmap (\ v -> pre ++ Apply (v <$ a) : post) <$> atPos ks f (unArg a)
      (pre, IApply x y r : post) -> fmap (\ v -> pre ++ IApply x y v : post) <$> atPos ks f r
      _                          -> pure Nothing
    under :: Dom Type -> Abs b -> TCM c -> TCM c
    under d b m = case b of
      Abs x _ -> addContext (x, d) m
      NoAbs{} -> m

-- | Unfold the term by one step, if it is a defined name that reduces.
--   A function applied to fewer arguments than its clauses take is
--   η-expanded first: @f@ unfolds to @λ x → body@.
unfoldHere :: Term -> TCM (Maybe Term)
unfoldHere = \case
  Def f es -> step f es >>= \case
    Just v  -> return (Just v)
    Nothing -> etaUnfold f es `catchError` \ _ -> return Nothing
  _ -> return Nothing
  where
    step f es = do
      r <- (Just <$> runReduceM (unfoldDefinitionStep (Def f []) f es))
             `catchError` \ _ -> return Nothing
      case r of
        Just (YesReduction _ v) -> Just <$> instantiateFull v
        _                       -> return Nothing
    etaUnfold f es = do
      def <- getConstInfo f
      case theDef def of
        Function{ funClauses = cl : _, funProjection = Left _ }
          | Just args <- allApplyElims es
          , let n = length (namedClausePats cl) - length args
          , n > 0 -> do
              TelV tel _ <- telViewUpTo n =<< defType def `piApplyM` args
              if size tel < n then return Nothing else do
                v <- addContext tel $
                  step f (raise n es ++ map Apply (teleArgs tel))
                return $ teleLam tel <$> v
        _ -> return Nothing

-- | Unfold at a position of the roots.
unfoldAt :: [Term] -> Pos -> TCM (Maybe [Term])
unfoldAt ts = \case
  r : p | (pre, t : post) <- splitAt r ts ->
    fmap (\ t' -> pre ++ t' : post) <$> atPos p unfoldHere t
  _ -> return Nothing

-- | Does the term unfold at this position?
unfoldsAt :: [Int] -> Term -> TCM Bool
unfoldsAt p t = isJust <$> atPos p unfoldHere t

-- | Replay the unfoldings, dropping those that no longer apply.
replay :: [Term] -> [Batch] -> TCM ([Term], [Batch])
replay ts0 bs0 = do
  (ts, bs) <- foldM batch (ts0, []) bs0
  return (ts, reverse bs)
  where
    batch (ts, done) b = do
      (ts', ok) <- foldM step (ts, []) b
      return (ts', if null ok then done else reverse ok : done)
    step (ts, ok) p = unfoldAt ts p >>= \case
      Just ts' -> return (ts', p : ok)
      Nothing  -> return (ts, ok)

---------------------------------------------------------------------------
-- * Roots

-- | The roots, with their labels: the goal type, then the types of the
--   variables of the context (in the context of the goal).
roots :: Rewrite -> Type -> TCM [(String, Term)]
roots norm goal = do
  n    <- getContextSize
  vars <- fmap concat $ forM (reverse [0 .. n - 1]) \ i -> do
    x <- nameOfBV i
    if isNoName x || nameIsRecordName x then return [] else do
      l <- prettyShow <$> abstractToConcrete_ x
      t <- instantiateFull . unEl =<< normalForm norm =<< typeOfBV i
      return [(l, t)]
  g <- instantiateFull . unEl =<< normalForm norm goal
  return $ ("Goal", g) : vars

---------------------------------------------------------------------------
-- * Rendering

-- | Render a root: its occurrences that unfold and those that are in
--   the result of an unfolding (and can be folded).
renderRoot :: [Batch] -> Int -> (String, Term) -> TCM UnfoldItem
renderRoot bs r (l, t) = do
  d    <- prettyTCM t
  impl <- showImplicitArguments
  let tree         = renderToTree d
      (_, rm)      = treeToTextWithAnn tree
      (occs, toks) = collectOccs impl t
      spans        = matchSpans occs toks rm
      done         = concat bs
  spans' <- forM spans \ (from, to, i) -> do
    let o = occs !! i
    unf <- unfoldsAt (occPath o) t
    let fld = any (`List.isPrefixOf` (r : occPath o)) done
    return (from, to, i, unf, fld)
  return $ UnfoldItem l tree spans'

---------------------------------------------------------------------------
-- * Actions

-- | The position of an occurrence of a root, if any.
occPos :: Bool -> [Term] -> Int -> Int -> Maybe Occ
occPos impl ts r i = case drop r ts of
  t : _ | o : _ <- drop i (fst $ collectOccs impl t) -> Just o
  _ -> Nothing

-- | The outermost positions of a term at which it unfolds (those
--   that print, in the order in which they print).
outermost :: Bool -> Term -> TCM [[Int]]
outermost impl t = reverse <$> foldM pick [] occs
  where
    occs = [ o | o@Occ{ occHead = ODef{} } <- fst (collectOccs impl t) ]
    pick sel o
      | any (`List.isPrefixOf` occPath o) sel = return sel
      | otherwise = unfoldsAt (occPath o) t <&> \case
          True  -> occPath o : sel
          False -> sel
    m <&> f = fmap f m

-- | Apply an action.  Returns the new unfoldings and a message.
act :: Bool -> [String] -> [Term] -> [Batch] -> UnfoldAction -> TCM ([Batch], String)
act impl labels ts bs = \case
  UnfoldShow -> return (bs, "")
  UnfoldNamed l x k -> do
    -- The innermost variable of that name.
    let cands = [ i | (i, l') <- zip [0 :: Int ..] labels, i > 0, l' == l ]
        root | null l     = Just 0
             | null cands = Nothing
             | otherwise  = Just (last cands)
    case root of
      Nothing -> return (bs, "No variable " ++ l ++ " in the context.")
      Just r  -> namedOcc impl (ts !! r) x k >>= \case
        Nothing -> return (bs, "Could not find " ++ x ++ " in this type.")
        Just i  -> act impl labels ts bs (UnfoldOcc r i)
  UnfoldAll r -> case drop r ts of
    t : _ -> outermost impl t >>= \case
      [] -> return (bs, "Nothing more unfolds here (stuck, abstract, opaque, data or record types).")
      ps -> return (bs ++ [map (r :) ps], "Unfolded " ++ plural (length ps) "occurrence" ++ " by one step.")
    [] -> return (bs, "This type no longer exists: refresh.")
  UnfoldOcc r i -> case occPos impl ts r i of
    Nothing -> return (bs, "This occurrence no longer exists: refresh.")
    Just o  -> do
      x <- prettyShow <$> abstractToConcrete_ (occName o)
      unfoldAt ts (r : occPath o) >>= \case
        Just _  -> return (bs ++ [[r : occPath o]], "Unfolded " ++ x ++ ".")
        Nothing -> return (bs, x ++ " does not unfold" ++ why (occHead o) ++ ".")
  FoldOcc r i -> case occPos impl ts r i of
    Nothing -> return (bs, "This occurrence no longer exists: refresh.")
    Just o  -> do
      let q = r : occPath o
          -- The last unfolding whose result contains the occurrence.
          cands = [ (k, p) | (k, b) <- zip [0 :: Int ..] bs, p <- b, p `List.isPrefixOf` q ]
      case cands of
        [] -> return (bs, "This name does not come from an unfolding.")
        _  -> do
          let (k, p) = last cands
              keep j p' = j < k || (j > k && not (p `List.isPrefixOf` p'))
                          || (j == k && p' /= p)
              bs' = filter (not . null)
                      [ [ p' | p' <- b, keep j p' ] | (j, b) <- zip [0 ..] bs ]
          return (bs', "Folded.")
  FoldLast
    | null bs   -> return (bs, "Nothing to fold.")
    | otherwise -> return (init bs, "Folded the last unfolding.")
  where
    plural 1 w = "1 " ++ w
    plural n w = show n ++ " " ++ w ++ "s"
    why = \case
      OCon{}  -> " (a constructor)"
      OProj{} -> " (a projection of a term that does not reduce)"
      ODef{}  -> " (stuck, abstract, opaque, postulated, or a data or record type)"

-- | The occurrence of the @k@-th name (from 0) of the rendered term
--   that prints as @x@.
namedOcc :: Bool -> Term -> String -> Int -> TCM (Maybe Int)
namedOcc impl t x k = do
  d <- prettyTCM t
  let (txt, rm)    = treeToTextWithAnn (renderToTree d)
      s            = Text.unpack txt
      (occs, toks) = collectOccs impl t
      spans        = matchSpans occs toks rm
      names        = merge [ (R.from r, R.to r, si) | (r, a) <- RangeMap.toList rm
                                                    , Just si <- [definitionSite a] ]
      merge ((f, e, a) : (f', e', a') : more) | e == f', a == a' = merge ((f, e', a) : more)
      merge (y : more) = y : merge more
      merge []         = []
      same = [ f | (f, e, _) <- names, take (e - f) (drop f s) == x ]
  return case drop k same of
    f : _ -> case [ i | (f', _, i) <- spans, f' == f ] of
      i : _ -> Just i
      []    -> Nothing
    [] -> Nothing

---------------------------------------------------------------------------
-- * Entry point

-- | Answer a request (see the module header): the new unfoldings, the
--   roots, and a message for the user.
goalUnfold :: Rewrite -> InteractionId -> [Batch] -> UnfoldAction
           -> TCM ([Batch], [UnfoldItem], String)
goalUnfold norm ii bs0 action = withGoal ii \ goal -> do
  rs       <- roots norm goal
  impl     <- showImplicitArguments
  (ts, bs) <- replay (map snd rs) bs0
  (bs', msg) <- act impl (map fst rs) ts bs action
  (ts', bs'') <- if bs' == bs then return (ts, bs) else replay (map snd rs) bs'
  items <- zipWithM (renderRoot bs'') [0..] (zip (map fst rs) ts')
  return (bs'', items, msg)
