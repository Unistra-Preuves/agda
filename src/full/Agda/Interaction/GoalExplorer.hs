{-# LANGUAGE RankNTypes #-}

-- | Goal explorer: show the type of a goal (and of its context) as a
--   tree that the user unfolds name by name.
--
--   Clicking on (or naming) an occurrence of a defined name in a node
--   adds children under that node:
--
--   * a record type @R ps@: its constructor and its fields, with their
--     types instantiated by the parameters @ps@ (later fields may
--     mention the earlier ones);
--
--   * a data type @D ps is@: its constructors, with their types
--     instantiated by the parameters @ps@;
--
--   * any other definition (function, projection, primitive,
--     postulate): its unfolding by one step, when it reduces, and its
--     type.
--
--   The explorer is stateless: a node is addressed by its path from the
--   roots, and Agda recomputes the nodes along the path at each request.
--   A path has the form @[r, o₁, c₁, …, oₖ, cₖ]@: root @r@ (0 is the goal
--   type, the following ones the variables of the context, outermost
--   first), then for each step the occurrence @oᵢ@ that was unfolded and
--   the child @cᵢ@ that was chosen among those of the unfolding.
--
--   A request carries @[]@ (give the roots) or a node path followed by an
--   occurrence of that node (give the children of that occurrence).

module Agda.Interaction.GoalExplorer
  ( goalExplorer
  ) where

import Prelude hiding (null)

import Control.Monad
import Control.Monad.Except (catchError, throwError)
import Control.Monad.State (State, execState, modify, gets)

import Data.List qualified as List
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map

import Agda.Interaction.Base (Rewrite)
import Agda.Interaction.BasicOps (normalForm)
import Agda.Interaction.Response.Base (ExplorerItem(..))

import Agda.Syntax.Abstract.Name (nameIsRecordName)
import Agda.Syntax.Common
import Agda.Syntax.Common.Aspect (Aspects, DefinitionSite(..), definitionSite, rangeDefinitionSite)
import Agda.Syntax.Common.Pretty (Doc, prettyShow)
import Agda.Syntax.Common.Pretty qualified as P
import Agda.Syntax.Concrete.Name qualified as C
import Agda.Syntax.Internal
import Agda.Syntax.Translation.AbstractToConcrete (abstractToConcrete_)

import Agda.TypeChecking.Monad
import Agda.TypeChecking.Pretty (prettyTCM)
import Agda.TypeChecking.Pretty qualified as TCP
import Agda.TypeChecking.Reduce (instantiateFull, unfoldDefinitionStep)
import Agda.TypeChecking.Substitute
import Agda.TypeChecking.Telescope (piApplyM)

import Agda.Utils.DocTree (renderToTree, treeToTextWithAnn)
import Agda.Utils.Permutation (permute, takeP)
import Agda.Utils.Range qualified as R
import Agda.Utils.RangeMap qualified as RangeMap
import Agda.Utils.Size
import Agda.Utils.Null
import Agda.Utils.List1 qualified as List1

import Agda.Utils.Impossible

---------------------------------------------------------------------------
-- * Nodes

-- | Run a continuation on the term of a node, in the node's context
--   (which extends the context in which the node was built).
newtype Body = Body (forall a. (Term -> TCM a) -> TCM a)

-- | A node of the tree: a label (e.g. the name of a field) and possibly
--   a term (e.g. the type of the field).  Nodes without a term are notes.
data XNode = XNode
  { xLabel :: TCM Doc
  , xBody  :: Maybe Body
  }

noteNode :: String -> XNode
noteNode s = XNode (pure $ P.text s) Nothing

-- | A node whose term lives in the current context.
here :: TCM Doc -> TCM Term -> XNode
here l t = XNode l $ Just $ Body \ k -> k =<< t

---------------------------------------------------------------------------
-- * Occurrences of names in a term

data OccHead
  = ODef QName   -- ^ A defined name, applied to the eliminations.
  | OCon QName   -- ^ A constructor, applied to the eliminations.
  | OProj QName  -- ^ A projection.

data Occ = Occ
  { occBinders :: [(String, Dom Type)]
      -- ^ The binders (outermost first) under which the occurrence lies.
  , occHead    :: OccHead
  , occElims   :: Elims
  }

occName :: Occ -> QName
occName o = case occHead o of
  ODef f  -> f
  OCon c  -> c
  OProj p -> p

-- | Collect the occurrences of names in a term.  Returns the
--   occurrences and the tokens they print to, as indices into the
--   occurrences, in the order in which they are (expected to be)
--   printed: the parts of a mixfix operator applied to enough arguments
--   are interleaved with the arguments.
--
--   The first argument tells whether hidden arguments are printed.
collectOccs :: Bool -> Term -> ([Occ], [Int])
collectOccs impl t0 = (reverse os, reverse ts)
  where
    (os, ts, _) = execState (term [] t0) ([], [], 0)

    newOcc :: Occ -> State ([Occ], [Int], Int) Int
    newOcc o = do
      i <- gets \ (_, _, n) -> n
      modify \ (os, ts, n) -> (o : os, ts, n + 1)
      return i

    token :: Int -> State ([Occ], [Int], Int) ()
    token i = modify \ (os, ts, n) -> (os, i : ts, n)

    shown :: Arg a -> Bool
    shown a = impl || visible a

    term bs = \case
      Var _ es   -> elims bs es
      Def f es   -> app bs (ODef f) f es
      Con c _ es -> app bs (OCon $ conName c) (conName c) es
      Pi a b     -> do
        term bs (unEl $ unDom a)
        term (bs ++ [(absName b, a)]) (unEl $ unAbs b)
      Lam _ b    -> term (bs ++ [(absName b, __DUMMY_DOM__)]) (unAbs b)
      MetaV _ es -> elims bs es
      DontCare v -> term bs v
      Lit{}      -> pure ()
      Level{}    -> pure ()
      Sort{}     -> pure ()
      Dummy{}    -> pure ()

    elims bs = mapM_ \case
      Apply a       -> when (shown a) $ term bs (unArg a)
      Proj _ p      -> token =<< newOcc (Occ bs (OProj p) [])
      IApply _ _ r  -> term bs r

    app bs h f es = do
      i <- newOcc (Occ bs h es)
      let parts = case nameConcrete (qnameName f) of
            n@C.Name{} -> List1.toList (C.nameNameParts n)
            C.NoName{} -> []
          holes = length [ () | C.Hole <- parts ]
          noProj = null [ () | Proj{} <- es ]
          args = [ a | Apply a <- es, shown a ]
      if C.isOperator (nameConcrete $ qnameName f) && noProj && holes <= length args
        then do
          let go (C.Hole : ps) (a : as) = term bs (unArg a) >> go ps as
              go (C.Id _ : ps) as       = token i >> go ps as
              go _ as                   = mapM_ (term bs . unArg) as
          go parts args
        else token i >> elims bs es

-- | The definition site of a name, as the pretty printer annotates it.
siteKey :: QName -> Maybe (String, Int)
siteKey q = siteOf <$> definitionSite (rangeDefinitionSite $ nameBindingSite $ qnameName q)

siteOf :: DefinitionSite -> (String, Int)
siteOf s = (prettyShow (defSiteModule s), defSitePos s)

-- | Match the name tokens of a rendered document with the occurrences:
--   the @n@-th token with a given definition site is the @n@-th token
--   of the occurrences that has this site.  Returns @(from, to, occ)@.
matchSpans :: [Occ] -> [Int] -> RangeMap.RangeMap Aspects -> [(Int, Int, Int)]
matchSpans occs toks rm = go queues texts
  where
    occArr = Map.fromList (zip [0..] occs)
    queues :: Map (String, Int) [Int]
    queues = Map.fromListWith (flip (++))
      [ (k, [i]) | i <- toks, Just o <- [Map.lookup i occArr], Just k <- [siteKey (occName o)] ]
    -- Name tokens of the text, adjacent pieces with the same site merged.
    texts = merge
      [ (R.from r, R.to r, siteOf s) | (r, a) <- RangeMap.toList rm, Just s <- [definitionSite a] ]
    merge ((f, t, k) : (f', t', k') : xs) | t == f', k == k' = merge ((f, t', k) : xs)
    merge (x : xs) = x : merge xs
    merge []       = []
    go _ [] = []
    go qs ((f, t, k) : xs) = case Map.lookup k qs of
      Just (i : is) -> (f, t, i) : go (Map.insert k is qs) xs
      _             -> go qs xs

---------------------------------------------------------------------------
-- * Rendering

renderNode :: XNode -> TCM ExplorerItem
renderNode (XNode lbl Nothing) = do
  l <- lbl
  return $ ExplorerItem (renderToTree l) Nothing [] []
renderNode (XNode lbl (Just (Body enter))) = enter \ t -> do
  l    <- lbl
  t    <- instantiateFull t
  d    <- prettyTCM t
  impl <- showImplicitArguments
  let tree        = renderToTree d
      (_, rm)     = treeToTextWithAnn tree
      (occs, toks) = collectOccs impl t
      spans       = matchSpans occs toks rm
      used        = List.nub [ i | (_, _, i) <- spans ]
  names <- forM used \ i -> (i,) . prettyShow <$> abstractToConcrete_ (occName (occs !! i))
  return $ ExplorerItem (renderToTree l) (Just tree) spans names

---------------------------------------------------------------------------
-- * Children

-- | Run in the context of an occurrence.
underBinders :: [(String, Dom Type)] -> TCM a -> TCM a
underBinders bs m = foldr addContext m bs

-- | The children of an occurrence (in the occurrence's context).
occChildren :: Occ -> TCM [XNode]
occChildren o = case occHead o of
  OCon c  -> pure [ typeNode c ]
  OProj p -> pure [ typeNode p ]
  ODef f  -> do
    def <- getConstInfo f
    let args = [ a | Apply a <- occElims o ]
    case theDef def of
      Record{ recPars = np, recTel = tel, recFields = fs, recConHead = con } -> do
        let pars    = take np args
            missing = np - length pars
            entries = telToList (tel `apply` pars)
            (ps, fls) = splitAt missing entries
            field i fq e = XNode (prettyTCM (unDom fq) TCP.<+> ":") $ Just $ Body \ k ->
              addContext (telFromList $ ps ++ take i fls) $ k $ unEl $ snd $ unDom e
        return $
          XNode ("constructor" TCP.<+> prettyTCM (conName con)) Nothing :
          zipWith3 field [0..] fs fls
      Datatype{ dataPars = np, dataCons = cs } ->
        forM cs \ c -> do
          ty <- defType <$> getConstInfo c
          return $ here (prettyTCM c TCP.<+> ":") $ unEl <$> ty `piApplyM` take np args
      _ -> do
        r <- (Just <$> runReduceM (unfoldDefinitionStep (Def f []) f (occElims o)))
               `catchError` \ _ -> return Nothing
        let unfolding = case r of
              Just (YesReduction _ v) -> here (pure "≝") (pure v)
              _ -> noteNode "(does not unfold: stuck, abstract, opaque or postulated)"
        return [ unfolding, typeNode f ]
  where
    typeNode q = here (prettyTCM q TCP.<+> ":") (unEl . defType <$> getConstInfo q)

-- | Follow an occurrence of a node: its children, in its context.
withOccChildren :: Body -> Int -> ([XNode] -> TCM a) -> TCM a
withOccChildren (Body enter) i k = enter \ t -> do
  t    <- instantiateFull t
  impl <- showImplicitArguments
  let (occs, _) = collectOccs impl t
  case drop i occs of
    o : _ -> underBinders (occBinders o) $ k =<< occChildren o
    []    -> explorerError "This occurrence no longer exists: refresh the goal explorer."

---------------------------------------------------------------------------
-- * Roots

-- | Run in the context of a goal, with its type.
withGoal :: InteractionId -> (Type -> TCM a) -> TCM a
withGoal ii k = withInteractionId ii do
  mv <- lookupLocalMeta =<< lookupInteractionId ii
  withMetaInfo (getMetaInfo mv) case mvJudgement mv of
    HasType _ _ t -> do
      vs <- getContextArgs
      k =<< t `piApplyM` permute (takeP (size vs) $ mvPermutation mv) vs
    IsSort{} -> explorerError "The goal explorer needs a goal whose type is known."

-- | The roots: the goal type, then the variables of the context.
roots :: Rewrite -> Type -> TCM [XNode]
roots norm goal = do
  n    <- getContextSize
  vars <- fmap concat $ forM (reverse [0 .. n - 1]) \ i -> do
    x <- nameOfBV i
    if isNoName x || nameIsRecordName x then return [] else return
      [ here (prettyTCM x TCP.<+> ":") (unEl <$> (normalForm norm =<< typeOfBV i)) ]
  return $ here (pure "Goal :") (unEl <$> normalForm norm goal) : vars

---------------------------------------------------------------------------
-- * Entry point

-- | Answer a request of the goal explorer (see the module header).
goalExplorer :: Rewrite -> InteractionId -> [Int] -> TCM [ExplorerItem]
goalExplorer norm ii path = withGoal ii \ goal -> do
  rs <- roots norm goal
  case path of
    []      -> mapM renderNode rs
    r : rest -> case drop r rs of
      node : _ -> descend node rest
      []       -> gone
  where
    descend :: XNode -> [Int] -> TCM [ExplorerItem]
    descend node steps = case (xBody node, steps) of
      (Just b, [o])         -> withOccChildren b o $ mapM renderNode
      (Just b, o : c : more) -> withOccChildren b o \ cs -> case drop c cs of
        child : _ -> descend child more
        []        -> gone
      _ -> gone
    gone = explorerError "This node no longer exists: refresh the goal explorer."

explorerError :: String -> TCM a
explorerError = throwError . GenericException
