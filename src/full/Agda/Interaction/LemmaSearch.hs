{-# OPTIONS_GHC -Wunused-imports #-}
{-# LANGUAGE NondecreasingIndentation #-}
{-# LANGUAGE BangPatterns #-}

-- | Lemma search: a search engine over the definitions of the loaded
--   libraries, in the spirit of web search engines.
--
--   Unlike @search about@ (which keeps only the definitions that mention
--   all the given names exactly), every definition gets a score and the
--   best ones are listed, even when they match only part of the query or
--   match it only approximately.
--
--   1. /Documents./ Each definition that could be referred to from the
--      top level (see 'searchableNames') is a document with three fields:
--      the words of its name, the words of the names that occur in its type,
--      and the words of its module.  A name is cut into words at @-@, @_@
--      and @.@, between letters and symbols, and at camel case boundaries:
--      @m≤n⇒m≤n+o@ gives @m@, @≤@, @n@, @⇒@, @+@, @o@ (and the whole name),
--      @+-comm@ gives @+@ and @comm@, @isEquivalence@ gives @is@ and
--      @equivalence@.  Case is ignored.
--
--   2. /Query./ The query is cut into words in the same way.  Each word is
--      expanded into the words of the vocabulary that are close to it: the
--      word itself, words that it is a prefix of (@distrib@ for
--      @distribˡ@), abbreviations of it (@comm@ for @commutative@), words
--      that contain it, words at a small edit distance (typos), and a few
--      synonyms (@<=@ for @≤@, @plus@ for @+@, ...).  Each expansion has a
--      similarity between 0 and 1.
--
--   3. /Score./ For each query word, a document gets the best
--      @field weight × similarity × idf@ over its words, where the
--      /inverse document frequency/ @idf@ makes rare words count more than
--      common ones (@≡@, @Level@).  The scores of the query words are added
--      up and multiplied by the square of the proportion of query words
--      that matched, so that the documents matching the whole query come
--      first, but partial matches are still listed.
--
--   4. /Shape./ When the query can be read as a type (its unknown
--      identifiers being bound as variables: @a + b ≡ b + a@ is read as
--      @(a b : ℕ) → a + b ≡ b + a@), the summary of its conclusion (as in
--      "Agda.Interaction.LibrarySearch") is compared to the summaries of
--      the conclusions of the definitions, which get a bonus when they
--      have the same shape.
--
--   The documents of the imported modules are kept from one search to the
--   next, as long as the same modules are loaded.

module Agda.Interaction.LemmaSearch
  ( lemmaSearch
  ) where

import Prelude hiding (null)
import Agda.Utils.Null (null)

import Control.Monad
import Control.Monad.Except (catchError)
import Control.Monad.IO.Class (liftIO)

import Data.Array (Array, array, listArray, (!))
import Data.Char
import Data.Function (on)
import Data.HashMap.Strict qualified as HMap
import Data.IntMap.Strict qualified as IntMap
import Data.IORef
import Data.List (sortBy, dropWhileEnd)
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Ord (comparing, Down(..))
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T

import System.IO.Unsafe (unsafePerformIO)

import Agda.Interaction.Base (Rewrite)
import Agda.Interaction.BasicOps (normalForm, parseExpr, parseName)
import Agda.Interaction.LibrarySearch
  (searchableNames, KTree(..), Key(..), termKey, keyDepth, isTrivialKey)
import Agda.Interaction.Response.Base (LemmaHit(..))

import Agda.Syntax.Abstract.Name
import Agda.Syntax.Common.Aspect (rangeDefinitionSite)
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Common.Pretty qualified as P
import Agda.Syntax.Internal
import Agda.Syntax.Literal (Literal(LitNat))
import Agda.Syntax.Position (noRange)
import Agda.Syntax.Scope.Base (ResolvedName(UnknownName))
import Agda.Syntax.Scope.Monad (resolveName)
import Agda.Syntax.Translation.ConcreteToAbstract (concreteToAbstract_)
import Agda.Syntax.Internal.Names (namesIn)

import Agda.TypeChecking.Monad
import Agda.TypeChecking.Pretty (prettyTCM)
import Agda.TypeChecking.Reduce (instantiateFull)
import Agda.TypeChecking.Rules.Term (isType_)
import Agda.TypeChecking.Substitute (TelV(..))
import Agda.TypeChecking.Telescope (telView)

import Agda.Utils.DocTree (renderToTree)
import Agda.Utils.Hash (Hash)
import Agda.Utils.Impossible (catchImpossible)
import Agda.Utils.Size (size)

------------------------------------------------------------------------
-- * Documents
------------------------------------------------------------------------

data Entry = Entry
  { eName     :: !QName
  , eWhole    :: !Text    -- ^ The name, without its outer underscores.
  , eNameToks :: [Text]   -- ^ Words of the name.
  , eTypeToks :: [Text]   -- ^ Words of the names in the type.
  , eModToks  :: [Text]   -- ^ Words of the module.
  , eKey      :: KTree    -- ^ Summary of the conclusion of the type.
  }

-- | The documents of the imported definitions, valid for the loaded
--   modules with the given hashes.
type Cache = (Map.Map TopLevelModuleName Hash, HMap.HashMap QName (Maybe Entry))

{-# NOINLINE entryCache #-}
entryCache :: IORef Cache
entryCache = unsafePerformIO $ newIORef (Map.empty, HMap.empty)

-- | The document of a definition, if it is worth showing.
mkEntry :: QName -> TCM (Maybe Entry)
mkEntry q = (`catchError` \ _ -> return Nothing) $ getConstInfo' q >>= \case
  Left _    -> return Nothing
  Right def
    | generated (theDef def) || hidden -> return Nothing
    | otherwise -> do
      key <- conclusionKey (defType def)
      return $ Just Entry
        { eName     = q
        , eWhole    = T.pack $ map toLower $ dropWhileEnd (== '_') $ dropWhile (== '_') x
        , eNameToks = nameTokens x
        , eTypeToks = List.nub $ concatMap (nameTokens . shortName)
                        [ c | c <- Set.toList (namesIn (defType def) :: Set QName), c /= q ]
        , eModToks  = List.nub $ concatMap (nameTokens . prettyShow) $
                        mnameToList (qnameModule q)
        , eKey      = key
        }
  where
  x      = shortName q
  hidden = null x || take 1 x == "." || isExtendedLambdaName q
  generated = \case
    d@Function{}      -> isExtendedLambda d || isWithFunction d
    PrimitiveSort{}   -> True
    GeneralizableVar{}-> True
    DataOrRecSig{}    -> True
    _                 -> False

-- | The summary of the conclusion of a type (without its Π-binders).
conclusionKey :: Type -> TCM KTree
conclusionKey t = handle $ localTCState $ do
  TelV tel core <- telView t
  core <- instantiateFull core
  z <- getBuiltinName' builtinZero
  s <- getBuiltinName' builtinSuc
  let !key = natLiterals z s $ termKey (size tel) keyDepth (unEl core)
  return key
  where
  handle m = (m `catchError` \ _ -> return KAny)
             `catchImpossible` \ _ -> return KAny

-- | Write the natural numbers of a summary as literals, so that @zero@
--   and @0@ (or @suc zero@ and @1@) are the same.
natLiterals :: Maybe QName -> Maybe QName -> KTree -> KTree
natLiterals z s = go
  where
  go KAny = KAny
  go (KNode (KCon c) [])
    | Just c == z = KNode (KLit (LitNat 0)) []
  go (KNode (KCon c) [t])
    | Just c == s, KNode (KLit (LitNat n)) [] <- go t = KNode (KLit (LitNat (n + 1))) []
  go (KNode k ts) = KNode k (map go ts)

-- | How well the summary of the conclusion of a lemma matches the one of
--   the query: the number of nodes that are the same, minus a penalty for
--   the nodes of the lemma where the query has a variable.
keyScore :: KTree -> KTree -> Maybe Double
keyScore = go
  where
  go KAny KAny = Just 0.5
  go KAny _    = Just 0            -- The lemma is more general.
  go c    KAny = Just (- 0.3 * fromIntegral (nodes c))
  go (KNode k ts) (KNode k' ts')
    | k == k', length ts == length ts' = (1 +) . sum <$> zipWithM go ts ts'
    | otherwise                        = Nothing
  nodes KAny         = 0 :: Int
  nodes (KNode _ ts) = 1 + sum (map nodes ts)

-- | Read the query as a type, if it is one, and summarise its conclusion.
--   The unknown identifiers of the query (@a@ and @b@ in @a + b ≡ b + a@)
--   are bound as variables.  Returns the summary, the type as it is
--   printed, and the variables.
queryKey :: String -> TCM (Maybe (KTree, String, [String]))
queryKey s = handle $ localTCState $ do
  _ <- parseExpr noRange s
  -- The words of the query that look like variables and are not in scope.
  let idents = List.nub
        [ w | w <- words $ map (\ c -> if c `elem` ("(){}" :: String) then ' ' else c) s
            , (c : _) <- [w], isAlpha c, all (\ c -> isWordChar c || c == '_') w ]
  unknown <- flip filterM idents $ \ w -> do
    x <- parseName noRange w
    resolveName x <&> \case
      UnknownName -> True
      _           -> False
  let binders = concat [ "(" ++ x ++ " : _) " | x <- unknown ]
      s'      = if null unknown then s else binders ++ "→ " ++ s
  e' <- parseExpr noRange s'
  t  <- isType_ =<< concreteToAbstract_ e'
  key <- conclusionKey t
  shown <- unwords . words . prettyShow <$> prettyTCM t
  return $ case key of
    KAny                  -> Nothing
    KNode _ _ | trivial key -> Nothing
    _                     -> Just (key, shown, unknown)
  where
  handle m = (m `catchError` \ _ -> return Nothing)
             `catchImpossible` \ _ -> return Nothing
  -- A variable applied to arguments, or a lone sort, says nothing.
  trivial (KNode KSort []) = True
  trivial (KNode KLocal _) = True
  trivial _                = False

shortName :: QName -> String
shortName = prettyShow . nameConcrete . qnameName

------------------------------------------------------------------------
-- * Words
------------------------------------------------------------------------

-- | The words of a name (or of a word of the query), lower case, without
--   duplicates: the whole name, its parts between @-@, @_@ and @.@, and
--   their runs of letters (cut at camel case boundaries) and of symbols.
nameTokens :: String -> [Text]
nameTokens s = List.nub $ filter (not . T.null) $ map (T.pack . map toLower) $
  strip s : concatMap chunk (wordsBy isSep s)
  where
  strip = dropWhileEnd (== '_') . dropWhile (== '_')
  chunk c = c : concatMap camel (List.groupBy ((==) `on` isWordChar) c)
  camel w | all isWordChar w, length parts > 1 = parts
          | otherwise                          = [w]
    where parts = splitCamel w

isSep :: Char -> Bool
isSep c = c `elem` ("-_. \t" :: String)

isWordChar :: Char -> Bool
isWordChar c = isAlphaNum c || isMark c || c == '\''

-- | Cut a word before each upper case letter that follows a lower case one.
splitCamel :: String -> [String]
splitCamel = go []
  where
  go acc (a : b : cs) | isLower a && isUpper b = reverse (a : acc) : go [] (b : cs)
  go acc (a : cs)                              = go (a : acc) cs
  go acc []                                    = [ reverse acc | not (null acc) ]

wordsBy :: (a -> Bool) -> [a] -> [[a]]
wordsBy p xs = case dropWhile p xs of
  [] -> []
  ys -> let (w, rest) = break p ys in w : wordsBy p rest

-- | The words of the query.  Single ASCII letters (variable names, as in
--   @a + b ≡ b + a@) are left out, unless the query has nothing else.
queryTerms :: String -> [Text]
queryTerms s
  | null significant = List.nub terms
  | otherwise        = List.nub significant
  where
  ws    = words $ map (\ c -> if c `elem` ("(){}[],;" :: String) then ' ' else c) s
  terms = concatMap (\ w -> maybe (nameTokens w) (pure . T.pack) $ lookup w asciiSymbols) ws
  significant = filter (\ t -> not (T.length t == 1 && isAscii (T.head t) && isLetter (T.head t))) terms

-- | ASCII spellings of symbols, replaced in the query.
asciiSymbols :: [(String, String)]
asciiSymbols =
  [ ("<=", "≤"), (">=", "≥"), ("->", "→"), ("=>", "⇒"), ("==", "≡")
  , ("/=", "≢"), ("<->", "↔"), ("<=>", "⇔"), ("\\/", "∨"), ("/\\", "∧")
  , ("~", "¬"), ("o", "∘") ]

-- | Words that can stand for other words of the vocabulary.
synonyms :: Text -> [Text]
synonyms t = maybe [] (map T.pack) $ lookup (T.unpack t) table
  where
  table =
    [ ("plus", ["+"]), ("add", ["+"]), ("addition", ["+"]), ("sum", ["+", "⊎", "∑"])
    , ("times", ["*"]), ("mul", ["*"]), ("mult", ["*"]), ("multiplication", ["*"])
    , ("minus", ["∸", "-"]), ("monus", ["∸"]), ("sub", ["∸", "-"])
    , ("le", ["≤"]), ("leq", ["≤"]), ("lt", ["<"]), ("ge", ["≥"]), ("gt", [">"])
    , ("eq", ["≡"]), ("equal", ["≡"]), ("equality", ["≡"]), ("neq", ["≢"])
    , ("nat", ["ℕ"]), ("int", ["ℤ"]), ("integer", ["ℤ"]), ("rational", ["ℚ"]), ("real", ["ℝ"])
    , ("and", ["×", "∧"]), ("product", ["×", "∏"]), ("pair", ["×", "Σ"])
    , ("or", ["⊎", "∨"]), ("either", ["⊎"]), ("not", ["¬"]), ("negation", ["¬"])
    , ("empty", ["⊥"]), ("bot", ["⊥"]), ("bottom", ["⊥"]), ("absurd", ["⊥"])
    , ("top", ["⊤"]), ("unit", ["⊤"])
    , ("compose", ["∘"]), ("composition", ["∘"]), ("append", ["++"]), ("concat", ["++"])
    , ("iff", ["⇔", "↔"]), ("implies", ["⇒", "→"]), ("sigma", ["Σ"]), ("exists", ["∃", "Σ"])
    , ("forall", ["∀"]), ("cons", ["∷"]), ("member", ["∈"]), ("in", ["∈"]), ("elem", ["∈"])
    , ("subset", ["⊆"]), ("union", ["∪"]), ("intersection", ["∩"])
    , ("successor", ["suc"]), ("zero", ["zero", "0"]), ("one", ["1"])
    , ("commutative", ["comm"]), ("commutativity", ["comm"])
    , ("associative", ["assoc"]), ("associativity", ["assoc"])
    , ("distributive", ["distrib"]), ("transitive", ["trans"]), ("symmetric", ["sym"])
    , ("reflexive", ["refl"]), ("injective", ["inj"]), ("monotone", ["mono"])
    , ("monotonic", ["mono"]), ("identity", ["identity", "id"]), ("inverse", ["inverse", "inv"])
    , ("cancel", ["cancel"]), ("cancellation", ["cancel"])
    ]

------------------------------------------------------------------------
-- * Similarity
------------------------------------------------------------------------

-- | How close a word of the vocabulary is to a word of the query, between
--   0 (unrelated) and 1 (the same).
similarity :: Text -> Text -> Double
similarity q t
  | q == t                                    = 1
  | lq >= 2, q `T.isPrefixOf` t               = 0.7 + 0.25 * ratio lq lt
  | lt >= 3, lq >= 4, t `T.isPrefixOf` q      = 0.55 + 0.25 * ratio lt lq   -- abbreviation
  | lq >= 3, q `T.isInfixOf` t                = 0.45 + 0.2 * ratio lq lt
  | k > 0, abs (lq - lt) <= k
  , let d = editDistance (T.unpack q) (T.unpack t)
  , d <= k                                    = 0.65 - 0.15 * fromIntegral (d - 1)
  | otherwise                                 = 0
  where
  lq = T.length q
  lt = T.length t
  k | lq >= 8   = 2
    | lq >= 4   = 1
    | otherwise = 0
  ratio a b = fromIntegral a / fromIntegral (max 1 b)

-- | Optimal string alignment distance (Levenshtein with transpositions).
editDistance :: String -> String -> Int
editDistance a b = d m n
  where
  m  = length a
  n  = length b
  aa = listArray (1, m) a
  ba = listArray (1, n) b
  tbl :: Array (Int, Int) Int
  tbl = array ((0, 0), (m, n)) [ ((i, j), f i j) | i <- [0 .. m], j <- [0 .. n] ]
  d i j = tbl ! (i, j)
  f 0 j = j
  f i 0 = i
  f i j
    | i > 1, j > 1, aa ! i == ba ! (j - 1), aa ! (i - 1) == ba ! j
                = min base (d (i - 2) (j - 2) + 1)
    | otherwise = base
    where
    cost = if aa ! i == ba ! j then 0 else 1
    base = minimum [ d (i - 1) j + 1, d i (j - 1) + 1, d (i - 1) (j - 1) + cost ]

------------------------------------------------------------------------
-- * Search
------------------------------------------------------------------------

nameWeight, typeWeight, moduleWeight, shapeWeight :: Double
nameWeight   = 3.0
typeWeight   = 1.6
moduleWeight = 0.6
shapeWeight  = 6.0

-- | The best match of a query word in a document.
data Match = Match
  { mScore :: !Double
  , mWord  :: !Text    -- ^ The closest word of the document,
  , mSim   :: !Double  -- ^ and its similarity.
  }

-- | Keep the best score, and the closest word.
combine :: Match -> Match -> Match
combine a b = Match
  { mScore = max (mScore a) (mScore b)
  , mWord  = if mSim a >= mSim b then mWord a else mWord b
  , mSim   = max (mSim a) (mSim b)
  }

-- | Search for lemmas.  Runs in the current scope (the caller should set
--   the scope of the top level), and returns at most the given number of
--   hits, best first, together with the number of definitions that match
--   the query at all, and the type that the query was read as, if any.
lemmaSearch :: Rewrite -> Int -> String -> TCM ([LemmaHit], Int, Maybe String)
lemmaSearch norm limit query = do
  qread <- if null (queryTerms query) then return Nothing else queryKey query
  let qkey  = (\ (k, _, _) -> k) <$> qread
      qvars = maybe [] (\ (_, _, xs) -> map (T.pack . map toLower) xs) qread
      -- The variables of the query are not words to look for.
      terms0 = case filter (`notElem` qvars) (queryTerms query) of
        [] -> queryTerms query
        ts -> ts
  if null terms0 then return ([], 0, Nothing) else do
  scope   <- getScope
  names   <- searchableNames scope Nothing
  entries <- documents (map fst names)
  let inScope = HMap.fromList names
      docs    = [ (e, HMap.lookupDefault False (eName e) inScope) | e <- entries ]
      n       = length docs

      -- Document frequencies.
      df :: HMap.HashMap Text Int
      df = HMap.fromListWith (+)
        [ (t, 1) | (e, _) <- docs
                 , t <- List.nub (eNameToks e ++ eTypeToks e ++ eModToks e) ]
      idf t = let d = fromIntegral (HMap.lookupDefault 0 t df)
              in log (1 + (fromIntegral n - d + 0.5) / (d + 0.5))

      -- Short ASCII words that appear nowhere (@xs@, @f@) are variable
      -- names, unless there is nothing else.
      variableLike t = T.length t <= 2 && T.all (\ c -> isAscii c && isLetter c) t
                       && not (HMap.member t df)
      terms = case filter (not . variableLike) terms0 of
        [] -> terms0
        ts -> ts

      -- The expansions of each query word: vocabulary word ↦ [(query word, sim, weight)].
      -- An approximate match never weighs more than the word of the query
      -- itself would (if it is a word of the vocabulary): otherwise, rare
      -- words that merely contain a query word would come first.
      expansions :: HMap.HashMap Text [(Int, Double, Double)]
      expansions = HMap.fromListWith (++)
        [ (t, [(i, s, s * w)])
        | (i, q) <- zip [0 ..] terms
        , let cap = if HMap.member q df then idf q else 1 / 0
        , (t, s) <- expand q
        , let w = if s >= 1 then idf t else min (idf t) cap ]
      expand q = take 80 $ sortBy (comparing (Down . snd)) $ HMap.toList $
        HMap.fromListWith max $
          [ (t, s) | t <- HMap.keys df, let s = similarity q t, s >= 0.4 ] ++
          [ (t, 0.85) | t <- synonyms q, HMap.member t df ]

      nterms = length terms
      qwords = [ T.pack $ map toLower $ dropWhileEnd (== '_') $ dropWhile (== '_') w
               | w <- words query ]
      -- The query as a name: its words glued together, or joined by
      -- hyphens (@≤ trans@ for @≤-trans@).
      wholeQs = List.nub [ T.concat qwords, T.intercalate "-" qwords ]
      wholeL  = T.length (head' wholeQs)
      head' (x : _) = x
      head' []      = T.empty

      -- Bonus when the name is (close to) the whole query.
      nameBonus e
        | x `elem` wholeQs                                  = 3
        | any close wholeQs                                 = 1.8
        | wholeL >= 3, any (`T.isPrefixOf` x) wholeQs       = 1.3
        | otherwise                                         = 1
        where
        x = eWhole e
        close w = let k = if T.length w >= 8 then 2 else if T.length w >= 4 then 1 else 0
                  in k > 0 && abs (T.length w - T.length x) <= k
                     && editDistance (T.unpack w) (T.unpack x) <= k

      score (e, sc) =
        let field w toks best = foldl' (\ m t ->
              case HMap.lookup t expansions of
                Nothing -> m
                Just es -> foldl' (\ m' (i, s, v) ->
                  IntMap.insertWith combine i (Match (w * v) t s) m') m es) best toks
            best = field moduleWeight (eModToks e) $
                   field typeWeight (eTypeToks e) $
                   field nameWeight (eNameToks e) IntMap.empty
            coverage = fromIntegral (IntMap.size best) / fromIntegral nterms
            lenNorm  = 1 / (1 + 0.04 * fromIntegral (length (eNameToks e))
                              + 0.015 * fromIntegral (length (eTypeToks e)))
            scopeB   = if sc then 1.3 else 1
            text     = sum (map mScore $ IntMap.elems best)
                       * coverage * coverage * lenNorm * nameBonus e
            shape    = case qkey of
              Just k | not (isTrivialKey Nothing (eKey e))
                     , Just m <- keyScore (eKey e) k, m > 0 -> Just m
              _ -> Nothing
            total    = (text + maybe 0 (shapeWeight *) shape) * scopeB
        in (total, (best, shape))

      ranked = sortBy (comparing (\ (s, _, (e, _)) -> (Down s, T.length (eWhole e))))
        [ (s, info, d) | d <- docs, let (s, info) = score d, s > 0 ]

  reportSLn "interaction.lemma-search" 10 $ unwords
    [ "Lemma search:", show n, "documents,", show (length ranked), "hits for", show terms
    , if null qkey then "" else "(and the shape of the query)" ]
  hits <- fmap catMaybes $ forM (take limit ranked) $ \ (_, info, (e, sc)) ->
    renderHit norm terms info e sc
  return (hits, length ranked, (\ (_, t, _) -> t) <$> qread)

-- | The documents of the given definitions.  Those of imported modules
--   are cached.
documents :: [QName] -> TCM [Entry]
documents qs = do
  local   <- useTC $ stSignature . sigDefinitions
  visited <- getVisitedModules
  let key = Map.map (iFullHash . miInterface) visited
  (key0, cache0) <- liftIO $ readIORef entryCache
  let cache1 = if key == key0 then cache0 else HMap.empty
  (es, cache) <- foldM (\ (acc, cache) q ->
      if HMap.member q local then do
        e <- mkEntry q
        return (e : acc, cache)
      else case HMap.lookup q cache of
        Just e  -> return (e : acc, cache)
        Nothing -> do
          e <- mkEntry q
          return (e : acc, HMap.insert q e cache))
    ([], cache1) qs
  liftIO $ writeIORef entryCache (key, cache)
  return $ catMaybes es

renderHit :: Rewrite -> [Text] -> (IntMap.IntMap Match, Maybe Double) -> Entry -> Bool -> TCM (Maybe LemmaHit)
renderHit norm terms (best, shape) e sc = (`catchError` \ _ -> return Nothing) $ do
  let q = eName e
  def <- getConstInfo q
  t   <- normalForm norm (defType def) :: TCM Type
  tyDoc   <- inTopContext $ prettyTCM t
  nameDoc <- prettyTCM q
  let site  = rangeDefinitionSite (nameBindingSite (qnameName q))
      notes = [ "type has the shape of the query" | Just _ <- [shape] ] ++ catMaybes
        [ case IntMap.lookup i best of
            Nothing -> Just $ "no match for " ++ T.unpack w
            Just m | mSim m < 1 -> Just $ T.unpack w ++ " ≈ " ++ T.unpack (mWord m)
                   | otherwise  -> Nothing
        | (i, w) <- zip [0 ..] terms ]
  return $ Just LemmaHit
    { lemmaName    = renderToTree $ P.annotate site nameDoc
    , lemmaType    = renderToTree tyDoc
    , lemmaModule  = prettyShow (qnameModule q)
    , lemmaInScope = sc
    , lemmaNotes   = notes
    }
