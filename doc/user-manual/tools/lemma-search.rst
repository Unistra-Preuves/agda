.. _lemma-search:

************
Lemma Search
************

The lemma search is a search engine for the definitions of the loaded
libraries.  Unlike :ref:`search-about`, which keeps only the definitions
that mention exactly the given names, it ranks every definition by how well
it matches the query, as a web search engine does: the definitions that
match the whole query come first, followed by those that match part of it
or match it only approximately.

Usage
=====

In Emacs, :kbd:`C-c C-x C-f` (``Cmd_lemma_search``) opens the buffer
``*Agda lemma search*``, by default in a frame of its own (a separate
window of the desktop; when Emacs runs in a terminal, a new terminal
window with an ``emacsclient`` connected to the same Emacs, as for the
:ref:`goal-explorer`).  Its first line is the query, typed with the Agda
input method (``\le`` for ``≤``, ``\bN`` for ``ℕ``, ``\==`` for ``≡``,
…); the best matches are listed below it, with their types and modules,
and updated as the query is typed.  With an active region, its text is
the initial query.

Examples of queries::

  + comm                      -- +-comm, +-∸-comm, +-commutativeMonoid, …
  commutative plus            -- the same, from English words
  ≤ trans                     -- ≤-trans, ≤-<-trans, …
  <= refl                     -- ASCII spellings of symbols
  lenght map                  -- typos are tolerated: length-map
  m ≤ m + n                   -- by the shape of the type: m≤m+n, m≤n+m, …
  length (xs ++ ys) ≡ length xs + length ys

Keys: :kbd:`RET` on a result (or :kbd:`mouse-2` on a name) goes to its
definition, in the window of the Agda file; :kbd:`RET` in the query
searches at once; :kbd:`TAB` and :kbd:`S-TAB` (or :kbd:`M-n` and
:kbd:`M-p`) move between the results; :kbd:`M-r` runs the search again
(after the file has been reloaded); :kbd:`C-c C-q` closes the search.

The customisation group ``agda2-lemma-search`` sets whether the search
has a frame of its own (``agda2-lemma-search-display``), the number of
results shown, the delay before a query is sent, and the normalisation of
the types shown.

How it works
============

1. **Documents.**  The definitions considered are those that
   :ref:`library-search` considers: the names in scope at the top level of
   the current module and the publicly exported definitions of every
   (transitively) imported module, even if they are not in scope (they
   are then marked *not in scope*).  Each one is described by the words
   of its name, the words of the names that occur in its type, and the
   words of its module.  A name is cut into words at ``-``, ``_`` and
   ``.``, between letters and symbols and at camel case boundaries:
   ``m≤n⇒m≤n+o`` gives ``m``, ``≤``, ``n``, ``⇒``, ``+`` and ``o``,
   ``isEquivalence`` gives ``is`` and ``equivalence``.  Case is ignored.

2. **Words of the query.**  The query is cut into words in the same way.
   Each word also matches the words of the libraries that are close to it:
   longer words that it starts (``distrib`` for ``distribˡ``),
   abbreviations of it (``comm`` for ``commutative``), words that contain
   it, words at a small edit distance (typos), and a few synonyms (``<=``
   for ``≤``, ``plus`` for ``+``, ``nat`` for ``ℕ``, …).  Single ASCII
   letters, and short words that occur nowhere (``xs``, ``f``), are taken
   to be variable names and ignored.

3. **Score.**  Each word of the query contributes the best match among the
   words of a definition, weighted by the field (name, type, module), by
   the similarity, and by how rare the matched word is (*inverse document
   frequency*: ``≡`` or ``Level`` count less than ``distrib``).  The sum
   is multiplied by the square of the proportion of the query words that
   matched.  A name equal (or close) to the whole query, with its words
   glued together or joined by ``-``, gets a bonus, and so do definitions
   in scope.

4. **Shape.**  When the query can be read as a type, after binding its
   unknown identifiers as variables (``a + b ≡ b + a`` is read as
   ``(a b : ℕ) → a + b ≡ b + a``), the conclusion of this type is
   summarised by its head symbol and those of its visible arguments, as in
   :ref:`library-search`, and compared to the conclusions of the
   definitions (after unfolding, so that ``+-comm : Commutative _+_``
   matches).  The definitions whose conclusion has the same shape get a
   bonus.  The buffer shows the type that the query was read as.

The documents of the imported modules are kept from one search to the
next, as long as the same modules are loaded, so that a search usually
takes a few hundredths of a second.

Limitations
===========

* The shape of a type is compared up to a fixed depth, and repeated
  variables are not taken into account: ``a + b ≡ b + a`` also matches
  ``+-assoc``, though less well than ``+-comm``.

* Numeric literals in the query are only compared through the shape of
  the type.
