Release notes for Agda version 2.10.0
=====================================

Highlights
----------

Installation
------------

* Agda supports GHC versions 9.2.8 to 9.14.1.

Pragmas and options
-------------------

Errors
------

Warnings
--------

Syntax
------

Changes to the Agda syntax.

Language
--------

Changes to type checker and other components defining the Agda language.

Builtins
--------

Reflection
----------

* `unquoteDecl` and `unquoteDef` now check that the meta-program
  actually defines all the given identifiers
  (issue [#8851](https://github.com/agda/agda/issues/8851)).
  Previously, an identifier that was not declared by the meta-program
  caused an internal error, and a data type that was only declared
  (via `declareData`) but not defined (via `defineData`)
  was silently accepted (see [#7576](https://github.com/agda/agda/issues/7576)).
  Now both are reported as missing definitions.

Library management
------------------

Interaction and emacs mode
--------------------------

* New library search commands, modelled after Lean's `exact?` and `apply?`
  (see [the documentation](https://agda.readthedocs.io/en/latest/tools/library-search.html)):

  - `Cmd_exact_search` (`C-c C-x C-e` in Emacs) looks for a lemma of the
    loaded libraries that closes the goal, and fills the hole with it;
  - `Cmd_apply_search` (`C-c C-x C-p` in Emacs) lists the lemmas whose
    conclusion unifies with the goal, with their remaining subgoals;
    Emacs then asks for the number of the suggestion to insert
    (`0` for none).

* New goal explorer (`Cmd_goal_explorer`, `C-c C-x C-t` in Emacs; see
  [the documentation](https://agda.readthedocs.io/en/latest/tools/goal-explorer.html)):
  the goal and its context as a tree in which one unfolds names by
  clicking on them or by typing them: a record shows its fields, a data
  type its constructors, a definition its unfolding by one step.
  It is shown in a frame of its own (`agda2-goal-explorer-display`):
  when Emacs runs in a terminal, a new terminal window with an
  `emacsclient` (`agda2-terminal-command`).

* Progressive unfolding of goals (`Cmd_goal_unfold`; see
  [the documentation](https://agda.readthedocs.io/en/latest/tools/goal-unfold.html)):
  in the Agda information buffer showing a goal (`C-c C-,`), `+` on a
  name unfolds its definition by one step and `-` folds it back.

* New lemma search (`Cmd_lemma_search`, `C-c C-x C-f` in Emacs; see
  [the documentation](https://agda.readthedocs.io/en/latest/tools/lemma-search.html)):
  a search engine for the definitions of the loaded libraries, in a
  frame of its own and updated as the query is typed (with the Agda
  input method).  Definitions are ranked by how well their name, the
  names in their type and their module match the words of the query,
  approximately (prefixes, abbreviations, typos, synonyms such as `<=`
  for `≤`), and by the shape of their type when the query reads as a
  type (`m ≤ m + n`).

Backends
--------

Issues closed
-------------

For 2.10.0, the following issues were
[closed](https://github.com/agda/agda/issues?q=is%3Aissue+milestone%3A2.10.0+is%3Aclosed)
(see [bug tracker](https://github.com/agda/agda/issues)):

### Consistency issues

### Internal errors

### Other regressions

### Other issues

Pull requests merged for 2.10.0
-------------------------------
