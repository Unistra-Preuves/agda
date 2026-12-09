.. _goal-unfold:

***********************
Unfolding goals by step
***********************

Normalising a goal (:kbd:`C-u C-u C-c C-,`) often unfolds so much that
the goal is no longer readable.  Instead, one can unfold the
definitions of a goal one step at a time, where one wants, and fold them
back, in the Agda information buffer.

Usage
=====

Show the goal with :kbd:`C-c C-,` (or :kbd:`C-c C-t`, with the usual
:kbd:`C-u` prefixes).  In the Agda information buffer, put the cursor on
a name of the goal or of the context, and type:

:kbd:`+` (``agda2-goal-unfold``)
     unfold the definition of that name by one step;

:kbd:`-` (``agda2-goal-fold``)
     fold back the unfolding from which that name comes.

:kbd:`0` folds everything back.

A name *unfolds* when it is a definition (function, projection,
primitive) whose application reduces by one step: its clauses match its
arguments.  A function applied to fewer arguments than its clauses take
is η-expanded first: ``map double xs`` becomes ``map (λ n → n + n) xs``.
Data types, record types, postulates and stuck, abstract or
opaque definitions do not unfold.

Once a name is unfolded, the names that unfold are underlined, and
those that come from an unfolding have a background.

Folding back an unfolding also folds the unfoldings done inside its
result afterwards; the other ones are kept.

Protocol
========

``Cmd_goal_unfold`` is stateless.  It takes the normalisation, the
goal, a range, the unfoldings done so far and an action
(``UnfoldShow``, ``UnfoldAll r``, ``UnfoldOcc r o``, ``FoldOcc r o``,
``FoldLast``, or ``UnfoldNamed label name k``, which names the ``k``-th
name of the type of a root that prints as ``name``, the root being given
by the name of its variable, ``""`` for the goal).  The unfoldings are a list of batches of positions,
oldest first; a position is a root ``r`` (``0`` for the goal, then the
variables of the context, outermost first) followed by the path to the
occurrence in the type of the root, at the time of the unfolding.  The
occurrence ``o`` counts the names of the type of the root from the
left, from ``0``.  Agda replays the unfoldings (dropping those that no
longer apply), applies the action, and answers with the new unfoldings,
the types, the spans of their names (with whether they unfold and
whether they come from an unfolding) and a message.
