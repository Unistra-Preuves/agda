.. _goal-explorer:

*************
Goal Explorer
*************

The goal explorer shows the type of a goal, and the types of the
variables of its context, as a tree that one unfolds name by name.

Usage
=====

In Emacs, :kbd:`C-c C-x C-t` (``Cmd_goal_explorer``) on a goal opens the
buffer ``*Agda goal explorer*``.  Its roots are the type of the goal and
the types of the variables of the context.  The types are simplified;
with :kbd:`C-u` they are shown as they are, with :kbd:`C-u C-u`
normalised.

By default the explorer has a frame of its own, that is, a separate
window of the desktop, reused from one goal to the next; set
``agda2-goal-explorer-display`` to ``window`` to show it in a window of
the current frame instead.  When Emacs runs in a terminal
(``emacs -nw``), this frame is a new terminal window running an
``emacsclient`` connected to the same Emacs (a server is started if
needed).  The terminal is the one in which Emacs runs, when it is
recognised (kitty, foot, alacritty, Ghostty, WezTerm, Konsole, GNOME
Terminal, xterm), otherwise the first of them that is installed, or the
command given by ``agda2-terminal-command``, for instance
``'("ghostty" "--title=%t" "-e")`` (``%t`` is the title of the window).

Clicking on a name (:kbd:`mouse-1`, or :kbd:`RET` on it) unfolds this
occurrence of the name under the node:

- a record type: its constructor and its fields, whose types are
  instantiated by the parameters of the occurrence (a field may mention
  the previous ones);
- a data type: its constructors, whose types are instantiated by the
  parameters of the occurrence;
- any other definition (function, projection, primitive, postulate): its
  unfolding by one step, written ``≝``, when it reduces, and its type.

The new nodes can be unfolded in turn.  Clicking again on the same
occurrence, or on the ``▾`` line of its unfolding, folds it.

:kbd:`n` unfolds a name typed in the minibuffer, with the Agda input
method (``\bN`` for ``ℕ``, ``\==`` for ``≡``, …), in the node at point
(the goal when point is on no node).  The name may be given qualified or
not, and operators with or without their underscores (``≡`` for
``_≡_``).  When the name occurs several times in the node, its position
(``1`` for the first occurrence from the left) is the numeric prefix
argument, or is asked for.

Other keys: :kbd:`TAB` and :kbd:`S-TAB` move between the names that can
be unfolded, :kbd:`M-.` (or :kbd:`mouse-2`) jumps to the definition of a
name, :kbd:`g` recomputes the tree, keeping what is unfolded (do it after
reloading the file), :kbd:`q` quits.

Protocol
========

The explorer is stateless: Agda recomputes the nodes along a path at each
request.  ``Cmd_goal_explorer`` takes the normalisation, the goal, a
range and a path: ``[]`` asks for the roots, and the path of a node
followed by an occurrence of a name in it asks for the children of that
occurrence.  The roots have the paths ``[0]`` (the goal) and ``[1]``,
``[2]``, … (the variables of the context, outermost first); the ``c``-th
child of the unfolding of the occurrence ``o`` of the node ``p`` has the
path ``p ++ [o, c]``.  Each node comes with the spans of its names that
can be unfolded and their occurrence numbers.
