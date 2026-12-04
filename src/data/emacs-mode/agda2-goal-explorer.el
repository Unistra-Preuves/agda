;;; agda2-goal-explorer.el --- Explore a goal as a tree of unfoldings -*- lexical-binding: t -*-
;; SPDX-License-Identifier: MIT License

;;; Commentary:

;; `agda2-goal-explorer' (C-c C-x C-t in a goal) opens the buffer
;; *Agda goal explorer*: the type of the goal and those of the
;; variables of its context, one node each.
;;
;; Clicking on a name in a node (mouse-1, or RET on it) unfolds that
;; occurrence of the name under the node:
;;
;; - a record type: its constructor and its fields, with their types
;;   instantiated by the parameters of the occurrence;
;; - a data type: its constructors, with their types instantiated by
;;   the parameters of the occurrence;
;; - another definition: its unfolding by one step, when it reduces,
;;   and its type.
;;
;; The new nodes can be unfolded in turn.  Clicking again on the same
;; occurrence (or on the ▾ line of its unfolding) folds it.
;;
;; `n' unfolds a name typed in the minibuffer, with the Agda input
;; method (\bN for ℕ, \== for ≡, ...), in the node at point (the goal
;; if point is on no node); when the name occurs several times in the
;; node, a numeric prefix argument or a prompt gives its position
;; (1 for the first occurrence from the left).
;;
;; Other keys: TAB / S-TAB move between the names that can be
;; unfolded, M-. (or mouse-2) jumps to the definition of a name, `g'
;; recomputes the tree (keeping what is unfolded), `q' quits.
;;
;; Agda recomputes the nodes from their path at each request, so the
;; tree must be refreshed with `g' after the file has been reloaded.

;;; Code:

(require 'cl-lib)
(require 'agda2)
(require 'annotation)

(declare-function agda2-go "agda2-mode")
(declare-function agda2-goal-at "agda2-mode")
(declare-function agda2-mkRange "agda2-mode")
(declare-function agda2-highlight-setup "agda2-highlight")
(defvar agda2-in-progress)

(defgroup agda2-goal-explorer nil
  "Exploring Agda goals as trees of unfoldings."
  :group 'agda2)

(defface agda2-goal-explorer-label
  '((t (:weight bold)))
  "Face of the labels of the nodes (Goal, field names, ...).")

(defface agda2-goal-explorer-fold
  '((t (:inherit shadow)))
  "Face of the ▾ lines that head an unfolding.")

(defface agda2-goal-explorer-name
  '((t (:underline (:style wave))))
  "Face added to the names that can be unfolded.")

(defcustom agda2-goal-explorer-display 'frame
  "Where to show the goal explorer: in a frame of its own, or a window.
When Emacs runs in a terminal, a frame of its own is a new terminal
window, see `agda2-terminal-command'."
  :type '(choice (const :tag "Separate frame" frame)
                 (const :tag "Window of the current frame" window)))

(defconst agda2-goal-explorer-buffer-name "*Agda goal explorer*")
(defconst agda2-goal-explorer-frame-name "Agda goal explorer")

(defcustom agda2-terminal-command nil
  "Command that opens a terminal window running a program.
When Emacs runs in a terminal, the goal explorer and the lemma search
get a window of their own by opening a new terminal window with an
`emacsclient' connected to this Emacs.  This is a list of strings, in
which %t stands for the title of the window; the command line of
`emacsclient' is appended to it.  If nil, the terminal in which Emacs
runs is used, when it is recognised (see `agda2-known-terminals');
otherwise the first one of `agda2-known-terminals' that is installed."
  :type '(choice (const :tag "Guess" nil) (repeat string))
  :group 'agda2)

(defconst agda2-known-terminals
  '((kitty     ("kitty" "--title" "%t")
               ("KITTY_WINDOW_ID") "\\`xterm-kitty\\'")
    (foot      ("foot" "--title" "%t")
               () "\\`foot")
    (alacritty ("alacritty" "--title" "%t" "-e")
               ("ALACRITTY_WINDOW_ID" "ALACRITTY_SOCKET") "\\`alacritty")
    (ghostty   ("ghostty" "--title=%t" "-e")
               ("GHOSTTY_RESOURCES_DIR") "\\`xterm-ghostty\\'")
    (wezterm   ("wezterm" "start" "--")
               ("WEZTERM_EXECUTABLE" "WEZTERM_PANE") "\\`wezterm")
    (konsole   ("konsole" "-p" "tabtitle=%t" "-e")
               ("KONSOLE_VERSION") nil)
    (gnome-terminal ("gnome-terminal" "--title" "%t" "--")
               ("GNOME_TERMINAL_SCREEN" "GNOME_TERMINAL_SERVICE") nil)
    (xterm     ("xterm" "-T" "%t" "-e")
               ("XTERM_VERSION") nil))
  "Terminals that can open a window for the goal explorer or the lemma search.
Each entry has the form (NAME COMMAND ENVIRONMENT-VARIABLES TERM-REGEXP):
the terminal in which Emacs runs is recognised by one of the
ENVIRONMENT-VARIABLES, or by a value of TERM that matches TERM-REGEXP.
The order is the order of preference when it is not recognised.")

(defun agda2--current-terminal ()
  "The entry of `agda2-known-terminals' for the terminal of Emacs.
The environment of the selected frame is looked at first, so that an
`emacsclient' frame counts as the terminal it runs in, then the one
of the Emacs process."
  (cl-flet ((find (lookup)
              (let ((term (or (funcall lookup "TERM") "")))
                (cl-find-if
                 (lambda (entry)
                   (cl-destructuring-bind (_ cmd vars regexp) entry
                     (and (executable-find (car cmd))
                          (or (cl-some lookup vars)
                              (and regexp (string-match-p regexp term))))))
                 agda2-known-terminals))))
    (or (and (frame-parameter nil 'environment)
             (find (lambda (v) (getenv v (selected-frame)))))
        (find #'getenv))))

(defun agda2--terminal-command ()
  "The command that opens a terminal window, see `agda2-terminal-command'."
  (or agda2-terminal-command
      (cadr (agda2--current-terminal))
      (cl-loop for entry in agda2-known-terminals
               when (executable-find (car (cadr entry))) return (cadr entry))))

(defvar server-process)
(defvar server-name)
(defvar server-use-tcp)
(defvar server-socket-dir)
(defvar server-auth-dir)
(declare-function server-start "server")

(defun agda2--server-arguments ()
  "Arguments of `emacsclient' to reach this Emacs.
Start a server, with a name of its own, if this Emacs has none."
  (require 'server)
  (unless (and (boundp 'server-process) (process-live-p server-process))
    ;; A name of our own, so as not to take over the server of
    ;; another Emacs.
    (setq server-name (format "agda-%d" (emacs-pid)))
    (server-start))
  (if server-use-tcp
      (list "-f" (expand-file-name server-name server-auth-dir))
    (list "-s" (expand-file-name server-name server-socket-dir))))

(defun agda2--find-frame (frame-name)
  "The live frame named FRAME-NAME, if any."
  (cl-find frame-name (frame-list)
           :key (lambda (f) (frame-parameter f 'name))
           :test #'equal))

(defun agda2--show-in-frame (frame buffer)
  "Make BUFFER the only buffer shown in FRAME, and return its window."
  (let ((w (frame-root-window frame)))
    (when (window-live-p w)
      (delete-other-windows w))
    (setq w (frame-first-window frame))
    (set-window-dedicated-p w nil)
    (set-window-buffer w buffer)
    ;; Keep other buffers out of this frame.
    (set-window-dedicated-p w t)
    w))

(defun agda2-setup-terminal-frame (buffer-name frame-name)
  "Show only BUFFER-NAME in the selected frame, named FRAME-NAME.
Called by the `emacsclient' that `agda2-display-buffer' runs in a new
terminal window."
  (set-frame-parameter nil 'name frame-name)
  ;; Other buffers (such as Agda's information buffer) go elsewhere.
  (set-frame-parameter nil 'unsplittable t)
  (let ((buffer (get-buffer buffer-name)))
    (when buffer
      (select-window (agda2--show-in-frame (selected-frame) buffer))))
  nil)

(defun agda2--focus-terminal-window (title)
  "Ask the window manager to focus the window TITLE (Hyprland only)."
  (when (and (getenv "HYPRLAND_INSTANCE_SIGNATURE") (executable-find "hyprctl"))
    (call-process "hyprctl" nil 0 nil "dispatch" "focuswindow"
                  (format "title:^%s$" (regexp-quote title)))))

(defun agda2--terminal-frame (buffer frame-name)
  "Show BUFFER in a new terminal window, through `emacsclient'.
The window is titled FRAME-NAME, and so is its frame."
  (let ((cmd (agda2--terminal-command)))
    (unless cmd
      (user-error "No terminal found: set `agda2-terminal-command'"))
    (apply #'call-process (car cmd) nil 0 nil
           (append (mapcar (lambda (a) (string-replace "%t" frame-name a)) (cdr cmd))
                   (list "emacsclient" "-t")
                   (agda2--server-arguments)
                   (list "--eval"
                         (format "(agda2-setup-terminal-frame %S %S)"
                                 (buffer-name buffer) frame-name))))))

(defun agda2-display-buffer (buffer how frame-name)
  "Show BUFFER, and select its window if it is in this terminal.
If HOW is `frame', BUFFER gets a frame of its own, named FRAME-NAME,
reused from one call to the next: a window of the desktop when Emacs
is graphical, otherwise a new terminal window (see
`agda2-terminal-command') with an `emacsclient' connected to this
Emacs.  Otherwise BUFFER is shown in a window of the current frame.
Return the window, or nil when a terminal window is being opened."
  (let* ((frame (and (eq how 'frame) (agda2--find-frame frame-name)))
         (win (or (get-buffer-window buffer t)
                  (and frame (agda2--show-in-frame frame buffer)))))
    (cond
     ((and (null win) (eq how 'frame) (display-graphic-p))
      (setq win (agda2--show-in-frame
                 (make-frame `((name . ,frame-name) (width . 100) (height . 40)))
                 buffer)))
     ((and (null win) (eq how 'frame) (not noninteractive))
      (agda2--terminal-frame buffer frame-name))
     ((null win)
      (setq win (display-buffer buffer))))
    (when win
      (if (and (not (display-graphic-p (window-frame win)))
               (not (eq (frame-terminal (window-frame win))
                        (frame-terminal (selected-frame)))))
          ;; In another terminal: Emacs cannot focus it.
          (agda2--focus-terminal-window frame-name)
        (select-frame-set-input-focus (window-frame win))
        (select-window win)))
    win))

(defvar-local agda2-gx--source nil
  "The Agda buffer whose goal is explored.")
(defvar-local agda2-gx--goal nil
  "The number of the explored goal.")
(defvar-local agda2-gx--norm nil
  "The normalisation level, as a string for Agda (\"Simplified\", ...).")
(defvar-local agda2-gx--expanded nil
  "The requests of the unfoldings shown, oldest first (for `g').")
(defvar-local agda2-gx--queue nil
  "Requests waiting to be sent to Agda.")

;;;; Mode

(defvar agda2-goal-explorer-name-map
  (let ((map (make-sparse-keymap)))
    (define-key map [mouse-1] #'agda2-goal-explorer-toggle-at-mouse)
    (define-key map (kbd "RET") #'agda2-goal-explorer-toggle)
    map)
  "Keymap on the names that can be unfolded.")

(defvar agda2-goal-explorer-mode-map
  (let ((map (make-sparse-keymap)))
    (set-keymap-parent map special-mode-map)
    (define-key map (kbd "RET") #'agda2-goal-explorer-toggle)
    (define-key map (kbd "n") #'agda2-goal-explorer-unfold-name)
    (define-key map (kbd "TAB") #'agda2-goal-explorer-next-name)
    (define-key map (kbd "<backtab>") #'agda2-goal-explorer-previous-name)
    (define-key map (kbd "g") #'agda2-goal-explorer-refresh)
    (define-key map (kbd "M-.") #'agda2-goal-explorer-goto-definition)
    (define-key map [mouse-2] #'agda2-goal-explorer-goto-definition-at-mouse)
    map)
  "Keymap of `agda2-goal-explorer-mode'.")

(define-derived-mode agda2-goal-explorer-mode special-mode "AgdaGoalExplorer"
  "Major mode of the Agda goal explorer, see `agda2-goal-explorer'.

\\{agda2-goal-explorer-mode-map}"
  (setq truncate-lines nil)
  (setq-local line-move-visual t)
  (agda2-highlight-setup))

;;;; Paths

(defun agda2-gx--path-string (path)
  "PATH as a Haskell list of integers."
  (concat "[" (mapconcat #'number-to-string path ",") "]"))

(defun agda2-gx--prefix-p (prefix path)
  "Is PREFIX a prefix of PATH?"
  (and (<= (length prefix) (length path))
       (equal prefix (cl-subseq path 0 (length prefix)))))

(defun agda2-gx--path-at (&optional pos)
  "The path of the line at POS."
  (get-text-property (or pos (point)) 'agda2-gx-path))

(defun agda2-gx--find-line (path kind)
  "Start of the line of KIND (`node' or `fold') with PATH, or nil."
  (save-excursion
    (goto-char (point-min))
    (let (found)
      (while (and (not found) (not (eobp)))
        (when (and (eq (get-text-property (point) 'agda2-gx-kind) kind)
                   (equal (agda2-gx--path-at) path))
          (setq found (point)))
        (forward-line 1))
      found)))

(defun agda2-gx--subtree-end (path)
  "End of the lines that hang below the line at point, of PATH."
  (save-excursion
    (forward-line 1)
    (while (and (not (eobp))
                (let ((p (agda2-gx--path-at)))
                  ;; The continuation lines of the node have its path.
                  (and p (agda2-gx--prefix-p path p))))
      (forward-line 1))
    (point)))

;;;; Talking to Agda

(defun agda2-gx--send (path)
  "Ask Agda for the nodes of PATH (see agda2-goal-explorer-action)."
  (let ((source agda2-gx--source)
        (goal agda2-gx--goal)
        (norm agda2-gx--norm))
    (unless (buffer-live-p source)
      (error "The Agda buffer of this goal explorer has been killed"))
    (with-current-buffer source
      (agda2-go nil nil 'busy t "Cmd_goal_explorer" norm
                (number-to-string goal) (agda2-mkRange nil)
                (agda2-gx--path-string path)))))

(defun agda2-gx--send-queue (buffer)
  "Send the next waiting request of BUFFER, once Agda is free."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when agda2-gx--queue
        (if (and (buffer-live-p agda2-gx--source)
                 (buffer-local-value 'agda2-in-progress agda2-gx--source))
            (run-at-time 0.05 nil #'agda2-gx--send-queue buffer)
          (agda2-gx--send (pop agda2-gx--queue)))))))

(defun agda2-gx--request (path)
  "Ask Agda for the nodes of PATH, now or once it is free."
  (setq agda2-gx--queue (append agda2-gx--queue (list path)))
  (agda2-gx--send-queue (current-buffer)))

;;;; Rendering

(defun agda2-gx--annotated (text anns)
  "TEXT with the Agda highlighting ANNS."
  (let ((s (copy-sequence text)))
    (apply #'annotation-load "Click to jump to definition" nil s anns)
    s))

(defun agda2-gx--insert-node (path item indent)
  "Insert the node ITEM, of PATH, as a line indented by INDENT columns."
  (cl-destructuring-bind (label label-anns body body-anns spans names) item
    (let* ((start (point))
           (label (agda2-gx--annotated label label-anns))
           (prefix (concat (make-string indent ?\s) (if body "• " "  "))))
      (add-face-text-property 0 (length label) 'agda2-goal-explorer-label t label)
      (insert prefix label)
      (when body
        (insert " ")
        (let ((body (agda2-gx--annotated body body-anns))
              (col (current-column))
              (body-start (point)))
          (dolist (span spans)
            (cl-destructuring-bind (from to occ) span
              (add-text-properties
               from to
               `(agda2-gx-occ ,occ mouse-face highlight
                 keymap ,agda2-goal-explorer-name-map
                 help-echo "mouse-1: unfold, mouse-2: go to definition")
               body)
              (add-face-text-property from to 'agda2-goal-explorer-name t body)))
          (insert body)
          ;; Indent the continuation lines of the body under its start.
          (save-excursion
            (let ((end (copy-marker (point))))
              (goto-char body-start)
              (while (search-forward "\n" end t)
                (insert (make-string col ?\s)))
              (set-marker end nil)))))
      (insert "\n")
      (add-text-properties
       start (point)
       `(agda2-gx-path ,path agda2-gx-kind node
         agda2-gx-names ,names
         agda2-gx-order ,(delete-dups (mapcar #'cl-third
                                              (sort (copy-sequence spans)
                                                    (lambda (a b) (< (car a) (car b)))))))))))

(defun agda2-gx--depth (node-path)
  "Depth of the node of NODE-PATH ([r o1 c1 ... ok ck])."
  (/ (1- (length node-path)) 2))

(defun agda2-gx--show-roots (items)
  "Replace the contents of the explorer with the roots ITEMS."
  (erase-buffer)
  (insert (propertize (format "Goal ?%d" agda2-gx--goal)
                      'face 'agda2-goal-explorer-label)
          (propertize (format "   (%s; click on a name to unfold it, n: unfold by name)\n"
                              agda2-gx--norm)
                      'face 'shadow))
  (cl-loop for item in items
           for r from 0
           do (agda2-gx--insert-node (list r) item 0))
  (goto-char (point-min))
  (forward-line 1))

(defun agda2-gx--show-children (path items)
  "Insert the ITEMS that unfold the occurrence ending PATH."
  (let* ((node-path (butlast path))
         (occ (car (last path)))
         (node (agda2-gx--find-line node-path 'node)))
    (when (and node (not (agda2-gx--find-line path 'fold)))
      (save-excursion
        (goto-char node)
        (let* ((names (get-text-property node 'agda2-gx-names))
               (name (or (cdr (assq occ names)) "?"))
               (same (cl-remove-if-not (lambda (o) (equal (cdr (assq o names)) name))
                                       (get-text-property node 'agda2-gx-order)))
               (rank (1+ (or (cl-position occ same) 0)))
               (indent (* 4 (agda2-gx--depth node-path))))
          (goto-char (agda2-gx--subtree-end node-path))
          (let ((start (point)))
            (insert (make-string (+ indent 2) ?\s)
                    (propertize (concat "▾ " name
                                        (if (cdr same) (format " (%d)" rank) ""))
                                'face 'agda2-goal-explorer-fold)
                    "\n")
            (add-text-properties start (point)
                                 `(agda2-gx-path ,path agda2-gx-kind fold
                                   mouse-face highlight
                                   help-echo "mouse-1: fold"
                                   keymap ,agda2-goal-explorer-name-map)))
          (cl-loop for item in items
                   for c from 0
                   do (agda2-gx--insert-node (append path (list c)) item (+ indent 4))))))
    (unless (member path agda2-gx--expanded)
      (setq agda2-gx--expanded (append agda2-gx--expanded (list path))))))

(defun agda2-goal-explorer-action (goal path items)
  "Show the nodes ITEMS of the explorer of GOAL that Agda sent for PATH.
PATH is nil for the roots, otherwise the path of a node followed by
an occurrence of a name in it, and ITEMS the children of that
occurrence.  Each item has the form (LABEL LABEL-ANNOTATIONS BODY
BODY-ANNOTATIONS SPANS NAMES), where SPANS lists the (FROM TO
OCCURRENCE) of the names of BODY that can be unfolded and NAMES
maps the occurrences to their names."
  (declare (agda2-command (integer list list)))
  (let ((buffer (get-buffer agda2-goal-explorer-buffer-name)))
    (when (and buffer
               (equal (buffer-local-value 'agda2-gx--goal buffer) goal))
      (with-current-buffer buffer
        (let ((inhibit-read-only t)
              (windows (mapcar (lambda (w) (cons w (window-point w)))
                               (get-buffer-window-list buffer nil t))))
          (if (null path)
              (agda2-gx--show-roots items)
            (agda2-gx--show-children path items))
          (dolist (w windows)
            (when (and path (window-live-p (car w)))
              (set-window-point (car w) (cdr w)))))))))

;;;; Commands

;;;###autoload
(defun agda2-goal-explorer (prefix)
  "Explore the type of the goal at point, and its context, as a tree.
Click on a name to unfold it; see `agda2-goal-explorer-mode'.

The types are simplified; with \\[universal-argument] they are shown
as they are, with \\[universal-argument] \\[universal-argument]
normalised, and with any other prefix argument head-normalised."
  (interactive "P")
  (let* ((goal (cadr (agda2-goal-at (point))))
         (norm (cond ((null prefix) "Simplified")
                     ((equal prefix '(4)) "Instantiated")
                     ((equal prefix '(16)) "Normalised")
                     (t "HeadNormal")))
         (source (current-buffer))
         (buffer (get-buffer-create agda2-goal-explorer-buffer-name)))
    (unless goal (error "For this command, please place the cursor in a goal"))
    (with-current-buffer buffer
      (agda2-goal-explorer-mode)
      (setq agda2-gx--source source
            agda2-gx--goal goal
            agda2-gx--norm norm
            agda2-gx--expanded nil
            agda2-gx--queue nil)
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (format "Goal ?%d: asking Agda...\n" goal)))
      (agda2-gx--request nil))
    (agda2-display-buffer buffer agda2-goal-explorer-display
                          agda2-goal-explorer-frame-name)))

(defun agda2-gx--toggle (node-path occ)
  "Unfold the occurrence OCC of the node of NODE-PATH, or fold it back."
  (let ((path (append node-path (list occ))))
    (if (agda2-gx--find-line path 'fold)
        (agda2-gx--fold path)
      (agda2-gx--request path))))

(defun agda2-gx--fold (path)
  "Remove the unfolding of PATH."
  (let ((inhibit-read-only t)
        (start (agda2-gx--find-line path 'fold)))
    (when start
      (save-excursion
        (goto-char start)
        (delete-region start (agda2-gx--subtree-end path))))
    (setq agda2-gx--expanded
          (cl-remove-if (lambda (p) (agda2-gx--prefix-p path p))
                        agda2-gx--expanded))))

(defun agda2-goal-explorer-toggle (&optional pos)
  "Unfold the name at POS (default: point), or fold the unfolding at POS."
  (interactive)
  (let* ((pos (or pos (point)))
         (kind (get-text-property pos 'agda2-gx-kind))
         (path (agda2-gx--path-at pos))
         (occ (get-text-property pos 'agda2-gx-occ)))
    (cond ((eq kind 'fold) (agda2-gx--fold path))
          ((and (eq kind 'node) occ) (agda2-gx--toggle path occ))
          (t (message "No name to unfold here")))))

(defun agda2-goal-explorer-toggle-at-mouse (event)
  "Unfold the name clicked on, or fold the unfolding clicked on."
  (interactive "e")
  (let ((pos (posn-point (event-end event))))
    (with-current-buffer (window-buffer (posn-window (event-end event)))
      (agda2-goal-explorer-toggle pos))))

(defun agda2-gx--name-variants (name)
  "The ways of typing NAME: as is, unqualified, without underscores."
  (let* ((unqual (if (string-match "\\.\\([^.]+\\)\\'" name) (match-string 1 name) name))
         (bare (lambda (s) (string-trim (replace-regexp-in-string "_" " " s)))))
    (delete-dups (list name unqual (funcall bare name) (funcall bare unqual)
                       (replace-regexp-in-string " +" "" (funcall bare unqual))))))

(defun agda2-goal-explorer-unfold-name (name &optional position)
  "Unfold the POSITION-th occurrence of NAME in the node at point.
The node is the goal when point is on no node.  NAME is read with the
Agda input method; POSITION, counted from 1 from the left, is the
numeric prefix argument, or asked when NAME occurs several times."
  (interactive
   (let* ((node (agda2-gx--node-at-point))
          (names (get-text-property node 'agda2-gx-names))
          (name (minibuffer-with-setup-hook (lambda () (set-input-method "Agda"))
                  (completing-read "Name to unfold: "
                                   (delete-dups (mapcar #'cdr names))
                                   nil nil nil nil nil t))))
     (list name (and current-prefix-arg (prefix-numeric-value current-prefix-arg)))))
  (let* ((node (agda2-gx--node-at-point))
         (names (get-text-property node 'agda2-gx-names))
         (matches (cl-remove-if-not
                   (lambda (o)
                     (member name (agda2-gx--name-variants (or (cdr (assq o names)) ""))))
                   (get-text-property node 'agda2-gx-order)))
         (n (length matches)))
    (when (zerop n)
      (error "No occurrence of %s to unfold in this node" name))
    (let ((k (or position
                 (if (= n 1) 1
                   (read-number (format "Occurrence of %s (1-%d, from the left): " name n) 1)))))
      (unless (<= 1 k n)
        (error "%s occurs %d time(s) in this node" name n))
      (agda2-gx--toggle (agda2-gx--path-at node) (nth (1- k) matches)))))

(defun agda2-gx--node-at-point ()
  "Start of the node line at point, or of the goal node."
  (let ((pos (line-beginning-position)))
    (if (eq (get-text-property pos 'agda2-gx-kind) 'node)
        (save-excursion
          (goto-char pos)
          ;; Go to the first line of a node whose body spans several lines.
          (while (and (not (bobp))
                      (equal (agda2-gx--path-at (1- (point))) (agda2-gx--path-at pos))
                      (eq (get-text-property (1- (point)) 'agda2-gx-kind) 'node))
            (forward-line -1))
          (point))
      (or (agda2-gx--find-line '(0) 'node)
          (error "The goal explorer is empty")))))

(defun agda2-goal-explorer-next-name (&optional backward)
  "Move to the next name that can be unfolded (the previous if BACKWARD)."
  (interactive)
  (let ((pos (point)))
    ;; Leave the current name.
    (while (and (get-text-property pos 'agda2-gx-occ)
                (if backward (> pos (point-min)) (< pos (point-max))))
      (setq pos (if backward (1- pos) (1+ pos))))
    (let ((next (if backward
                    (previous-single-property-change pos 'agda2-gx-occ)
                  (next-single-property-change pos 'agda2-gx-occ))))
      (when (and next backward)
        (setq next (previous-single-property-change next 'agda2-gx-occ nil (point-min))))
      (if next (goto-char next) (message "No more names")))))

(defun agda2-goal-explorer-previous-name ()
  "Move to the previous name that can be unfolded."
  (interactive)
  (agda2-goal-explorer-next-name t))

(defun agda2-goal-explorer-goto-definition (&optional other-window)
  "Go to the definition of the name at point."
  (interactive "P")
  (annotation-goto-indirect (point) other-window))

(defun agda2-goal-explorer-goto-definition-at-mouse (event)
  "Go to the definition of the name clicked on."
  (interactive "e")
  (annotation-goto-indirect event))

(defun agda2-goal-explorer-refresh ()
  "Ask Agda for the tree again, keeping the unfoldings shown."
  (interactive)
  (let ((expanded agda2-gx--expanded))
    (setq agda2-gx--expanded nil
          agda2-gx--queue nil)
    (agda2-gx--request nil)
    (dolist (path expanded) (agda2-gx--request path))))

(provide 'agda2-goal-explorer)
;;; agda2-goal-explorer.el ends here
