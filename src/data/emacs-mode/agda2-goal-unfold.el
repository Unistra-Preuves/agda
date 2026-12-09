;;; agda2-goal-unfold.el --- Unfold a goal progressively -*- lexical-binding: t -*-
;; SPDX-License-Identifier: MIT License

;;; Commentary:

;; In the Agda information buffer, when it shows a goal (after C-c C-,
;; or C-c C-t), put the cursor on a name and type:
;;
;; - `+' (`agda2-goal-unfold'): unfold the definition of that name by
;;   one step (a function applied to fewer arguments than its clauses
;;   take is first η-expanded);
;;
;; - `-' (`agda2-goal-fold'): fold back the unfolding from which the
;;   name comes.
;;
;; The names that unfold are underlined; those that come from an
;; unfolding have a background.  `0' folds everything back.
;;
;; Agda replays the unfoldings, which Emacs keeps, at each request.

;;; Code:

(require 'cl-lib)
(require 'agda2)
(require 'annotation)

(declare-function agda2-go "agda2-mode")
(declare-function agda2-goal-at "agda2-mode")
(declare-function agda2-mkRange "agda2-mode")
(declare-function agda2-info-action "agda2-mode")
(declare-function agda2-info-buffer "agda2-mode")
(declare-function agda2-string-quote "agda2-mode")
(defvar agda2-in-progress)

(defgroup agda2-goal-unfold nil
  "Unfolding Agda goals progressively."
  :group 'agda2)

(defface agda2-goal-unfold-name
  '((t (:underline t)))
  "Face added to the names that unfold.")

(defface agda2-goal-unfold-unfolded
  '((((background dark)) (:background "gray20"))
    (t (:background "gray90")))
  "Face added to the names that come from an unfolding.")

(defconst agda2-goal-unfold-header "*Goal type (unfolding)*"
  "The name of the information buffer while it shows an unfolding.")

;; The state, in the information buffer.
(defvar-local agda2-gu--source nil "The Agda buffer of the goal.")
(defvar-local agda2-gu--goal nil "The number of the goal.")
(defvar-local agda2-gu--norm nil "The normalisation, as a string for Agda.")
(defvar-local agda2-gu--steps nil
  "The unfoldings done: a list of batches of positions, oldest first.")

(defvar agda2-gu--last nil
  "The Agda buffer and the normalisation of the last request.")

(defvar agda2-goal-unfold-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "+") #'agda2-goal-unfold)
    (define-key map (kbd "-") #'agda2-goal-fold)
    (define-key map (kbd "0") #'agda2-goal-unfold-reset)
    map)
  "Keymap of the information buffer while it shows an unfolding.")

;;;; Talking to Agda

(defun agda2-gu--haskell (x)
  "The nested list of integers X in Haskell syntax."
  (if (listp x)
      (concat "[" (mapconcat #'agda2-gu--haskell x ",") "]")
    (number-to-string x)))

(defun agda2-gu--send (source goal norm steps action)
  "Ask Agda to apply ACTION (a string) to GOAL of SOURCE, unfolded by STEPS."
  (unless (buffer-live-p source)
    (error "The Agda buffer of this goal has been killed"))
  (setq agda2-gu--last (cons source norm))
  (with-current-buffer source
    (agda2-go nil nil 'busy t "Cmd_goal_unfold" norm
              (number-to-string goal) (agda2-mkRange nil)
              (agda2-gu--haskell steps) (concat "(" action ")"))))

(defun agda2-gu--shown-p ()
  "Does the information buffer show an unfolding?"
  (let ((buf (get-buffer "*Agda information*")))
    (and buf
         (with-current-buffer buf
           (and agda2-gu--goal
                (> (point-max) (point-min))
                (get-text-property (point-min) 'agda2-gu-view))))))

(defun agda2-gu--info ()
  "The information buffer, when it shows an unfolding, else nil."
  (and (agda2-gu--shown-p) (get-buffer "*Agda information*")))

(defun agda2-gu--request (action)
  "Send ACTION for the unfolding shown in the information buffer."
  (let ((buf (agda2-gu--info)))
    (unless buf (user-error "No unfolding is shown"))
    (with-current-buffer buf
      (agda2-gu--send agda2-gu--source agda2-gu--goal agda2-gu--norm
                      agda2-gu--steps action))))

;;;; Display

(defun agda2-gu--add-face (from to face s)
  "Add FACE to the faces of S from FROM to TO (as `font-lock-face').
The information buffer keeps `font-lock-face' but not `face'."
  (let ((pos from))
    (while (< pos to)
      (let* ((next (min to (next-single-property-change pos 'font-lock-face s to)))
             (old (get-text-property pos 'font-lock-face s)))
        (put-text-property pos next 'font-lock-face
                           (cons face (if (listp old) old (list old))) s)
        (setq pos next)))))

(defun agda2-gu--render (label body anns spans root)
  "The line of the type BODY (with ANNS and SPANS) of LABEL, root ROOT."
  (let ((s (copy-sequence body)))
    (apply #'annotation-load "Click to jump to definition" nil s anns)
    (dolist (span spans)
      (cl-destructuring-bind (from to occ unfolds folds) span
        (put-text-property from to 'agda2-gu-occ occ s)
        (when (or unfolds folds)
          (add-text-properties
           from to
           `(agda2-gu-unfolds ,unfolds agda2-gu-folds ,folds
             help-echo ,(cond ((and unfolds folds) "+: unfold, -: fold back")
                              (unfolds "+: unfold")
                              (t "-: fold back")))
           s)
          (when unfolds (agda2-gu--add-face from to 'agda2-goal-unfold-name s))
          (when folds (agda2-gu--add-face from to 'agda2-goal-unfold-unfolded s)))))
    (let* ((head (if (equal label "Goal") "Goal: " (concat label " : ")))
           ;; Continuation lines of the type under its start.
           (s (replace-regexp-in-string
               "\n" (concat "\n" (make-string (length head) ?\s)) s t t)))
      (propertize (concat head s) 'agda2-gu-root root))))

(defun agda2-goal-unfold-action (goal steps items message)
  "Show the unfolding of GOAL that Agda sent.
STEPS are the unfoldings done, ITEMS the types (LABEL BODY
ANNOTATIONS SPANS), the goal first, where SPANS lists the (FROM TO
OCCURRENCE UNFOLDS FOLDS) of the names; MESSAGE is for the echo area."
  (declare (agda2-command (integer list list string)))
  (let* ((source (car agda2-gu--last))
         (norm (or (cdr agda2-gu--last) "Simplified"))
         (old (agda2-gu--info))
         (same (and old (with-current-buffer old
                          (and (eq agda2-gu--source source)
                               (equal agda2-gu--goal goal)))))
         (points (and same (mapcar (lambda (w) (cons w (window-point w)))
                                   (get-buffer-window-list old nil t))))
         (n (apply #'+ (mapcar #'length steps)))
         (lines
          (cl-loop for item in items
                   for r from 0
                   collect (cl-destructuring-bind (label body anns spans) item
                             (agda2-gu--render label body anns spans r))))
         (rule (make-string 60 ?—))
         (text (concat
                (car lines) "\n"
                (when (cdr lines)
                  (concat (propertize (concat rule "\n") 'agda2-gu-root nil)
                          ;; Innermost variable first, as \[agda2-goal-and-context] shows them.
                          (mapconcat #'identity (reverse (cdr lines)) "\n") "\n"))
                (propertize
                 (concat rule "\n"
                         (format "?%d, %s, %s.  On a name, +: unfold it, -: fold it back; 0: fold all"
                                 goal (downcase norm)
                                 (if (zerop n) "nothing unfolded"
                                   (format "%d unfolding%s" n (if (= n 1) "" "s")))))
                 'font-lock-face 'shadow 'agda2-gu-root nil))))
    (add-text-properties 0 (length text)
                         `(agda2-gu-view t keymap ,agda2-goal-unfold-map)
                         text)
    (agda2-info-action agda2-goal-unfold-header text nil)
    (with-current-buffer (agda2-info-buffer)
      (setq agda2-gu--source source
            agda2-gu--goal goal
            agda2-gu--norm norm
            agda2-gu--steps steps)
      (dolist (p points)
        (when (window-live-p (car p))
          (set-window-point (car p) (min (cdr p) (point-max))))))
    (unless (string-empty-p message)
      (message "%s" message))))

;;;; The display of \[agda2-goal-and-context] and \[agda2-goal-type]

;; In the information buffer, when it shows the goal as these commands
;; show it, `+' on a name starts an unfolding of the goal with that
;; name: Emacs sends the name and its rank among the names of the
;; same type that print the same.

(defvar-local agda2-gu--std nil
  "The Agda buffer, goal and normalisation of the goal display shown.")

(defvar agda2-gu--std-request nil
  "The Agda buffer, goal and normalisation of the last goal display asked for.")

(defconst agda2-gu--std-headers '("*Goal type etc.*" "*Current Goal*")
  "The names of the information buffer when it shows a goal.")

(defvar agda2-goal-unfold-std-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "+") #'agda2-goal-unfold)
    map)
  "Keymap of the information buffer while it shows a goal.")

(defun agda2-gu--note-goal-command (&optional prefix &rest _)
  "Remember the goal at point, and the normalisation that PREFIX asks for."
  (let ((goal (cadr (agda2-goal-at (point)))))
    (setq agda2-gu--std-request
          (and goal (list (current-buffer) goal (agda2-gu--norm prefix))))))

(defun agda2-gu--tag-standard (name _text &optional append &rest _)
  "Let `+' unfold the goal shown in the information buffer, if it shows NAME."
  (when (and agda2-gu--std-request (not append)
             (member name agda2-gu--std-headers))
    (with-current-buffer (agda2-info-buffer)
      (let ((inhibit-read-only t))
        (add-text-properties (point-min) (point-max)
                             `(agda2-gu-std t keymap ,agda2-goal-unfold-std-map)))
      (setq agda2-gu--std agda2-gu--std-request))
    (setq agda2-gu--std-request nil)))

(with-eval-after-load 'agda2-mode
  (dolist (f '(agda2-goal-and-context agda2-goal-and-context-and-inferred
               agda2-goal-and-context-and-checked agda2-goal-type))
    (advice-add f :before #'agda2-gu--note-goal-command))
  (advice-add 'agda2-info-action :after #'agda2-gu--tag-standard))

(defun agda2-gu--in-standard-p ()
  "Is point on a goal shown by \[agda2-goal-and-context]?"
  (and agda2-gu--std
       (get-text-property (min (point) (max (point-min) (1- (point-max)))) 'agda2-gu-std)))

(defun agda2-gu--tokens (start end)
  "The names (BEG . END) between START and END, as Agda annotated them."
  (let ((pos start) tokens)
    (while (< pos end)
      (let ((goto (get-text-property pos 'annotation-goto))
            (next (next-single-property-change pos 'annotation-goto nil end)))
        (when goto
          ;; Adjacent pieces that point to the same place are one name.
          (while (and (< next end)
                      (equal (get-text-property next 'annotation-goto) goto))
            (setq next (next-single-property-change next 'annotation-goto nil end)))
          (push (cons pos next) tokens))
        (setq pos next)))
    (nreverse tokens)))

(defun agda2-gu--std-target (pos)
  "(LABEL NAME RANK) of the name at POS in the goal display, or nil.
LABEL is \"\" for the goal, otherwise the name of the variable of the
context; RANK counts, from 0, the names of the same type before it
that print as NAME."
  (save-excursion
    (goto-char pos)
    (forward-line 0)
    ;; The first line of the entry: continuation lines are indented.
    (while (and (not (bobp)) (looking-at "[ \t]")) (forward-line -1))
    (let* ((section (save-excursion
                      (and (re-search-backward "^———— \\([^ \n]+\\)" nil t)
                           (match-string-no-properties 1))))
           (entry
            (cond ((looking-at "Goal: ") (cons "" (match-end 0)))
                  ((and (equal section "Context")
                        (not (looking-at "———— "))
                        (search-forward " : " (line-end-position) t))
                   (let ((type-start (point)))
                     (goto-char (- type-start 3))
                     (skip-chars-backward " ")
                     (let ((end (point)))
                       (skip-chars-backward "^ " (line-beginning-position))
                       (cons (buffer-substring-no-properties (point) end) type-start))))))
           (tokens (and entry (cdr entry) (<= (cdr entry) pos)
                        (agda2-gu--tokens (cdr entry)
                                          (save-excursion
                                            (goto-char pos) (forward-line 1)
                                            (while (and (not (eobp)) (looking-at "[ \t]"))
                                              (forward-line 1))
                                            (point)))))
           (token (cl-find-if (lambda (tk) (and (<= (car tk) pos) (< pos (cdr tk)))) tokens)))
      (when token
        (let ((name (buffer-substring-no-properties (car token) (cdr token))))
          (list (car entry) name
                (cl-count-if (lambda (tk)
                               (and (< (car tk) (car token))
                                    (equal (buffer-substring-no-properties (car tk) (cdr tk))
                                           name)))
                             tokens)))))))

(defun agda2-gu--from-standard (pos)
  "Start unfolding the goal shown with the name at POS."
  (cl-destructuring-bind (source goal norm) agda2-gu--std
    (let ((target (agda2-gu--std-target pos)))
      (if (null target)
          (message "Put the cursor on a name of the goal to unfold it")
        (cl-destructuring-bind (label name rank) target
          (agda2-gu--send source goal norm nil
                          (format "UnfoldNamed %s %s %d" (agda2-string-quote label)
                                  (agda2-string-quote name) rank)))))))

;;;; Commands

(defun agda2-gu--norm (prefix)
  "The normalisation that PREFIX asks for, as \[agda2-goal-and-context] reads it."
  (cond ((null prefix) "Simplified")
        ((equal prefix '(4)) "Instantiated")
        ((equal prefix '(16)) "Normalised")
        (t "HeadNormal")))

(defun agda2-gu--in-view-p ()
  "Is point on the unfolding shown in the information buffer?"
  (and (get-text-property (min (point) (max (point-min) (1- (point-max)))) 'agda2-gu-view)
       (eq (current-buffer) (agda2-gu--info))))

(defun agda2-gu--root-at (pos)
  "The root of the line at POS, or 0."
  (or (get-text-property pos 'agda2-gu-root) 0))

;;;###autoload
(defun agda2-goal-unfold ()
  "Unfold by one step the definition of the name at point.
In the Agda information buffer, when it shows a goal."
  (interactive)
  (let ((pos (point)))
    (cond
     ((and (agda2-gu--in-view-p) (get-text-property pos 'agda2-gu-occ))
      (agda2-gu--request (format "UnfoldOcc %d %d" (agda2-gu--root-at pos)
                                 (get-text-property pos 'agda2-gu-occ))))
     ((agda2-gu--in-standard-p)
      (agda2-gu--from-standard pos))
     (t (message "Put the cursor on a name of the goal to unfold it")))))

;;;###autoload
(defun agda2-goal-fold ()
  "Fold back the unfolding from which the name at point comes."
  (interactive)
  (if (and (agda2-gu--in-view-p) (get-text-property (point) 'agda2-gu-folds))
      (agda2-gu--request (format "FoldOcc %d %d" (agda2-gu--root-at (point))
                                 (get-text-property (point) 'agda2-gu-occ)))
    (message "Put the cursor on a name that comes from an unfolding to fold it back")))

(defun agda2-goal-unfold-reset ()
  "Fold every unfolding back."
  (interactive)
  (let ((buf (agda2-gu--info)))
    (unless buf (user-error "No unfolding is shown"))
    (with-current-buffer buf (setq agda2-gu--steps nil))
    (agda2-gu--request "UnfoldShow")))

(provide 'agda2-goal-unfold)
;;; agda2-goal-unfold.el ends here
