;;; agda2-lemma-search.el --- A search engine for Agda lemmas -*- lexical-binding: t -*-
;; SPDX-License-Identifier: MIT License

;;; Commentary:

;; `agda2-lemma-search' (C-c C-x C-f) opens the buffer *Agda lemma
;; search*, by default in a frame of its own.  Its first line is the
;; query, typed with the Agda input method (\bN for ℕ, \le for ≤, ...);
;; the definitions of the loaded libraries that match it best are listed
;; below, and the list is updated as the query is typed.
;;
;; The search is approximate, as with a web search engine: names are cut
;; into words (+-comm into + and comm), the words of the query also match
;; words that are close to them (prefixes, abbreviations such as comm for
;; commutative, typos, a few synonyms such as <= for ≤ or plus for +), and
;; the definitions that match only part of the query are listed after
;; those that match all of it.  The words of the query are looked for in
;; the name of each definition, in the names that occur in its type, and
;; in its module name.  So `+ comm', `commutative plus', `≤ trans' or
;; `m + n ≡ n + m' all find what they should.
;;
;; Keys: RET on a result (or mouse-2 on a name) goes to its definition,
;; in the window of the Agda file; RET in the query searches at once;
;; TAB / S-TAB (or M-n / M-p) move between the results; M-r runs the
;; search again (after reloading the file); C-c C-q closes the search.

;;; Code:

(require 'cl-lib)
(require 'agda2)
(require 'annotation)
(require 'agda2-goal-explorer)

(declare-function agda2-go "agda2-mode")
(declare-function agda2-string-quote "agda2-mode")
(declare-function agda2-highlight-setup "agda2-highlight")
(defvar agda2-in-progress)

(defgroup agda2-lemma-search nil
  "Searching Agda lemmas."
  :group 'agda2)

(defcustom agda2-lemma-search-display 'frame
  "Where to show the lemma search: in a frame of its own, or a window.
When Emacs runs in a terminal, a frame of its own is a new terminal
window, see `agda2-terminal-command'."
  :type '(choice (const :tag "Separate frame" frame)
                 (const :tag "Window of the current frame" window)))

(defcustom agda2-lemma-search-limit 50
  "Maximal number of results shown."
  :type 'integer)

(defcustom agda2-lemma-search-delay 0.35
  "Seconds without typing after which the query is sent to Agda."
  :type 'number)

(defcustom agda2-lemma-search-normalisation "Simplified"
  "How the types of the results are normalised."
  :type '(choice (const "AsIs") (const "Simplified") (const "Normalised")))

(defface agda2-lemma-search-prompt
  '((t (:inherit minibuffer-prompt)))
  "Face of the prompt of the query.")

(defface agda2-lemma-search-module
  '((t (:inherit shadow)))
  "Face of the module of a result.")

(defface agda2-lemma-search-note
  '((t (:inherit font-lock-comment-face :slant italic)))
  "Face of the notes on how the query was matched.")

(defface agda2-lemma-search-rank
  '((t (:inherit shadow)))
  "Face of the numbers of the results.")

(defconst agda2-lemma-search-buffer-name "*Agda lemma search*")
(defconst agda2-lemma-search-frame-name "Agda lemma search")
(defconst agda2-ls--prompt "Search: ")

(defvar-local agda2-ls--source nil
  "The Agda buffer in whose scope the search is done.")
(defvar-local agda2-ls--sent nil
  "The last query sent to Agda.")
(defvar-local agda2-ls--timer nil
  "Timer of the pending search.")

;;;; Mode

(defvar agda2-lemma-search-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "RET") #'agda2-lemma-search-ret)
    (define-key map (kbd "TAB") #'agda2-lemma-search-next)
    (define-key map (kbd "<backtab>") #'agda2-lemma-search-previous)
    (define-key map (kbd "M-n") #'agda2-lemma-search-next)
    (define-key map (kbd "M-p") #'agda2-lemma-search-previous)
    (define-key map (kbd "M-r") #'agda2-lemma-search-refresh)
    (define-key map (kbd "C-c C-q") #'agda2-lemma-search-quit)
    (define-key map [mouse-2] #'agda2-lemma-search-goto-at-mouse)
    map)
  "Keymap of `agda2-lemma-search-mode'.")

(define-derived-mode agda2-lemma-search-mode fundamental-mode "AgdaSearch"
  "Major mode of the Agda lemma search, see `agda2-lemma-search'.

\\{agda2-lemma-search-mode-map}"
  (setq truncate-lines nil)
  (setq-local line-move-visual t)
  (setq-local font-lock-defaults '(nil t))
  (font-lock-mode 1)
  (agda2-highlight-setup)
  (set-input-method "Agda")
  (add-hook 'after-change-functions #'agda2-ls--after-change nil t))

;;;; The query line

(defun agda2-ls--query-start ()
  "Start of the query, just after the prompt."
  (save-excursion
    (goto-char (point-min))
    (or (next-single-property-change (point-min) 'agda2-ls-prompt)
        (point-min))))

(defun agda2-ls--query-end ()
  "End of the query (end of the first line)."
  (save-excursion (goto-char (point-min)) (line-end-position)))

(defun agda2-ls--query ()
  "The query, without surrounding white space."
  (string-trim (buffer-substring-no-properties
                (agda2-ls--query-start) (agda2-ls--query-end))))

(defun agda2-ls--in-query-p (&optional pos)
  "Is POS (default: point) on the query line?"
  (<= (or pos (point)) (agda2-ls--query-end)))

(defun agda2-ls--setup-buffer (query)
  "Erase the buffer, insert the prompt and QUERY."
  (let ((inhibit-read-only t))
    (erase-buffer)
    (insert (propertize agda2-ls--prompt
                        'font-lock-face 'agda2-lemma-search-prompt
                        'agda2-ls-prompt t
                        'read-only t
                        'front-sticky '(read-only)
                        'rear-nonsticky t))
    (insert query)
    (agda2-ls--set-results nil "Type a query: names, words, symbols (\\le for ≤, \\bN for ℕ...)")))

(defun agda2-ls--set-results (insert-results status)
  "Replace everything below the query by STATUS and INSERT-RESULTS' output."
  (let ((inhibit-read-only t)
        (inhibit-modification-hooks t))
    (save-excursion
      (let ((start (agda2-ls--query-end)))
        (delete-region start (point-max))
        (goto-char start)
        (insert "\n" (propertize status 'font-lock-face 'shadow) "\n\n")
        (when insert-results (funcall insert-results))
        (add-text-properties start (point-max) '(read-only t))))))

;;;; Talking to Agda

(defun agda2-ls--after-change (beg _end _len)
  "Schedule a search when the query changed (BEG is where)."
  (when (agda2-ls--in-query-p beg)
    (agda2-ls--schedule agda2-lemma-search-delay)))

(defun agda2-ls--schedule (delay)
  "Search after DELAY seconds."
  (when (timerp agda2-ls--timer) (cancel-timer agda2-ls--timer))
  (setq agda2-ls--timer
        (run-with-idle-timer delay nil #'agda2-ls--search (current-buffer))))

(defun agda2-ls--search (buffer &optional force)
  "Send the query of BUFFER to Agda, unless it was already (or FORCE)."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (let ((query (agda2-ls--query))
            (source agda2-ls--source))
        (cond
         ((and (not force) (equal query agda2-ls--sent)))
         ((string-empty-p query)
          (setq agda2-ls--sent query)
          (agda2-ls--set-results nil "Type a query."))
         ((not (buffer-live-p source))
          (agda2-ls--set-results nil "The Agda buffer of this search has been killed."))
         (agda2-in-progress
          ;; Try again once Agda is free.
          (setq agda2-ls--timer (run-at-time 0.2 nil #'agda2-ls--search buffer force)))
         (t
          (setq agda2-ls--sent query)
          (agda2-ls--set-results nil (format "Searching for %s..." query))
          (with-current-buffer source
            (agda2-go nil nil 'not-so-busy t "Cmd_lemma_search"
                      agda2-lemma-search-normalisation
                      (number-to-string agda2-lemma-search-limit)
                      (agda2-string-quote query)))))))))

;;;; Results

(defun agda2-ls--add-face (face string)
  "Add FACE to the `font-lock-face' of all of STRING."
  (let ((i 0) (n (length string)))
    (while (< i n)
      (let ((next (next-single-property-change i 'font-lock-face string n))
            (old (get-text-property i 'font-lock-face string)))
        (put-text-property i next 'font-lock-face
                           (cons face (if (listp old) old (list old))) string)
        (setq i next)))))

(defun agda2-ls--annotated (text anns)
  "TEXT with the Agda highlighting ANNS."
  (let ((s (copy-sequence text)))
    (apply #'annotation-load "mouse-2: go to definition" nil s anns)
    s))

(defun agda2-ls--insert-hit (rank hit)
  "Insert the result HIT, numbered RANK."
  (cl-destructuring-bind (name name-anns type type-anns module in-scope notes) hit
    (let* ((start (point))
           (name (agda2-ls--annotated name name-anns))
           (goto (get-text-property 0 'annotation-goto name))
           (type (agda2-ls--annotated type type-anns))
           (indent "      "))
      (insert (propertize (format "%4d. " rank) 'font-lock-face 'agda2-lemma-search-rank))
      (agda2-ls--add-face 'bold name)
      (insert name "   "
              (propertize module 'font-lock-face 'agda2-lemma-search-module)
              (if in-scope "" (propertize "   (not in scope)" 'font-lock-face 'agda2-lemma-search-note))
              "\n" indent ": ")
      (let ((type-start (point)))
        (insert type)
        (save-excursion
          (let ((end (copy-marker (point))))
            (goto-char type-start)
            (while (search-forward "\n" end t)
              (insert indent "  "))
            (set-marker end nil))))
      (insert "\n")
      (when notes
        (insert indent (propertize (mapconcat #'identity notes " · ")
                                   'font-lock-face 'agda2-lemma-search-note)
                "\n"))
      (add-text-properties start (point) `(agda2-ls-hit ,rank agda2-ls-goto ,goto))
      (put-text-property start (1+ start) 'agda2-ls-hit-start t))))

(defun agda2-lemma-search-action (query total as-type hits)
  "Show the results HITS of QUERY, which TOTAL definitions match.
AS-TYPE is the type that the query was read as, or nil.  Each hit
has the form (NAME NAME-ANNOTATIONS TYPE TYPE-ANNOTATIONS MODULE
IN-SCOPE NOTES)."
  (declare (agda2-command (string integer (or null string) list)))
  (let ((buffer (get-buffer agda2-lemma-search-buffer-name)))
    (when buffer
      (with-current-buffer buffer
        (when (equal query agda2-ls--sent)
          (agda2-ls--set-results
           (lambda ()
             (when as-type
               (insert (propertize "Also matching the shape of the type: "
                                   'font-lock-face 'shadow)
                       as-type "\n\n"))
             (cl-loop for hit in hits
                      for rank from 1
                      do (agda2-ls--insert-hit rank hit)))
           (cond ((null hits) (format "No match for %s." query))
                 ((> total (length hits))
                  (format "%d matches, the best %d shown.  RET: go to definition, TAB: next."
                          total (length hits)))
                 (t (format "%d match%s.  RET: go to definition, TAB: next."
                            total (if (= total 1) "" "es"))))))))))

;;;; Commands

(defun agda2-ls--source-window ()
  "A window showing the Agda buffer of the search, if any."
  (and (buffer-live-p agda2-ls--source)
       (get-buffer-window agda2-ls--source t)))

(defun agda2-ls--goto (filepos)
  "Go to FILEPOS, in the window of the Agda buffer if there is one."
  (unless filepos (user-error "No definition site known for this result"))
  (let ((win (agda2-ls--source-window)))
    (cond
     (win
      (select-frame-set-input-focus (window-frame win))
      (select-window win)
      (annotation-goto-and-push (current-buffer) (point) filepos))
     ((or (eq agda2-lemma-search-display 'window) (not (display-graphic-p)))
      (annotation-goto filepos t))
     (t
      ;; Do not replace the search in its dedicated frame.
      (select-frame-set-input-focus (make-frame))
      (annotation-goto filepos)))))

(defun agda2-lemma-search-ret ()
  "Search now (in the query), or go to the definition of the result at point."
  (interactive)
  (if (agda2-ls--in-query-p)
      (agda2-ls--search (current-buffer))
    (let ((goto (get-text-property (point) 'agda2-ls-goto)))
      (if (get-text-property (point) 'agda2-ls-hit)
          (agda2-ls--goto goto)
        (message "No result here")))))

(defun agda2-lemma-search-goto-at-mouse (event)
  "Go to the definition of the name clicked on, or of the result."
  (interactive "e")
  (let* ((pos (posn-point (event-end event))))
    (with-current-buffer (window-buffer (posn-window (event-end event)))
      (let ((goto (or (get-text-property pos 'annotation-goto)
                      (get-text-property pos 'agda2-ls-goto))))
        (when goto (agda2-ls--goto goto))))))

(defun agda2-lemma-search-next (&optional backward)
  "Move to the next result (the previous if BACKWARD)."
  (interactive)
  (let ((pos (point)) found)
    (save-excursion
      (while (and (not found)
                  (if backward (> pos (point-min)) (< pos (point-max))))
        (setq pos (if backward
                      (or (previous-single-property-change pos 'agda2-ls-hit-start) (point-min))
                    (or (next-single-property-change pos 'agda2-ls-hit-start) (point-max))))
        (when (get-text-property pos 'agda2-ls-hit-start)
          (setq found pos))))
    (if found
        (progn (goto-char found)
               ;; Put point on the name.
               (skip-chars-forward " 0-9."))
      (message "No more results"))))

(defun agda2-lemma-search-previous ()
  "Move to the previous result."
  (interactive)
  (agda2-lemma-search-next t))

(defun agda2-lemma-search-refresh ()
  "Run the search again, e.g. after the file was reloaded."
  (interactive)
  (agda2-ls--search (current-buffer) t))

(defun agda2-lemma-search-quit ()
  "Close the lemma search."
  (interactive)
  (let ((buffer (current-buffer)))
    (dolist (w (get-buffer-window-list buffer nil t))
      (let ((f (window-frame w)))
        (if (and (equal (frame-parameter f 'name) agda2-lemma-search-frame-name)
                 (cdr (frame-list)))
            (delete-frame f)
          (quit-window nil w))))))

;;;###autoload
(defun agda2-lemma-search (&optional query)
  "Search the loaded libraries for lemmas, as with a web search engine.
The search window shows a query line, typed with the Agda input
method, and the best matching definitions, updated as you type.
With an active region, its text is the initial QUERY."
  (interactive
   (list (when (use-region-p)
           (buffer-substring-no-properties (region-beginning) (region-end)))))
  (let ((source (if (derived-mode-p 'agda2-lemma-search-mode)
                    agda2-ls--source
                  (current-buffer)))
        (buffer (get-buffer-create agda2-lemma-search-buffer-name)))
    (unless (buffer-local-value 'buffer-file-name source)
      (user-error "Run the lemma search from an Agda file"))
    (with-current-buffer buffer
      (unless (derived-mode-p 'agda2-lemma-search-mode)
        (agda2-lemma-search-mode)
        (agda2-ls--setup-buffer ""))
      (setq agda2-ls--source source)
      (when query
        (let ((inhibit-modification-hooks t))
          (delete-region (agda2-ls--query-start) (agda2-ls--query-end))
          (goto-char (agda2-ls--query-start))
          (insert (string-trim query)))
        (agda2-ls--search buffer t)))
    (with-current-buffer buffer
      (goto-char (agda2-ls--query-end)))
    (when (agda2-display-buffer buffer agda2-lemma-search-display
                                agda2-lemma-search-frame-name)
      (goto-char (agda2-ls--query-end)))))

(provide 'agda2-lemma-search)
;;; agda2-lemma-search.el ends here
