import SafePdf.Shell.App.Marks

/-!
# Note-editor modes (task 16.3; Plan.md §6 Phase 16 "Notes UX", §10 `SafePdf/Shell/`)

The Tk-free state machine of the note editor (the Tk viewer's `.note` popup and the macOS
app's `NoteEditor`), after the human's choices of 2026-12-04 (ledger Decisions "16.1 (c)").
Unverified shell code, total, checked by `#guard`s and small theorems. Both shells keep a
`Mode`, feed every user action on the editor to `step` together with the current
`Marks.Store`, and carry out the returned `Effect`s in order.

* **Modes** (`Mode`): `closed`; `view id`, the note shown read-only (text selectable, not
  editable; buttons **Edit** and **Delete**); `edit id`, the text editable (buttons **Save**
  and **Cancel**). The draft lives in the shell's text widget; events that need it carry it.
* **Open** (`Event.openNote id shown`): a note whose stored text is empty or white space (a
  just-created note, 9.r12's "new") opens in edit, any other in view. Opening the note that
  is open keeps its mode and edits (`raise`); opening another one is a click-away for the
  open one (with its widget text `shown`), then opens the new one. An id that is no note of
  the store opens nothing.
* **View**: double-click or Edit → edit. Escape, click-away (the 10.6 transient dismissal)
  and the window's close button close it, through 9.r12 (`Store.onUnsavedClose` with the
  stored text): a note with a text just closes; a note left blank (after saving
  a blank text) is deleted. Delete deletes the note (a highlight's comment goes, the
  highlight stays: the shells' Delete path, `Store.removeWithComment`) and closes. Enter
  and the newline request do nothing (the text is read-only).
* **Edit**: Enter or Save → the widget text is saved (when it differs from the stored one)
  and the note is shown in view. Ctrl+Enter (⌘Enter) → the shell inserts a newline (the
  machine only tells save from newline). **Escape** or Cancel → 9.r12: a note with a stored
  text discards the edits (`reload`) and goes back to view; a new note keeps a typed text
  (saved, view) or is deleted and closed when the widget is blank. **Click-away** → saves
  and closes; a blank widget text deletes the note (a new note left empty, or a note whose
  text was cleared). The window's **close button** → exactly 9.r12 with the widget text (a
  note with a stored text keeps it, the edits are discarded; a new note gets the typed text
  or goes). Delete → deleted, closed.
* **Store changed elsewhere** (`Event.changed`: a delete, undo/redo or import of the
  shell): whenever the open note is no longer a note of the store, any event first closes
  the window (`closeWindow`); otherwise `changed` reloads the stored text in view and keeps
  the edits in edit.
* **Toolbar transients** (`Toolbar.Transient.note`, 10.6): click-away and the close button
  always close (`step_clickAway_closed`, `step_closeButton_closed`), so `Toolbar.onClick`
  keeps holding. Escape goes to the note when it is the topmost transient
  (`Toolbar.onEscape`), but in edit it may only leave edit mode: `escapeCloses` says whether
  the window closes. The Tk viewer's `dismiss .note` must therefore send `escape` (Escape) or
  `clickAway` (a press elsewhere) to the machine instead of `noteDone … close`.

**Effects** (`Effect`), carried out in order; `closeWindow` must be idempotent (the shell may
already have destroyed the window of a deleted note):

| effect | Tcl words (`Effect.words`) | code | shell action |
|---|---|---|---|
| `save id t` | `save ID T` | 0 | store `t` into note `id` (the Save path, `Store.setText`) |
| `delete id` | `delete ID` | 1 | the Delete path (`Store.removeWithComment`) |
| `reload t` | `reload T` | 2 | the widget shows `t` again (edits discarded) |
| `newline` | `newline` | 3 | insert a newline at the insertion cursor |
| `closeWindow` | `close` | 4 | close the editor window |
| `openWindow id t` | `open ID T` | 5 | open the editor of note `id` next to its icon, showing `t` |
| `raise` | `raise` | 6 | bring the open editor to the front and focus it |
| `view` | `view` | 7 | read-only: widget disabled (selectable), buttons Edit + Delete |
| `edit` | `edit` | 8 | editable: widget enabled and focused, buttons Save + Cancel |

**Events** (`Event`): Tcl `emit noteEv WORD …` words (`Event.ofWords`) and C codes
(`Event.ofCode code id text`):

| event | words | code |
|---|---|---|
| `openNote id shown` | `open ID SHOWN` | 0 |
| `doubleClick` | `dblclick` | 1 |
| `editButton` | `editbtn` | 2 |
| `enter t` | `enter T` | 3 |
| `saveButton t` | `savebtn T` | 4 |
| `newline` | `newline` | 5 |
| `escape t` | `escape T` | 6 |
| `cancelButton t` | `cancelbtn T` | 7 |
| `clickAway t` | `clickaway T` | 8 |
| `closeButton t` | `closebtn T` | 9 |
| `deleteButton` | `delete` | 10 |
| `changed` | `changed` | 11 |

`Mode.code` / `Mode.ofCode` encode a mode as `(0 closed | 1 view | 2 edit, id)` for the C API.

Theorems: from `closed` only an open does anything (`step_closed`); the Save, Cancel and Edit
buttons are Enter, Escape and double-click (`step_saveButton`, `step_cancelButton`,
`step_editButton`); the machine never saves or deletes a note it is not showing
(`step_target`); view never saves (`step_view_no_save`); Escape in edit never deletes a note
with a stored text and goes back to view with the stored text (`step_edit_escape_kept`);
click-away, the close button and Delete always close (`step_clickAway_closed`,
`step_closeButton_closed`, `step_deleteButton_closed`); the note `step` leaves open is a note
of the store and is not deleted by the same step (`step_open_note`).
-/

namespace SafePdf.Shell.App.Note

open SafePdf.Shell.App.Marks (Mark Store Unsaved)

/-! ## Modes, events, effects -/

/-- The note editor's mode. -/
inductive Mode where
  /-- No note editor is open. -/
  | closed
  /-- Note `id` is shown read-only (buttons Edit and Delete). -/
  | view (id : Nat)
  /-- Note `id` is being edited (buttons Save and Cancel); the draft is the widget's text. -/
  | edit (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The note the editor shows (`none` when closed). -/
def Mode.id? : Mode → Option Nat
  | .closed => none
  | .view id | .edit id => some id

/-- Whether the editor is open. -/
def Mode.isOpen (m : Mode) : Bool := m.id?.isSome

/-- An action of the user (or of the shell) on the note editor. Events that may need the
widget's text carry it (`shown`, `text`). -/
inductive Event where
  /-- Open note `id` (a click on its icon, a new note, a highlight's Comment); `shown` is the
  text of the editor open now (ignored when closed or in view). -/
  | openNote (id : Nat) (shown : String)
  /-- A double-click in the text. -/
  | doubleClick
  /-- The Edit button (view mode). -/
  | editButton
  /-- Return / Enter (without Ctrl or ⌘) with the widget's text. -/
  | enter (text : String)
  /-- The Save button (edit mode) with the widget's text; the same as `enter`. -/
  | saveButton (text : String)
  /-- Ctrl+Return (⌘Return on macOS): the newline request. -/
  | newline
  /-- Escape with the widget's text. -/
  | escape (text : String)
  /-- The Cancel button (edit mode) with the widget's text; the same as `escape`. -/
  | cancelButton (text : String)
  /-- A press elsewhere in the main window (the 10.6 dismissal) with the widget's text. -/
  | clickAway (text : String)
  /-- The window's close button with the widget's text (9.r12). -/
  | closeButton (text : String)
  /-- The Delete button (view mode). -/
  | deleteButton
  /-- The store changed elsewhere (a delete, undo/redo, an import). -/
  | changed
  deriving DecidableEq, Repr, Inhabited

/-- What the shell must do, in order. -/
inductive Effect where
  /-- Store `text` into note `id` (the Save path). -/
  | save (id : Nat) (text : String)
  /-- Delete note `id` through the Delete path (a highlight's comment goes, the highlight
  stays). -/
  | delete (id : Nat)
  /-- The widget shows `text` again (the edits are discarded). -/
  | reload (text : String)
  /-- Insert a newline at the insertion cursor. -/
  | newline
  /-- Close the editor window (idempotent). -/
  | closeWindow
  /-- Open the editor of note `id` next to its icon, showing `text`. -/
  | openWindow (id : Nat) (text : String)
  /-- Bring the open editor to the front and focus it. -/
  | raise
  /-- Show view mode: text read-only, buttons Edit and Delete. -/
  | view
  /-- Show edit mode: text editable and focused, buttons Save and Cancel. -/
  | edit
  deriving DecidableEq, Repr, Inhabited

/-- The note an effect saves or deletes (`none` for the others). -/
def Effect.target? : Effect → Option Nat
  | .save id _ | .delete id => some id
  | _ => none

/-! ## The machine -/

/-- Whether a text is empty or white space (9.r12's test of a "new" note). -/
def blank (t : String) : Bool := t.trimAscii.isEmpty

/-- Note `id` of the store (`none` when missing or not a note). -/
def noteOf (s : Store) (id : Nat) : Option Mark :=
  match s.find? id with
  | some m => if m.isNote then some m else none
  | none => none

/-- Opening note `id` with no editor open: a new note (blank stored text) in edit, any other
in view; nothing for an id that is no note. -/
def openFresh (s : Store) (id : Nat) : Mode × List Effect :=
  match noteOf s id with
  | some n =>
    if blank n.text then (.edit id, [.openWindow id n.text, .edit])
    else (.view id, [.openWindow id n.text, .view])
  | none => (.closed, [])

/-- Closing note `id` showing `t` without Save (9.r12, `Store.onUnsavedClose`). -/
def unsavedClose (s : Store) (id : Nat) (t : String) : List Effect :=
  match s.onUnsavedClose id t with
  | .keep => [.closeWindow]
  | .save u => [.save id u, .closeWindow]
  | .delete => [.delete id, .closeWindow]

/-- Saving `t` into note `n` (id `id`): nothing when unchanged. -/
def saveIfChanged (n : Mark) (id : Nat) (t : String) : List Effect :=
  if t == n.text then [] else [.save id t]

/-- Click-away in edit: a blank text deletes the note, any other is saved; then the window
closes. -/
def commitClose (n : Mark) (id : Nat) (t : String) : List Effect :=
  if blank t then [.delete id, .closeWindow] else saveIfChanged n id t ++ [.closeWindow]

/-- Switching from the open note `id` to note `j`: the same note is raised; another note of
the store is opened after `closeFx` closed this one; an id that is no note changes nothing. -/
def switchTo (s : Store) (cur : Mode) (id j : Nat) (closeFx : List Effect) :
    Mode × List Effect :=
  if j == id then (cur, [.raise])
  else
    match noteOf s j with
    | some _ => ((openFresh s j).1, closeFx ++ (openFresh s j).2)
    | none => (cur, [])

/-- With no editor open (or after the open note vanished): only an open does something. -/
def fromClosed (s : Store) : Event → Mode × List Effect
  | .openNote j _ => openFresh s j
  | _ => (.closed, [])

/-- An event in view mode of note `n` (id `id`, present in the store). -/
def onView (s : Store) (id : Nat) (n : Mark) : Event → Mode × List Effect
  | .openNote j _ => switchTo s (.view id) id j (unsavedClose s id n.text)
  | .doubleClick | .editButton => (.edit id, [.edit])
  | .enter _ | .saveButton _ | .newline => (.view id, [])
  | .escape _ | .cancelButton _ | .clickAway _ | .closeButton _ =>
    (.closed, unsavedClose s id n.text)
  | .deleteButton => (.closed, [.delete id, .closeWindow])
  | .changed => (.view id, [.reload n.text])

/-- An event in edit mode of note `n` (id `id`, present in the store). -/
def onEdit (s : Store) (id : Nat) (n : Mark) : Event → Mode × List Effect
  | .openNote j shown => switchTo s (.edit id) id j (commitClose n id shown)
  | .doubleClick | .editButton => (.edit id, [])
  | .enter t | .saveButton t => (.view id, saveIfChanged n id t ++ [.view])
  | .newline => (.edit id, [.newline])
  | .escape t | .cancelButton t =>
    match s.onUnsavedClose id t with
    | .keep => (.view id, [.reload n.text, .view])
    | .save u => (.view id, [.save id u, .view])
    | .delete => (.closed, [.delete id, .closeWindow])
  | .clickAway t => (.closed, commitClose n id t)
  | .closeButton t => (.closed, unsavedClose s id t)
  | .deleteButton => (.closed, [.delete id, .closeWindow])
  | .changed => (.edit id, [])

/-- One step of the note editor: the new mode and the effects the shell carries out, in
order, for event `e` in mode `m` over the store `s` (as it is before the effects). When the
open note is no longer a note of `s`, its window is closed first and `e` is handled as from
`closed`. -/
def step (s : Store) (m : Mode) (e : Event) : Mode × List Effect :=
  match m with
  | .closed => fromClosed s e
  | .view id =>
    match noteOf s id with
    | some n => onView s id n e
    | none => ((fromClosed s e).1, .closeWindow :: (fromClosed s e).2)
  | .edit id =>
    match noteOf s id with
    | some n => onEdit s id n e
    | none => ((fromClosed s e).1, .closeWindow :: (fromClosed s e).2)

/-- Whether Escape (with the widget's text `t`) closes the editor in mode `m` (for
`Toolbar.onEscape`: Escape goes to the note popup when it is the topmost transient, but in
edit mode it only leaves edit mode, unless a new note is left blank). -/
def escapeCloses (s : Store) (m : Mode) (t : String) : Bool :=
  m.isOpen && (step s m (.escape t)).1 == .closed

/-- What a store effect does to the store (the shells' Save and Delete paths); the other
effects leave it alone. For tests and reasoning; the shells run their own handlers. -/
def Effect.applyTo (s : Store) : Effect → Store
  | .save id t => s.setText id t
  | .delete id => s.removeWithComment id
  | _ => s

/-- Carries out the store effects of a list in order (`Effect.applyTo`). -/
def applyAll (s : Store) (fx : List Effect) : Store := fx.foldl Effect.applyTo s

/-- `step` with its store effects applied: the store, mode and effects after event `e`. -/
def run (s : Store) (m : Mode) (e : Event) : Store × Mode × List Effect :=
  let r := step s m e
  (applyAll s r.2, r.1, r.2)

/-! ## Encodings for the shells -/

/-- An event from the words of a Tcl `emit noteEv …` (the table in the module doc). -/
def Event.ofWords : List String → Option Event
  | ["open", id, shown] => id.toNat?.map (Event.openNote · shown)
  | ["dblclick"] => some .doubleClick
  | ["editbtn"] => some .editButton
  | ["enter", t] => some (.enter t)
  | ["savebtn", t] => some (.saveButton t)
  | ["newline"] => some .newline
  | ["escape", t] => some (.escape t)
  | ["cancelbtn", t] => some (.cancelButton t)
  | ["clickaway", t] => some (.clickAway t)
  | ["closebtn", t] => some (.closeButton t)
  | ["delete"] => some .deleteButton
  | ["changed"] => some .changed
  | _ => none

/-- The words of an event (`Event.ofWords` reads them back). -/
def Event.words : Event → List String
  | .openNote id shown => ["open", toString id, shown]
  | .doubleClick => ["dblclick"]
  | .editButton => ["editbtn"]
  | .enter t => ["enter", t]
  | .saveButton t => ["savebtn", t]
  | .newline => ["newline"]
  | .escape t => ["escape", t]
  | .cancelButton t => ["cancelbtn", t]
  | .clickAway t => ["clickaway", t]
  | .closeButton t => ["closebtn", t]
  | .deleteButton => ["delete"]
  | .changed => ["changed"]

/-- An event from the C API's `(code, id, text)` (the table in the module doc; `id` only for
`open`, `text` only for the events that carry one). -/
def Event.ofCode (code id : Nat) (text : String) : Option Event :=
  match code with
  | 0 => some (.openNote id text)
  | 1 => some .doubleClick
  | 2 => some .editButton
  | 3 => some (.enter text)
  | 4 => some (.saveButton text)
  | 5 => some .newline
  | 6 => some (.escape text)
  | 7 => some (.cancelButton text)
  | 8 => some (.clickAway text)
  | 9 => some (.closeButton text)
  | 10 => some .deleteButton
  | 11 => some .changed
  | _ => none

/-- The C API's `(code, id, text)` of an event (`Event.ofCode` reads it back). -/
def Event.code : Event → Nat × Nat × String
  | .openNote id shown => (0, id, shown)
  | .doubleClick => (1, 0, "")
  | .editButton => (2, 0, "")
  | .enter t => (3, 0, t)
  | .saveButton t => (4, 0, t)
  | .newline => (5, 0, "")
  | .escape t => (6, 0, t)
  | .cancelButton t => (7, 0, t)
  | .clickAway t => (8, 0, t)
  | .closeButton t => (9, 0, t)
  | .deleteButton => (10, 0, "")
  | .changed => (11, 0, "")

/-- The words of an effect for a Tcl shell (the table in the module doc). -/
def Effect.words : Effect → List String
  | .save id t => ["save", toString id, t]
  | .delete id => ["delete", toString id]
  | .reload t => ["reload", t]
  | .newline => ["newline"]
  | .closeWindow => ["close"]
  | .openWindow id t => ["open", toString id, t]
  | .raise => ["raise"]
  | .view => ["view"]
  | .edit => ["edit"]

/-- The C API's `(code, id, text)` of an effect (id 0 and text "" where unused). -/
def Effect.code : Effect → Nat × Nat × String
  | .save id t => (0, id, t)
  | .delete id => (1, id, "")
  | .reload t => (2, 0, t)
  | .newline => (3, 0, "")
  | .closeWindow => (4, 0, "")
  | .openWindow id t => (5, id, t)
  | .raise => (6, 0, "")
  | .view => (7, 0, "")
  | .edit => (8, 0, "")

/-- An effect from its C code (`Effect.code` read back). -/
def Effect.ofCode (code id : Nat) (text : String) : Option Effect :=
  match code with
  | 0 => some (.save id text)
  | 1 => some (.delete id)
  | 2 => some (.reload text)
  | 3 => some .newline
  | 4 => some .closeWindow
  | 5 => some (.openWindow id text)
  | 6 => some .raise
  | 7 => some .view
  | 8 => some .edit
  | _ => none

/-- A mode as `(kind, id)`: 0 closed (id 0), 1 view, 2 edit. -/
def Mode.code : Mode → Nat × Nat
  | .closed => (0, 0)
  | .view id => (1, id)
  | .edit id => (2, id)

/-- A mode from `Mode.code` (an unknown kind is `closed`). -/
def Mode.ofCode (kind id : Nat) : Mode :=
  match kind with
  | 1 => .view id
  | 2 => .edit id
  | _ => .closed

/-- `Mode.ofCode` reads `Mode.code` back. -/
theorem Mode.ofCode_code (m : Mode) : Mode.ofCode m.code.1 m.code.2 = m := by
  cases m <;> rfl

/-- `Event.ofCode` reads `Event.code` back. -/
theorem Event.ofCode_code (e : Event) : Event.ofCode e.code.1 e.code.2.1 e.code.2.2 = some e := by
  cases e <;> rfl

/-- `Effect.ofCode` reads `Effect.code` back. -/
theorem Effect.ofCode_code (x : Effect) :
    Effect.ofCode x.code.1 x.code.2.1 x.code.2.2 = some x := by
  cases x <;> rfl

/-! ## Laws -/

/-- From `closed`, only an open does anything. -/
theorem step_closed (s : Store) (e : Event) (h : ∀ j t, e ≠ .openNote j t) :
    step s .closed e = (.closed, []) := by
  cases e with
  | openNote j t => exact absurd rfl (h j t)
  | _ => rfl

/-- The Save button is Enter. -/
theorem step_saveButton (s : Store) (m : Mode) (t : String) :
    step s m (.saveButton t) = step s m (.enter t) := by
  cases m <;> simp only [step] <;> (try split) <;> rfl

/-- The Cancel button is Escape. -/
theorem step_cancelButton (s : Store) (m : Mode) (t : String) :
    step s m (.cancelButton t) = step s m (.escape t) := by
  cases m <;> simp only [step] <;> (try split) <;> rfl

/-- The Edit button is a double-click. -/
theorem step_editButton (s : Store) (m : Mode) :
    step s m .editButton = step s m .doubleClick := by
  cases m <;> simp only [step] <;> (try split) <;> rfl

/-- Effects that target no note. -/
private def untargeted (fx : List Effect) : Prop := ∀ x ∈ fx, x.target? = none

/-- Effects that save or delete only note `id`. -/
private def onlyAt (id : Nat) (fx : List Effect) : Prop := ∀ x ∈ fx, ∀ j, x.target? = some j → j = id

private theorem openFresh_untargeted (s : Store) (j : Nat) : untargeted (openFresh s j).2 := by
  unfold openFresh untargeted
  split
  · split <;> simp [Effect.target?]
  · simp

private theorem fromClosed_untargeted (s : Store) (e : Event) : untargeted (fromClosed s e).2 := by
  cases e <;> first | exact openFresh_untargeted s _ | simp [fromClosed, untargeted]

private theorem unsavedClose_onlyAt (s : Store) (id : Nat) (t : String) :
    onlyAt id (unsavedClose s id t) := by
  unfold unsavedClose onlyAt
  split <;> simp [Effect.target?]

private theorem commitClose_onlyAt (n : Mark) (id : Nat) (t : String) :
    onlyAt id (commitClose n id t) := by
  unfold commitClose saveIfChanged onlyAt
  split
  · simp [Effect.target?]
  · split <;> simp [Effect.target?]

private theorem switchTo_onlyAt (s : Store) (cur : Mode) (id j : Nat) (fx : List Effect)
    (h : onlyAt id fx) : onlyAt id (switchTo s cur id j fx).2 := by
  unfold switchTo
  split
  · simp [onlyAt, Effect.target?]
  · split
    · intro x hx k hk
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx k hk
      · rw [openFresh_untargeted s j x hx] at hk; cases hk
    · simp [onlyAt]

/-- The machine never saves or deletes a note it is not showing: every `save` and `delete`
of a step targets the note open before it. -/
theorem step_target (s : Store) (m : Mode) (e : Event) (x : Effect) (hx : x ∈ (step s m e).2)
    (j : Nat) (hj : x.target? = some j) : m.id? = some j := by
  cases m with
  | closed =>
    rw [fromClosed_untargeted s e x hx] at hj; cases hj
  | view id =>
    simp only [step] at hx
    split at hx
    · rename_i n _
      have : onlyAt id (onView s id n e).2 := by
        cases e <;> simp only [onView] <;>
          first
          | exact switchTo_onlyAt _ _ _ _ _ (unsavedClose_onlyAt _ _ _)
          | exact unsavedClose_onlyAt _ _ _
          | simp [onlyAt, Effect.target?]
      simp [Mode.id?, this x hx j hj]
    · rcases List.mem_cons.mp hx with hx | hx
      · subst hx; cases hj
      · rw [fromClosed_untargeted s e x hx] at hj; cases hj
  | edit id =>
    simp only [step] at hx
    split at hx
    · rename_i n _
      have : onlyAt id (onEdit s id n e).2 := by
        cases e <;> simp only [onEdit] <;>
          first
          | exact switchTo_onlyAt _ _ _ _ _ (commitClose_onlyAt _ _ _)
          | exact commitClose_onlyAt _ _ _
          | exact unsavedClose_onlyAt _ _ _
          | (unfold saveIfChanged; split <;> simp [onlyAt, Effect.target?])
          | (split <;> simp [onlyAt, Effect.target?])
          | simp [onlyAt, Effect.target?]
      simp [Mode.id?, this x hx j hj]
    · rcases List.mem_cons.mp hx with hx | hx
      · subst hx; cases hj
      · rw [fromClosed_untargeted s e x hx] at hj; cases hj

private theorem noteOf_some {s : Store} {id : Nat} {n : Mark} (h : noteOf s id = some n) :
    s.find? id = some n ∧ n.isNote = true := by
  unfold noteOf at h
  split at h
  · split at h
    · cases h; constructor <;> assumption
    · cases h
  · cases h

/-- Escape (or Cancel) in edit never deletes a note with a stored text: the edits are
discarded and the note is shown again in view. -/
theorem step_edit_escape_kept (s : Store) (id : Nat) (n : Mark) (t : String)
    (h : noteOf s id = some n) (hn : blank n.text = false) :
    step s (.edit id) (.escape t) = (.view id, [.reload n.text, .view]) := by
  obtain ⟨hf, hnote⟩ := noteOf_some h
  have hk : s.onUnsavedClose id t = .keep := by
    unfold Store.onUnsavedClose
    rw [hf]
    simp only [blank] at hn
    simp [hn]
  simp [step, h, onEdit, hk]

/-- In view mode nothing is saved (the text is read-only). -/
theorem step_view_no_save (s : Store) (id : Nat) (e : Event) (j : Nat) (t : String) :
    Effect.save j t ∉ (step s (.view id) e).2 := by
  have hu : ∀ n : Mark, noteOf s id = some n → Effect.save j t ∉ unsavedClose s id n.text := by
    intro n h
    obtain ⟨hf, hnote⟩ := noteOf_some h
    unfold unsavedClose Store.onUnsavedClose
    rw [hf]
    simp only [hnote, Bool.not_true, Bool.false_or]
    split
    · simp
    · rename_i u hs
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i h1 h2; simp_all
    · simp
  intro hx
  simp only [step] at hx
  split at hx
  · rename_i n hn
    cases e with
    | openNote k sh =>
      simp only [onView, switchTo] at hx
      split at hx
      · simp at hx
      · split at hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hu n hn hx
          · have := openFresh_untargeted s k _ hx; simp [Effect.target?] at this
        · simp at hx
    | escape _ | cancelButton _ | clickAway _ | closeButton _ => exact hu n hn hx
    | _ => simp [onView] at hx
  · rcases List.mem_cons.mp hx with hx | hx
    · cases hx
    · have := fromClosed_untargeted s e _ hx; simp [Effect.target?] at this

/-- Click-away always closes the editor (the 10.6 dismissal keeps holding). -/
theorem step_clickAway_closed (s : Store) (m : Mode) (t : String) :
    (step s m (.clickAway t)).1 = .closed := by
  cases m <;> simp only [step] <;> (try split) <;> rfl

/-- The window's close button always closes the editor (9.r12). -/
theorem step_closeButton_closed (s : Store) (m : Mode) (t : String) :
    (step s m (.closeButton t)).1 = .closed := by
  cases m <;> simp only [step] <;> (try split) <;> rfl

/-- Delete always closes the editor. -/
theorem step_deleteButton_closed (s : Store) (m : Mode) :
    (step s m .deleteButton).1 = .closed := by
  cases m <;> simp only [step] <;> (try split) <;> rfl

private theorem openFresh_note (s : Store) (j k : Nat) (h : (openFresh s j).1.id? = some k) :
    k = j ∧ (noteOf s j).isSome := by
  unfold openFresh at h
  split at h
  · rename_i n hn
    rw [hn]
    split at h <;> simp_all [Mode.id?]
  · simp [Mode.id?] at h

private theorem fromClosed_note (s : Store) (e : Event) (k : Nat)
    (h : (fromClosed s e).1.id? = some k) : (noteOf s k).isSome := by
  cases e with
  | openNote j _ => obtain ⟨rfl, h⟩ := openFresh_note s j k h; exact h
  | _ => simp [fromClosed, Mode.id?] at h

private theorem switchTo_note (s : Store) (cur : Mode) (id j k : Nat) (fx : List Effect)
    (hcur : cur.id? = some id) (hid : (noteOf s id).isSome) (hfx : onlyAt id fx)
    (h : (switchTo s cur id j fx).1.id? = some k) :
    (noteOf s k).isSome ∧ Effect.delete k ∉ (switchTo s cur id j fx).2 := by
  unfold switchTo at h ⊢
  split at h
  · rw [hcur] at h; cases h; simp_all
  · rename_i hne
    split at h
    · obtain ⟨rfl, hk⟩ := openFresh_note s j k h
      refine ⟨hk, ?_⟩
      simp only [hne]
      intro hx
      rcases List.mem_append.mp hx with hx | hx
      · have := hfx _ hx k rfl; simp_all
      · have := openFresh_untargeted s k _ hx; simp [Effect.target?] at this
    · rw [hcur] at h; cases h; simp_all

/-- The note `step` leaves open is a note of the store, and the same step does not delete
it. -/
theorem step_open_note (s : Store) (m : Mode) (e : Event) (k : Nat)
    (h : (step s m e).1.id? = some k) :
    (noteOf s k).isSome ∧ Effect.delete k ∉ (step s m e).2 := by
  have closedCase : (fromClosed s e).1.id? = some k →
      (noteOf s k).isSome ∧ Effect.delete k ∉ Effect.closeWindow :: (fromClosed s e).2 := by
    intro h
    refine ⟨fromClosed_note s e k h, ?_⟩
    intro hx
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx
    · have := fromClosed_untargeted s e _ hx; simp [Effect.target?] at this
  cases m with
  | closed =>
    refine ⟨fromClosed_note s e k h, ?_⟩
    intro hx
    have := fromClosed_untargeted s e _ hx; simp [Effect.target?] at this
  | view id =>
    simp only [step] at h ⊢
    split at h
    · rename_i n hn
      have hid : (noteOf s id).isSome := by simp [hn]
      cases e with
      | openNote j _ =>
        exact switchTo_note s _ id j k _ rfl hid (unsavedClose_onlyAt _ _ _) h
      | doubleClick | editButton | enter _ | saveButton _ | newline | changed =>
        simp only [onView, Mode.id?, Option.some.injEq] at h
        subst h; simp [onView, hid]
      | _ => simp [onView, Mode.id?] at h
    · exact closedCase h
  | edit id =>
    simp only [step] at h ⊢
    split at h
    · rename_i n hn
      have hid : (noteOf s id).isSome := by simp [hn]
      cases e with
      | openNote j _ =>
        exact switchTo_note s _ id j k _ rfl hid (commitClose_onlyAt _ _ _) h
      | doubleClick | editButton | newline | changed =>
        simp only [onEdit, Mode.id?, Option.some.injEq] at h
        subst h; simp [onEdit, hid]
      | enter t | saveButton t =>
        simp only [onEdit, Mode.id?, Option.some.injEq] at h
        subst h
        refine ⟨hid, ?_⟩
        simp only [onEdit, saveIfChanged]
        split <;> simp
      | escape t | cancelButton t =>
        simp only [onEdit] at h ⊢
        split at h
        · simp only [Mode.id?, Option.some.injEq] at h; subst h; simp_all
        · simp only [Mode.id?, Option.some.injEq] at h; subst h; simp_all
        · simp [Mode.id?] at h
      | _ => simp [onEdit, Mode.id?] at h
    · exact closedCase h

/-! ## Checks -/

open SafePdf.Core.Raster.Geom (Box)

/-- The quads of the sample highlight. -/
private def q : Box := ⟨100, 698, 166, 708⟩

/-- A store: 1 a note with a text, 2 a new (empty) note, 3 a highlight, 4 its comment,
5 a note with white space only, 6 a note "x". Notes at points, except the comment, anchored to the
highlight's quads through `Marks.noteAnchor` (no `Anchor.quads` is built here). A function, as
test-only constants must be (they would be evaluated at program start). -/
private def st (_ : Unit) : Store :=
  let s : Store := {}
  let (s, _) := s.addNote 0 .yellow "hello" (.point ⟨300, 400⟩)
  let (s, _) := s.addNote 0 .yellow "" (.point ⟨100, 100⟩)
  let (s, _) := (s.addHighlight 0 .green [q]).getD (s, 0)
  let (s, _) := s.addNote 0 .green "comment" ((Marks.noteAnchor [q] none).getD (.point ⟨0, 0⟩))
  let (s, _) := s.addNote 1 .blue " \n\t" (.point ⟨50, 50⟩)
  let (s, _) := s.addNote 1 .red "x" (.point ⟨60, 60⟩)
  s

-- The sample store.
#guard (st ()).marks.map (·.id) == #[1, 2, 3, 4, 5, 6]
#guard ((noteOf (st ()) 1).map (·.text)) == some "hello" && (noteOf (st ()) 3).isNone &&
  (noteOf (st ()) 9).isNone

/-! ### From `closed` -/

-- Open: a note with a text in view, a new note (empty or white space) in edit.
#guard step (st ()) .closed (.openNote 1 "") == (.view 1, [.openWindow 1 "hello", .view])
#guard step (st ()) .closed (.openNote 2 "") == (.edit 2, [.openWindow 2 "", .edit])
#guard step (st ()) .closed (.openNote 5 "junk") == (.edit 5, [.openWindow 5 " \n\t", .edit])
#guard step (st ()) .closed (.openNote 4 "") == (.view 4, [.openWindow 4 "comment", .view])
-- A highlight or a missing id opens nothing.
#guard step (st ()) .closed (.openNote 3 "") == (.closed, [])
#guard step (st ()) .closed (.openNote 9 "") == (.closed, [])
-- Every other event does nothing.
#guard [Event.doubleClick, .editButton, .enter "a", .saveButton "a", .newline, .escape "a",
  .cancelButton "a", .clickAway "a", .closeButton "a", .deleteButton, .changed].all
  fun e => step (st ()) .closed e == (.closed, [])

/-! ### View mode -/

-- Reopening the same note raises it; another note is a click-away (view: just closes) then
-- opens; a non-note changes nothing.
#guard step (st ()) (.view 1) (.openNote 1 "hello") == (.view 1, [.raise])
#guard step (st ()) (.view 1) (.openNote 6 "hello") ==
  (.view 6, [.closeWindow, .openWindow 6 "x", .view])
#guard step (st ()) (.view 1) (.openNote 2 "hello") ==
  (.edit 2, [.closeWindow, .openWindow 2 "", .edit])
#guard step (st ()) (.view 1) (.openNote 3 "hello") == (.view 1, [])
#guard step (st ()) (.view 1) (.openNote 9 "hello") == (.view 1, [])
-- Double-click and Edit enter edit mode.
#guard step (st ()) (.view 1) .doubleClick == (.edit 1, [.edit])
#guard step (st ()) (.view 1) .editButton == (.edit 1, [.edit])
-- Enter, Save and the newline request do nothing in view.
#guard step (st ()) (.view 1) (.enter "hello") == (.view 1, [])
#guard step (st ()) (.view 1) (.saveButton "hello") == (.view 1, [])
#guard step (st ()) (.view 1) .newline == (.view 1, [])
-- Escape, Cancel, click-away and the close button close (the stored text stays).
#guard [Event.escape "hello", .cancelButton "hello", .clickAway "hello", .closeButton "hello",
  .escape "other"].all fun e => step (st ()) (.view 1) e == (.closed, [.closeWindow])
-- Delete deletes and closes (a comment: its highlight stays, see the run checks).
#guard step (st ()) (.view 1) .deleteButton == (.closed, [.delete 1, .closeWindow])
#guard step (st ()) (.view 4) .deleteButton == (.closed, [.delete 4, .closeWindow])
-- A store change reloads the stored text.
#guard step (st ()) (.view 1) .changed == (.view 1, [.reload "hello"])
-- A blank note in view (a blank text was saved) is deleted when it closes (9.r12).
#guard [Event.escape "", .cancelButton "", .clickAway "", .closeButton ""].all
  fun e => step (st ()) (.view 2) e == (.closed, [.delete 2, .closeWindow])
#guard step (st ()) (.view 2) (.openNote 1 "") ==
  (.view 1, [.delete 2, .closeWindow, .openWindow 1 "hello", .view])

/-! ### Edit mode, a note with a text -/

-- Reopening keeps the mode and the edits; another note: click-away (save, close), then open.
#guard step (st ()) (.edit 1) (.openNote 1 "draft") == (.edit 1, [.raise])
#guard step (st ()) (.edit 1) (.openNote 6 "draft") ==
  (.view 6, [.save 1 "draft", .closeWindow, .openWindow 6 "x", .view])
#guard step (st ()) (.edit 1) (.openNote 6 "hello") ==
  (.view 6, [.closeWindow, .openWindow 6 "x", .view])
#guard step (st ()) (.edit 1) (.openNote 2 "") ==
  (.edit 2, [.delete 1, .closeWindow, .openWindow 2 "", .edit])
#guard step (st ()) (.edit 1) (.openNote 3 "draft") == (.edit 1, [])
-- Double-click and Edit do nothing more.
#guard step (st ()) (.edit 1) .doubleClick == (.edit 1, [])
#guard step (st ()) (.edit 1) .editButton == (.edit 1, [])
-- Enter / Save: save (when changed), back to view.
#guard step (st ()) (.edit 1) (.enter "new\ntext") == (.view 1, [.save 1 "new\ntext", .view])
#guard step (st ()) (.edit 1) (.saveButton "new") == (.view 1, [.save 1 "new", .view])
#guard step (st ()) (.edit 1) (.enter "hello") == (.view 1, [.view])
-- Saving a blank text is explicit: saved, view (closing it later deletes it).
#guard step (st ()) (.edit 1) (.enter "") == (.view 1, [.save 1 "", .view])
-- The newline request.
#guard step (st ()) (.edit 1) .newline == (.edit 1, [.newline])
-- Escape / Cancel: edits discarded, back to view, even when the widget was cleared.
#guard step (st ()) (.edit 1) (.escape "draft") == (.view 1, [.reload "hello", .view])
#guard step (st ()) (.edit 1) (.cancelButton "") == (.view 1, [.reload "hello", .view])
-- Click-away: saved and closed; unchanged: closed; cleared: deleted.
#guard step (st ()) (.edit 1) (.clickAway "draft") == (.closed, [.save 1 "draft", .closeWindow])
#guard step (st ()) (.edit 1) (.clickAway "hello") == (.closed, [.closeWindow])
#guard step (st ()) (.edit 1) (.clickAway " \n") == (.closed, [.delete 1, .closeWindow])
-- The close button: 9.r12, the stored text stays (edits discarded), even when cleared.
#guard step (st ()) (.edit 1) (.closeButton "draft") == (.closed, [.closeWindow])
#guard step (st ()) (.edit 1) (.closeButton "") == (.closed, [.closeWindow])
-- Delete.
#guard step (st ()) (.edit 1) .deleteButton == (.closed, [.delete 1, .closeWindow])
-- A store change keeps the edits.
#guard step (st ()) (.edit 1) .changed == (.edit 1, [])

/-! ### Edit mode, a new note (stored text empty or white space) -/

#guard step (st ()) (.edit 2) (.openNote 2 "typing") == (.edit 2, [.raise])
#guard step (st ()) (.edit 2) (.openNote 1 "typed") ==
  (.view 1, [.save 2 "typed", .closeWindow, .openWindow 1 "hello", .view])
#guard step (st ()) (.edit 2) (.openNote 1 "") ==
  (.view 1, [.delete 2, .closeWindow, .openWindow 1 "hello", .view])
#guard step (st ()) (.edit 2) .doubleClick == (.edit 2, [])
#guard step (st ()) (.edit 2) (.enter "first") == (.view 2, [.save 2 "first", .view])
#guard step (st ()) (.edit 2) (.enter "") == (.view 2, [.view])
#guard step (st ()) (.edit 2) .newline == (.edit 2, [.newline])
-- Escape: a typed text is kept and the note stays open in view; blank: deleted and closed.
#guard step (st ()) (.edit 2) (.escape "typed") == (.view 2, [.save 2 "typed", .view])
#guard step (st ()) (.edit 2) (.cancelButton "typed") == (.view 2, [.save 2 "typed", .view])
#guard step (st ()) (.edit 2) (.escape "") == (.closed, [.delete 2, .closeWindow])
#guard step (st ()) (.edit 5) (.escape "  ") == (.closed, [.delete 5, .closeWindow])
-- Click-away: saved and closed; left empty: deleted.
#guard step (st ()) (.edit 2) (.clickAway "typed") == (.closed, [.save 2 "typed", .closeWindow])
#guard step (st ()) (.edit 2) (.clickAway "\n") == (.closed, [.delete 2, .closeWindow])
-- The close button: 9.r12.
#guard step (st ()) (.edit 2) (.closeButton "typed") == (.closed, [.save 2 "typed", .closeWindow])
#guard step (st ()) (.edit 2) (.closeButton "") == (.closed, [.delete 2, .closeWindow])
#guard step (st ()) (.edit 2) .deleteButton == (.closed, [.delete 2, .closeWindow])
#guard step (st ()) (.edit 2) .changed == (.edit 2, [])

/-! ### The open note is gone (deleted or undone elsewhere) -/

#guard [Mode.view 9, .edit 9, .view 3, .edit 3].all fun m =>
  [Event.doubleClick, .editButton, .enter "a", .saveButton "a", .newline, .escape "a",
    .cancelButton "a", .clickAway "a", .closeButton "a", .deleteButton, .changed].all
    fun e => step (st ()) m e == (.closed, [.closeWindow])
#guard step (st ()) (.edit 9) (.openNote 1 "draft") ==
  (.view 1, [.closeWindow, .openWindow 1 "hello", .view])
#guard step (st ()) (.view 9) (.openNote 9 "") == (.closed, [.closeWindow])
#guard step ((st ()).remove 1) (.edit 1) .changed == (.closed, [.closeWindow])

/-! ### Escape for the toolbar's transients -/

#guard escapeCloses (st ()) (.view 1) "" && !escapeCloses (st ()) (.edit 1) "draft" &&
  !escapeCloses (st ()) (.edit 2) "typed" && escapeCloses (st ()) (.edit 2) "" &&
  !escapeCloses (st ()) .closed ""

/-! ### Store effects (`run`) -/

-- Delete of a comment: the comment goes, its highlight stays.
#guard let (s, m, _) := run (st ()) (.view 4) .deleteButton
  m == .closed && s.marks.map (·.id) == #[1, 2, 3, 5, 6]
-- Save then reopen: the note opens in view with its text.
#guard let (s, m, _) := run (st ()) (.edit 2) (.enter "first")
  m == .view 2 && (noteOf s 2).map (·.text) == some "first" &&
  step s .closed (.openNote 2 "") == (.view 2, [.openWindow 2 "first", .view])
-- Saving a blank text, then Escape in view: the blank note is deleted.
#guard let (s, _, _) := run (st ()) (.edit 1) (.enter "")
  let (s, m, _) := run s (.view 1) (.escape "")
  m == .closed && (s.find? 1).isNone

/-! ### Encodings -/

private def allEvents (_ : Unit) : List Event :=
  [.openNote 7 "a b", .doubleClick, .editButton, .enter "x\ny", .saveButton "", .newline,
    .escape "{", .cancelButton "}", .clickAway "$x", .closeButton "[y]", .deleteButton, .changed]

#guard (allEvents ()).all fun e => Event.ofWords e.words == some e
#guard (allEvents ()).all fun e => Event.ofCode e.code.1 e.code.2.1 e.code.2.2 == some e
#guard Event.ofWords ["open", "x", ""] == none && Event.ofWords ["enter"] == none &&
  Event.ofWords [] == none && Event.ofCode 12 0 "" == none
#guard ([Effect.save 1 "a", .delete 2, .reload "r", .newline, .closeWindow, .openWindow 3 "t",
  .raise, .view, .edit].map Effect.words) ==
  [["save", "1", "a"], ["delete", "2"], ["reload", "r"], ["newline"], ["close"],
    ["open", "3", "t"], ["raise"], ["view"], ["edit"]]
#guard [Mode.closed, .view 4, .edit 5].all fun m => Mode.ofCode m.code.1 m.code.2 == m
#guard Effect.ofCode 9 0 "" == none

end SafePdf.Shell.App.Note
