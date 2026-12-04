import SafePdf.Shell.App.Note

/-!
# Note-editor modes (task 16.3)

Plan.md §6 Phase 16 ("Notes UX"; exit criterion M16 (3)). The pure module
`SafePdf.Shell.App.Note` checks every single transition with `#guard`s and proves its laws;
this suite drives the machine like a shell does, through a model of the editor window
(`Win`: which note it shows, its text, whether the text is editable) that carries out the
effects in order:

* scripted sessions of M16 (3): a note opens read-only, double-click enters edit, Enter
  saves and returns to read-only, Ctrl+Enter inserts a newline; a new note opens in edit;
  Escape, click-away, the close button, Delete and switching notes as decided in 16.1 (c);
* every sequence of up to four user actions (opening each note, a highlight and a missing
  id, the buttons and keys, typing, a delete elsewhere) from a closed editor over a store
  with a note, a new note, a highlight and its comment, and a white-space note, checking
  after each step: the window agrees with the mode (closed ↔ no window; view ↔ read-only,
  showing the stored text; edit ↔ editable, the same note); only the shown note is saved or
  deleted; a highlight is never deleted; a closed editor never leaves its note blank in the
  store; Escape in edit never deletes a note with a stored text.
-/

namespace SafePdf.Tests.NoteModes

open SafePdf.Core.Raster.Geom (Box)
open SafePdf.Shell.App.Marks (Store Mark)
open SafePdf.Shell.App.Note

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL note-modes: {what}"
  return 1

/-- The editor window as a shell has it. -/
structure Win where
  /-- The note shown (`none`: no window). -/
  shows : Option Nat := none
  /-- The widget's text. -/
  text : String := ""
  /-- Whether the text is editable. -/
  editable : Bool := false
  deriving Repr, Inhabited

/-- Carries out one effect on the store and the window. -/
def apply1 (sw : Store × Win) : Effect → Store × Win
  | .save id t => (sw.1.setText id t, sw.2)
  | .delete id => (sw.1.removeWithComment id, sw.2)
  | .reload t => (sw.1, { sw.2 with text := t })
  | .newline => (sw.1, { sw.2 with text := sw.2.text ++ "\n" })
  | .closeWindow => (sw.1, {})
  | .openWindow id t => (sw.1, { shows := some id, text := t, editable := false })
  | .raise => sw
  | .view => (sw.1, { sw.2 with editable := false })
  | .edit => (sw.1, { sw.2 with editable := true })

/-- The whole state of a session: store, mode, window. -/
structure Sess where
  /-- The marks. -/
  store : Store
  /-- The machine's mode. -/
  mode : Mode := .closed
  /-- The window. -/
  win : Win := {}
  deriving Inhabited

/-- A user action: an event of the machine built from the window's text, typing into an
editable widget, or a delete elsewhere (the Delete key on a selected mark), which the shell
follows with `changed`. -/
inductive Act where
  /-- Open note (or mark) `id`. -/
  | openIt (id : Nat)
  /-- Double-click in the text. -/
  | dbl
  /-- The Edit button. -/
  | editBtn
  /-- Return. -/
  | enter
  /-- The Save button. -/
  | saveBtn
  /-- Ctrl+Return. -/
  | newline
  /-- Escape. -/
  | escape
  /-- The Cancel button. -/
  | cancel
  /-- A press elsewhere in the main window. -/
  | clickAway
  /-- The window's close button. -/
  | closeBtn
  /-- The Delete button. -/
  | delete
  /-- Replace the widget's text (only when it is editable). -/
  | type (t : String)
  /-- Delete mark `id` elsewhere, then tell the machine. -/
  | deleteElsewhere (id : Nat)
  deriving Repr, Inhabited

/-- The event an action sends (`none`: no event). -/
def Act.event (w : Win) : Act → Option Event
  | .openIt id => some (.openNote id w.text)
  | .dbl => some .doubleClick
  | .editBtn => some .editButton
  | .enter => some (.enter w.text)
  | .saveBtn => some (.saveButton w.text)
  | .newline => some .newline
  | .escape => some (.escape w.text)
  | .cancel => some (.cancelButton w.text)
  | .clickAway => some (.clickAway w.text)
  | .closeBtn => some (.closeButton w.text)
  | .delete => some .deleteButton
  | .type _ => none
  | .deleteElsewhere _ => some .changed

/-- One step of a session: the store, mode and window after action `a`, with the effects. -/
def Sess.act (s : Sess) (a : Act) : Sess × List Effect :=
  match a with
  | .type t => (if s.win.editable then { s with win := { s.win with text := t } } else s, [])
  | _ =>
    let store := match a with
      | .deleteElsewhere id => s.store.removeWithComment id
      | _ => s.store
    match a.event s.win with
    | some e =>
      let (m, fx) := step store s.mode e
      let (st, w) := fx.foldl apply1 (store, s.win)
      ({ store := st, mode := m, win := w }, fx)
    | none => (s, [])

/-- Runs a list of actions. -/
def Sess.acts (s : Sess) (as : List Act) : Sess := as.foldl (fun s a => (s.act a).1) s

/-- The quads of the sample highlight. -/
def q : Box := ⟨100, 698, 166, 708⟩

/-- 1 "hello", 2 a new (empty) note, 3 a highlight, 4 its comment "comment", 5 white space
only, 6 "x". -/
def sample (_ : Unit) : Store :=
  let s : Store := {}
  let (s, _) := s.addNote 0 .yellow "hello" (.point ⟨300, 400⟩)
  let (s, _) := s.addNote 0 .yellow "" (.point ⟨100, 100⟩)
  let (s, _) := (s.addHighlight 0 .green [q]).getD (s, 0)
  let (s, _) := s.addNote 0 .green "comment"
    ((SafePdf.Shell.App.Marks.noteAnchor [q] none).getD (.point ⟨0, 0⟩))
  let (s, _) := s.addNote 1 .blue " \n\t" (.point ⟨50, 50⟩)
  let (s, _) := s.addNote 1 .red "x" (.point ⟨60, 60⟩)
  s

/-- A fresh session over the sample store. -/
def start (_ : Unit) : Sess := { store := sample () }

/-- The stored text of note `id` (`none` when gone). -/
def textOf (s : Sess) (id : Nat) : Option String := (noteOf s.store id).map (·.text)

/-- Whether the window agrees with the mode: closed ↔ no window; view ↔ the note's window,
read-only, showing the stored text; edit ↔ the note's window, editable. -/
def consistent (s : Sess) : Bool :=
  match s.mode with
  | .closed => s.win.shows.isNone
  | .view id => s.win.shows == some id && !s.win.editable && textOf s id == some s.win.text
  | .edit id => s.win.shows == some id && s.win.editable && (noteOf s.store id).isSome

/-- The invariants of one step from `s` by `a` (see the module doc). -/
def stepOk (s : Sess) (a : Act) : Bool :=
  let (s', fx) := s.act a
  let targetsOk := fx.all fun x => match x.target? with
    | some j => s.mode.id? == some j
    | none => true
  let highlightKept := (s.store.find? 3).isNone || (s'.store.find? 3).isSome ||
    (match a with | .deleteElsewhere _ => true | _ => false)
  let closedNotBlank := match s.mode, s'.mode with
    | .view id, .closed | .edit id, .closed =>
      (textOf s' id).all (!blank ·)
    | _, _ => true
  let escapeKeeps := match s.mode, a with
    | .edit id, .escape | .edit id, .cancel =>
      (textOf s id).all blank || textOf s' id == textOf s id
    | _, _ => true
  consistent s' && targetsOk && highlightKept && closedNotBlank && escapeKeeps

/-- The actions explored. -/
def actions (_ : Unit) : List Act :=
  [.openIt 1, .openIt 2, .openIt 4, .openIt 5, .openIt 3, .openIt 9, .dbl, .editBtn, .enter,
    .saveBtn, .newline, .escape, .cancel, .clickAway, .closeBtn, .delete, .type "typed",
    .type "", .type " ", .deleteElsewhere 1, .deleteElsewhere 3]

/-- Explores every sequence of at most `depth` actions from `s`; returns the number of
steps checked and the first failing sequence (reversed), if any. -/
def explore (depth : Nat) (s : Sess) (path : List Act) : Nat × Option (List Act) :=
  match depth with
  | 0 => (0, none)
  | d + 1 =>
    (actions ()).foldl (fun (n, bad) a =>
      if bad.isSome then (n, bad)
      else if !stepOk s a then (n + 1, some (a :: path))
      else
        let (k, b) := explore d (s.act a).1 (a :: path)
        (n + 1 + k, b)) (0, none)

/-- Runs the suite. -/
def run : IO Nat := do
  let mut f := 0
  let s0 := start ()
  f := f + (← check "start consistent" (consistent s0))
  -- M16 (3): a note opens read-only; double-click → edit; Enter saves → read-only.
  let s1 := s0.acts [.openIt 1]
  f := f + (← check "opens read-only" (s1.mode == .view 1 && !s1.win.editable &&
    s1.win.text == "hello"))
  let s2 := s1.acts [.dbl]
  f := f + (← check "double-click edits" (s2.mode == .edit 1 && s2.win.editable))
  let s3 := s2.acts [.type "hello", .newline]
  f := f + (← check "Ctrl+Enter inserts a newline, no save" (s3.mode == .edit 1 &&
    s3.win.text == "hello\n" && textOf s3 1 == some "hello"))
  let s4 := s3.acts [.type "hello\nworld", .enter]
  f := f + (← check "Enter saves, back to read-only" (s4.mode == .view 1 &&
    !s4.win.editable && textOf s4 1 == some "hello\nworld"))
  -- A new note opens in edit; Escape keeps a typed text, in view.
  let n1 := s0.acts [.openIt 2]
  f := f + (← check "new note opens in edit" (n1.mode == .edit 2 && n1.win.editable))
  let n2 := n1.acts [.type "typed", .escape]
  f := f + (← check "new note: Escape keeps the typed text" (n2.mode == .view 2 &&
    textOf n2 2 == some "typed"))
  let n3 := n1.acts [.escape]
  f := f + (← check "new empty note: Escape deletes it" (n3.mode == .closed &&
    (n3.store.find? 2).isNone))
  -- An existing note: Escape discards the edits, stays open in view; Escape again closes.
  let e1 := s0.acts [.openIt 1, .dbl, .type "draft", .escape]
  f := f + (← check "Escape discards edits" (e1.mode == .view 1 && e1.win.text == "hello" &&
    textOf e1 1 == some "hello"))
  let e2 := e1.acts [.escape]
  f := f + (← check "Escape in view closes" (e2.mode == .closed && textOf e2 1 == some "hello"))
  -- Click-away saves and closes; the close button discards (9.r12).
  let c1 := s0.acts [.openIt 1, .dbl, .type "draft", .clickAway]
  f := f + (← check "click-away saves" (c1.mode == .closed && textOf c1 1 == some "draft"))
  let c2 := s0.acts [.openIt 1, .dbl, .type "draft", .closeBtn]
  f := f + (← check "close button discards" (c2.mode == .closed && textOf c2 1 == some "hello"))
  -- Switching notes in edit: a click-away for the open one.
  let w1 := s0.acts [.openIt 1, .dbl, .type "draft", .openIt 4]
  f := f + (← check "switching saves the open note" (w1.mode == .view 4 &&
    textOf w1 1 == some "draft" && w1.win.text == "comment"))
  let w2 := s0.acts [.openIt 1, .dbl, .type "draft", .openIt 1]
  f := f + (← check "reopening keeps the edits" (w2.mode == .edit 1 && w2.win.text == "draft"))
  -- Delete of a comment: the highlight stays.
  let d1 := s0.acts [.openIt 4, .delete]
  f := f + (← check "Delete a comment, its highlight stays" (d1.mode == .closed &&
    (d1.store.find? 4).isNone && (d1.store.find? 3).isSome))
  -- A delete elsewhere closes the window.
  let g1 := s0.acts [.openIt 1, .dbl, .deleteElsewhere 1]
  f := f + (← check "deleted elsewhere closes" (g1.mode == .closed && g1.win.shows.isNone))
  -- Every sequence of up to four actions.
  let (n, bad) := explore 4 s0 []
  f := f + (← check s!"exploration: {repr (bad.map List.reverse)}" bad.isNone)
  f := f + (← check s!"exploration size {n}" (n > 100000))
  return f

end SafePdf.Tests.NoteModes
