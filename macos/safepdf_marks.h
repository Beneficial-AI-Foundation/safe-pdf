/*
 * safepdf_marks.h — C API v2: user marks, Save and XFDF (task 11.3a3).
 *
 * Plain C: no Lean types leak through. Implemented in safepdf_marks.c over the Lean exports
 * of SafePdf/Shell/FfiMarks.lean, which call the Tk viewer's own marks model
 * (SafePdf/Shell/App/Marks.lean), save flow (Save.lean, C7) and XFDF reader/writer (Xfdf.lean):
 * nothing is reimplemented here (docs/macos-design.md §3, decisions 1 and 2). Link with
 * libsafepdfffi.a (`lake build macosFfi`) and Lean's runtime (see macos/build.sh).
 *
 * The store
 *   A safepdf_marks is the marks store of one open document (safepdf_marks_create_doc; task
 *   13.15): made from the worker's open-time facts — nothing is parsed in this process — it
 *   lists the marks already saved in the file as saved, and keeps a reference to the document,
 *   whose worker builds its saves and previews. Edits are recorded for undo/redo. It is
 *   reference counted (create = 1 reference; safepdf_marks_retain / safepdf_marks_release),
 *   and every call locks it, so it may be used from several threads (each registered with
 *   safepdf_thread_enter, see safepdf_core.h). Save and preview work on a snapshot taken under
 *   the lock and run without it, so they may run on a background thread while the GUI edits.
 *
 * Save goes through the worker (task 13.15; docs/safety.md §2.4)
 *   safepdf_marks_save_build asks the document's worker for the incremental update (Save.build's
 *   plan, protection policy, writer with the caller's IV seed, C7 check, strict reopen and
 *   read-back), appends it to the bytes the document was opened from (the original bytes are a
 *   prefix by construction, C7), and has a FRESH worker run the strict check on the result
 *   (strict reopen, read-back of every mark). It BLOCKS the calling thread for both, each at
 *   most the document's deadline (a stalled worker: SAFEPDF_SAVE_ERR_BUILD "the document took
 *   too long (…)"). The GUI writes the bytes (atomically), then reopens the written file and
 *   creates a new store from it (the Tk viewer reopens the written file the same way; undo
 *   history starts afresh). The GUI owns the output budget: pass a ceiling (`max_output`),
 *   compare with safepdf_marks_output_estimate first.
 *
 * Ownership
 *   - Every struct a call fills is owned by the caller and released with its safepdf_free_*
 *     function (one per struct type); returned `char *` strings and `*error` strings are
 *     malloc'd, release them with free(). `*error` is set only when the call fails and only
 *     when `error` is not NULL.
 *   - Input strings (UTF-8; invalid sequences become U+FFFD) and buffers are borrowed for the
 *     duration of the call.
 *
 * Coordinates are page space (points, origin bottom left, as the PDF). They must be finite
 * with magnitude at most 2^32 (else the call fails); they are taken exactly.
 * Mark ids are > 0; 0 means "none".
 */
#ifndef SAFEPDF_MARKS_H
#define SAFEPDF_MARKS_H

#include <stddef.h>
#include <stdint.h>
#include "safepdf_core.h"

#ifdef __cplusplus
extern "C" {
#endif

/** The marks store of one document (opaque, reference counted). */
typedef struct safepdf_marks safepdf_marks;

/** Highlight palette (PDF.js's five colours, Marks.Color.all order). */
enum {
    SAFEPDF_COLOR_YELLOW = 0, /* #FFFF98 */
    SAFEPDF_COLOR_GREEN = 1,  /* #53FFBC */
    SAFEPDF_COLOR_BLUE = 2,   /* #80EBFF */
    SAFEPDF_COLOR_PINK = 3,   /* #FFCBE6 */
    SAFEPDF_COLOR_RED = 4     /* #FF4F5F */
};

/** Mark kinds. */
enum {
    SAFEPDF_MARK_HIGHLIGHT = 0,
    SAFEPDF_MARK_NOTE = 1,
    SAFEPDF_MARK_FREETEXT = 2,
    SAFEPDF_MARK_INK = 3
};

/** Whether a mark is in the file. */
enum {
    SAFEPDF_MARK_NEW = 0,          /* not saved yet */
    SAFEPDF_MARK_SAVED = 1,        /* in the file, unchanged */
    SAFEPDF_MARK_SAVED_CHANGED = 2 /* in the file, edited since (Save supersedes it) */
};

/* safepdf_box (page-space box, doubles) comes from safepdf_core.h. */

/** A page-space point. */
typedef struct { double x, y; } safepdf_point;

/** One mark, as listed. */
typedef struct {
    uint64_t id;
    int kind;              /* SAFEPDF_MARK_* */
    size_t page;           /* 0-based */
    int color;             /* SAFEPDF_COLOR_* (highlights and notes; free text/ink: unused) */
    uint8_t r, g, b;       /* the colour to draw it in (palette, or free text/ink's own) */
    int state;             /* SAFEPDF_MARK_NEW / _SAVED / _SAVED_CHANGED */
    int is_comment;        /* a note that is a highlight's comment (Save folds it into it) */
    char *text;            /* note / free text (UTF-8, NUL-terminated; "" for none) */
    size_t text_len;       /* bytes, without the terminator (text may contain NUL) */
    uint32_t size;         /* free text font size, ink thickness; else 0 */
    uint32_t opacity;      /* ink opacity percent; else 100 */
    int has_point;         /* note anchored at a point / free text's upper-left corner */
    safepdf_point point;
    int has_rect;          /* the /Rect Save writes: note icon box, quads' union, box */
    safepdf_box rect;
    safepdf_box *quads;    /* highlight quads, or the quads a note is anchored to */
    size_t quad_count;
    size_t *stroke_lengths; /* ink: points per stroke */
    size_t stroke_count;
    safepdf_point *points; /* ink: all strokes' points, in order */
    size_t point_count;
    int icon_moved;        /* a note on quads whose icon the reader moved (Mark.iconMoved):
                              draw its leader line, dashed */
    int has_leader;        /* a note on quads: its leader line, page space, from the first
                              quad to the icon box (the points nearest each other's centre) */
    safepdf_point leader_from, leader_to;
} safepdf_mark;

/** A list of marks, oldest first (later ones are drawn on top). */
typedef struct {
    safepdf_mark *marks;
    size_t count;
} safepdf_mark_list;

/** The store's state (title `*`, Undo/Redo menu enabling, Save enabling). */
typedef struct {
    int can_undo, can_redo;
    int dirty;              /* unsaved changes (new, changed or deleted saved marks) */
    size_t pending;         /* their number (new + changed + deleted) */
    size_t new_count, changed_count, deleted_saved_count;
    size_t undo_depth, redo_depth;
    int encrypted;          /* Save needs a 64-byte IV seed */
    size_t page_count;
    size_t mark_count;
} safepdf_marks_state;

/** A byte buffer. */
typedef struct {
    uint8_t *data;
    size_t size;
} safepdf_marks_bytes;

/** Save note flags (safepdf_save_result.flags). */
enum {
    SAFEPDF_SAVE_NOTE_RC4 = 1,       /* legacy RC4 encryption kept (written with a note) */
    SAFEPDF_SAVE_NOTE_SIGNED = 2,    /* signed input: the signature covers the old revision */
    SAFEPDF_SAVE_NOTE_RETENTION = 4, /* deleted saved marks stay in the earlier revision */
    SAFEPDF_SAVE_NOTE_COPY = 8       /* nothing to write: the bytes are the original's */
};

/** Save results (safepdf_marks_save_build's return value). */
enum {
    SAFEPDF_SAVE_OK = 0,
    SAFEPDF_SAVE_ERR_BUILD = 1,        /* the update failed to build or its check failed */
    SAFEPDF_SAVE_ERR_CERTIFIED = 2,    /* /DocMDP P1/P2: refused, export XFDF instead */
    SAFEPDF_SAVE_ERR_NEED_SEED = 3,    /* encrypted document without 64 random IV bytes */
    SAFEPDF_SAVE_ERR_OUTPUT_LIMIT = 4, /* the estimate exceeds max_output */
    SAFEPDF_SAVE_ERR_NO_MEMORY = 5
};

/** What a save built. */
typedef struct {
    uint8_t *bytes;        /* the file to write (malloc'd) */
    size_t size;
    size_t marks_written;  /* marks added, changed or deleted by this update */
    size_t marks_total;    /* marks in the written file (read back) */
    size_t appended;       /* bytes appended to the original */
    uint32_t flags;        /* SAFEPDF_SAVE_NOTE_* */
    size_t deleted_saved;  /* saved marks deleted (the retention note's count) */
    char **notes;          /* the notes to show, in order (UTF-8) */
    size_t note_count;
} safepdf_save_result;

/** What an XFDF import did. The store is changed (one undo step) only when added > 0. */
typedef struct {
    size_t added, already_present, skipped, ignored;
    char **skip_elements;  /* the first skipped annotations (at most 100): element name */
    char **skip_reasons;   /* ... and why */
    size_t skip_count;
} safepdf_xfdf_import;

/** Disk states (safepdf_marks_disk_state). */
enum { SAFEPDF_DISK_SAME = 0, SAFEPDF_DISK_CHANGED = 1, SAFEPDF_DISK_MISSING = 2 };

/** Save routes (safepdf_marks_save_route). */
enum {
    SAFEPDF_ROUTE_NOTHING = 0,       /* nothing unsaved */
    SAFEPDF_ROUTE_LIBRARY = 1,       /* save to the library */
    SAFEPDF_ROUTE_SAVE_AS = 2,       /* opened from memory: Save As... */
    SAFEPDF_ROUTE_OVERWRITE = 3,     /* write into the opened file */
    SAFEPDF_ROUTE_OVERWRITE_ASK = 4  /* first ask Overwrite / Save As... / Cancel */
};

/** Note anchors (safepdf_marks_note_anchor, safepdf_marks_add_note). */
enum {
    SAFEPDF_ANCHOR_NONE = 0,  /* no selection, no click: the caller picks the window centre */
    SAFEPDF_ANCHOR_QUADS = 1, /* the selection's quads (a comment on that text) */
    SAFEPDF_ANCHOR_POINT = 2  /* the clicked point */
};

/** Closing a note popup without Save (safepdf_marks_note_close). */
enum { SAFEPDF_NOTE_KEEP = 0, SAFEPDF_NOTE_SAVE = 1, SAFEPDF_NOTE_DELETE = 2 };

/** The note editor's modes (Note.Mode, task 16.5): closed, the note shown read-only (buttons
    Edit and Delete), the note being edited (buttons Save and Cancel). */
enum { SAFEPDF_NOTE_MODE_CLOSED = 0, SAFEPDF_NOTE_MODE_VIEW = 1, SAFEPDF_NOTE_MODE_EDIT = 2 };

/** Events of the note editor (Note.Event.ofCode; safepdf_marks_note_event). `text` is the
    editor's text where marked (T); `id` the note to open (OPEN only). */
enum {
    SAFEPDF_NOTE_EV_OPEN = 0,          /* open note `id` (T: the open editor's text) */
    SAFEPDF_NOTE_EV_DOUBLE_CLICK = 1,  /* a double click in the text */
    SAFEPDF_NOTE_EV_EDIT_BUTTON = 2,   /* the Edit button */
    SAFEPDF_NOTE_EV_ENTER = 3,         /* Return (T) */
    SAFEPDF_NOTE_EV_SAVE_BUTTON = 4,   /* the Save button (T) */
    SAFEPDF_NOTE_EV_NEWLINE = 5,       /* Command-Return: the newline request */
    SAFEPDF_NOTE_EV_ESCAPE = 6,        /* Escape (T) */
    SAFEPDF_NOTE_EV_CANCEL_BUTTON = 7, /* the Cancel button (T) */
    SAFEPDF_NOTE_EV_CLICK_AWAY = 8,    /* a press elsewhere, the transient dismissal (T) */
    SAFEPDF_NOTE_EV_CLOSE_BUTTON = 9,  /* the window's close button (T; Store.onUnsavedClose) */
    SAFEPDF_NOTE_EV_DELETE_BUTTON = 10,/* the Delete button */
    SAFEPDF_NOTE_EV_CHANGED = 11       /* the store changed elsewhere (delete, undo, import) */
};

/** Effects of a note-editor step (Note.Effect.code), carried out in order. */
enum {
    SAFEPDF_NOTE_FX_SAVE = 0,    /* store `text` into note `id` (safepdf_marks_set_text) */
    SAFEPDF_NOTE_FX_DELETE = 1,  /* delete note `id` (safepdf_marks_delete) */
    SAFEPDF_NOTE_FX_RELOAD = 2,  /* the editor shows `text` again (edits discarded) */
    SAFEPDF_NOTE_FX_NEWLINE = 3, /* insert a newline at the insertion point */
    SAFEPDF_NOTE_FX_CLOSE = 4,   /* close the editor (idempotent) */
    SAFEPDF_NOTE_FX_OPEN = 5,    /* open the editor of note `id` next to its icon, showing `text` */
    SAFEPDF_NOTE_FX_RAISE = 6,   /* bring the open editor to the front, focus it */
    SAFEPDF_NOTE_FX_VIEW = 7,    /* read-only: text selectable, buttons Edit + Delete */
    SAFEPDF_NOTE_FX_EDIT = 8     /* editable and focused: buttons Save + Cancel */
};

/** One effect of a note-editor step. */
typedef struct {
    int effect;      /* SAFEPDF_NOTE_FX_* */
    uint64_t id;     /* the note (SAVE, DELETE, OPEN), else 0 */
    char *text;      /* SAVE, RELOAD, OPEN: the text (UTF-8, NUL-terminated); else "" */
    size_t text_len; /* bytes, without the terminator */
} safepdf_note_effect;

/** What a note-editor step returned: the new mode and the effects, in order. */
typedef struct {
    int mode;        /* SAFEPDF_NOTE_MODE_* */
    uint64_t id;     /* the note the editor shows (0 when closed) */
    safepdf_note_effect *effects;
    size_t count;
} safepdf_note_step;

/** The note icon's geometry (Core.Write.Annots.noteGlyph, the one geometry of the saved
    appearance and both shells' icons). The paths are in the box [0, side] x [0, side] with y
    UP, as text: segments separated by single spaces, `M x y` (move), `L x y` (line),
    `C x1 y1 x2 y2 x y` (cubic Bezier), `Z` (close); numbers are decimals ("-"? digits
    ("." digits)?). */
typedef struct {
    double side;          /* the icon's side in page units (Marks.noteSize, 14) */
    double outline_width; /* the body's and the fold's outline (page units) */
    double line_width;    /* the text lines' width */
    double ink_r, ink_g, ink_b; /* outline and line colour, 0..1 (#3b3b44) */
    double fold_shade;    /* the fold is filled with the note's colour times this */
    char *body;           /* the rounded body: fill with the note's colour, stroke */
    char *fold;           /* the folded corner: fill with the shaded colour, stroke */
    char *lines;          /* the text lines: stroke (round caps) */
} safepdf_note_glyph;

/* ---- Lifetime ---------------------------------------------------------------------- */

/** Initialise the marks module (calls safepdf_init first, which is idempotent). Once, on the
    main thread. 0 on success. Idempotent. */
int safepdf_marks_init(void);

/** Create the store of the open document `doc` (task 13.15): its saved marks, as the worker
    read them at open, listed as saved; page count and page boxes from the same facts. The
    store keeps a reference to `doc` (its worker builds saves and previews). NULL with `*error`
    set only for a NULL document or when out of memory. */
safepdf_marks *safepdf_marks_create_doc(safepdf_document *doc, char **error);

/** Create the store of the PDF `bytes`: safepdf_doc_open_bytes (default options: the default
    worker path, so a worker must be configured with safepdf_set_worker_path or sit next to the
    executable; blocks for the worker's open) and safepdf_marks_create_doc. NULL on failure with
    `*error` set (the worker's message). Tests and tools; the app creates the store from the
    document it opened (one parse per open). */
safepdf_marks *safepdf_marks_create(const uint8_t *bytes, size_t len, char **error);

/** Add a reference; returns `m`. */
safepdf_marks *safepdf_marks_retain(safepdf_marks *m);

/** Drop a reference (the last one frees the store). NULL is allowed. */
void safepdf_marks_release(safepdf_marks *m);

/* ---- Queries ------------------------------------------------------------------------- */

/** The store's state. */
void safepdf_marks_get_state(safepdf_marks *m, safepdf_marks_state *out);

/** The marks of `page`. 0 on success, -1 on failure (out of memory). */
int safepdf_marks_list(safepdf_marks *m, size_t page, safepdf_mark_list *out, char **error);

/** The marks of every page. */
int safepdf_marks_list_all(safepdf_marks *m, safepdf_mark_list *out, char **error);

/** Release a list's contents and zero it. NULL is allowed. */
void safepdf_free_mark_list(safepdf_mark_list *list);

/** The topmost mark of `page` under page point (x, y) (note icons first); 0 when none. */
uint64_t safepdf_marks_hit_at(safepdf_marks *m, size_t page, double x, double y);

/** Where a new note anchors (Marks.noteAnchor): `sel` the boxes of the current selection on
    the page in question (may be empty), `click` the clicked page point or NULL (menu / bubble).
    SAFEPDF_ANCHOR_*; -1 on bad numbers. Needs no store. */
int safepdf_marks_note_anchor(const safepdf_box *sel, size_t sel_count, const safepdf_point *click);

/** What closing note `id`'s popup without Save does when it shows `shown`: SAFEPDF_NOTE_KEEP,
    _SAVE (call safepdf_marks_set_text with `shown`) or _DELETE (safepdf_marks_delete). */
int safepdf_marks_note_close(safepdf_marks *m, uint64_t id, const char *shown);

/** One step of the note editor (Note.step, task 16.5): event SAFEPDF_NOTE_EV_* with the note
    `id` (OPEN only) and the editor's `text` (NULL: ""). The store keeps the editor's mode;
    the store's marks are NOT changed: carry out `*out`'s effects in order (SAVE through
    safepdf_marks_set_text, DELETE through safepdf_marks_delete, the others in the window).
    0 with `*out` filled (release with safepdf_free_note_step), -1 with *error for an unknown
    event (nothing changes) or out of memory (the mode has stepped; the effects are lost). */
int safepdf_marks_note_event(safepdf_marks *m, int event, uint64_t id, const char *text,
                             safepdf_note_step *out, char **error);

/** Release a note step's contents and zero it. NULL is allowed. */
void safepdf_free_note_step(safepdf_note_step *s);

/** The note editor's mode (SAFEPDF_NOTE_MODE_*); `*id` (may be NULL) the note it shows. */
int safepdf_marks_note_mode(safepdf_marks *m, uint64_t *id);

/** The note icon's geometry. 0 with `*out` filled (release with safepdf_free_note_glyph), -1
    on failure. Needs no store. */
int safepdf_marks_note_glyph(safepdf_note_glyph *out);

/** Release a note glyph's strings and zero it. NULL is allowed. */
void safepdf_free_note_glyph(safepdf_note_glyph *g);

/* ---- Edits (each one undo step; 0 on success, -1 with *error) ------------------------ */

/** Highlight over `quads` in palette colour `color`; `*id` the new mark (may be NULL). */
int safepdf_marks_add_highlight(safepdf_marks *m, size_t page, int color, const safepdf_box *quads,
                                size_t quad_count, uint64_t *id, char **error);

/** Note with `text`: `anchor` SAFEPDF_ANCHOR_POINT at `*point`, or SAFEPDF_ANCHOR_QUADS on
    `quads` (from safepdf_marks_note_anchor). */
int safepdf_marks_add_note(safepdf_marks *m, size_t page, int color, const char *text, int anchor,
                           const safepdf_point *point, const safepdf_box *quads, size_t quad_count,
                           uint64_t *id, char **error);

/** The comment of highlight `highlight`: its existing comment note (`*id`, nothing changes),
    else a new note with `text` on exactly its quads, in its colour. */
int safepdf_marks_add_comment(safepdf_marks *m, uint64_t highlight, const char *text, uint64_t *id,
                              char **error);

/** Free text with its box's upper-left corner at (x, y), font size 5..100, colour 0xRRGGBB. */
int safepdf_marks_add_free_text(safepdf_marks *m, size_t page, const char *text, double x, double y,
                                uint32_t size, uint32_t rgb, uint64_t *id, char **error);

/** Ink with one stroke (at least one point), thickness 1..20, opacity 0..100 %, 0xRRGGBB. */
int safepdf_marks_add_ink(safepdf_marks *m, size_t page, const safepdf_point *points, size_t count,
                          uint32_t width, uint32_t opacity, uint32_t rgb, uint64_t *id, char **error);

/** Append a stroke to ink `id` (one drawing session = one mark). */
int safepdf_marks_add_stroke(safepdf_marks *m, uint64_t id, const safepdf_point *points,
                             size_t count, char **error);

/** Replace the text of note or free text `id` (unchanged text: no undo step). */
int safepdf_marks_set_text(safepdf_marks *m, uint64_t id, const char *text, char **error);

/** Recolour highlight or note `id` (palette colour). */
int safepdf_marks_recolor(safepdf_marks *m, uint64_t id, int color, char **error);

/** Free text / ink: colour, size (font size or thickness), opacity (ink), move by (dx, dy).
    `merge` != 0 joins the current slider drag's undo step; safepdf_marks_seal ends it. */
int safepdf_marks_set_rgb(safepdf_marks *m, uint64_t id, uint32_t rgb, int merge, char **error);
int safepdf_marks_set_size(safepdf_marks *m, uint64_t id, uint32_t size, int merge, char **error);
int safepdf_marks_set_opacity(safepdf_marks *m, uint64_t id, uint32_t opacity, int merge,
                              char **error);
int safepdf_marks_translate(safepdf_marks *m, uint64_t id, double dx, double dy, int merge,
                            char **error);

/** Move note `id` by (dx, dy) (task 16.5, dragging its icon; Store.moveNote): a note at a
    point moves its point, a note on quads only its icon (its quads and its highlight stay;
    dropped back on its default place it is unmoved again). Call safepdf_marks_seal on the
    press and pass `merge` != 0 for every step of the drag: the drag is one undo step. */
int safepdf_marks_move_note(safepdf_marks *m, uint64_t id, double dx, double dy, int merge,
                            char **error);

/** Close the open merge step (slider released; a note icon pressed). */
void safepdf_marks_seal(safepdf_marks *m);

/** A group of edits that Undo takes back as ONE step (task 11.6a: Paste re-creates a cut mark
    through the add calls above — a highlight and its comment, a drawing's strokes). The edits
    between begin and end are made with the usual calls; end records their result as one step
    on the history as it was at begin (no step when the marks are as before). A begin while a
    group is open is ignored; an end without a group does nothing; undo / redo closes an open
    group. */
void safepdf_marks_begin_group(safepdf_marks *m);
void safepdf_marks_end_group(safepdf_marks *m);

/** Delete mark `id` (a highlight's comment goes with it). */
int safepdf_marks_delete(safepdf_marks *m, uint64_t id, char **error);

/** Undo / redo one step; -1 with *error "nothing to undo" / "nothing to redo". */
int safepdf_marks_undo(safepdf_marks *m, char **error);
int safepdf_marks_redo(safepdf_marks *m, char **error);

/* ---- Save -------------------------------------------------------------------------- */

/** Upper bound of the saved file's size (the GUI's budget reservation). */
size_t safepdf_marks_output_estimate(safepdf_marks *m);

/** Build the file Save writes for the store's changes, through the workers (see "Save goes
    through the worker" above; blocks the calling thread). `iv_seed`: fresh random bytes for the
    AES IVs, at least 64 for an encrypted document (else SAFEPDF_SAVE_ERR_NEED_SEED), ignored
    otherwise. `date`: a PDF date "D:YYYYMMDDHHmmSSZ", or NULL / "" for now. `max_output`: 0
    for no ceiling. Returns SAFEPDF_SAVE_OK with `*out` filled, else a SAFEPDF_SAVE_ERR_*
    code with `*error` set and `*out` zeroed. */
int safepdf_marks_save_build(safepdf_marks *m, const uint8_t *iv_seed, size_t seed_len,
                             const char *date, size_t max_output, safepdf_save_result *out,
                             char **error);

/** Release a save result's contents and zero it. NULL is allowed. */
void safepdf_free_save_result(safepdf_save_result *r);

/** Does the file on disk still hold the bytes the store was created from? `disk` the bytes
    the GUI read back (read at most the original size + 1), or NULL when it could not be read.
    SAFEPDF_DISK_*. */
int safepdf_marks_disk_state(safepdf_marks *m, const uint8_t *disk, size_t len);

/** Save's route (Save.route): SAFEPDF_ROUTE_*. `confirmed`: this session already wrote the
    file, or the user agreed in the unsaved-changes prompt. Needs no store. */
int safepdf_marks_save_route(int dirty, int library, int in_memory, int confirmed);

/** Dialog texts and checks (malloc'd; free()). */
char *safepdf_marks_overwrite_question(safepdf_marks *m, const char *name);
char *safepdf_marks_changed_question(const char *name, int disk_state);
char *safepdf_marks_unsaved_question(safepdf_marks *m, const char *name, const char *what,
                                     int library, int in_memory, int into);
/** NULL when the opened file can be overwritten. */
char *safepdf_marks_write_problem(const char *name, int file_writable, int dir_writable);
/** NULL when a Save As... / Export target can be written. */
char *safepdf_marks_target_problem(const char *name, int is_dir, int exists, int file_writable,
                                   int dir_writable, int is_opened_document);
/** STEM-annotated.pdf next to `path`. */
char *safepdf_marks_default_target(const char *path);
/** `name` with ".ext" unless it already ends so (any case). */
char *safepdf_marks_with_ext(const char *name, const char *ext);

/* ---- XFDF -------------------------------------------------------------------------- */

/** Upper bound of the export's size. */
size_t safepdf_marks_xfdf_estimate(safepdf_marks *m);

/** Every mark as XFDF (UTF-8). `href`: the PDF's file name for <f href> (NULL: none); `date`
    as for save (NULL: now); `max_output` 0: no ceiling. 0 on success, -1 with *error. */
int safepdf_marks_xfdf_export(safepdf_marks *m, const char *href, const char *date,
                              size_t max_output, safepdf_marks_bytes *out, char **error);

/** Release a byte buffer and zero it. NULL is allowed. */
void safepdf_free_marks_bytes(safepdf_marks_bytes *b);

/** Import XFDF `bytes` (bounded reader: no DTDs or entities, limits on size, depth, nodes,
    marks; pages checked against the document). Marks already present are not added again.
    0 on success, -1 with *error when the file is refused (the store is unchanged). */
int safepdf_marks_xfdf_import(safepdf_marks *m, const uint8_t *bytes, size_t len,
                              safepdf_xfdf_import *out, char **error);

/** Release an import report's contents and zero it. NULL is allowed. */
void safepdf_free_xfdf_import(safepdf_xfdf_import *r);

/* ---- Tools, bubble and pop-over parameters (task 11.3e1) ------------------------------- */

/** The tools' parameters (Marks.Color.all, Bubble.EdPop, Bubble.Ui's defaults,
    Core.Write.Annots.ftPad / lineFactor, Marks.noteSize). */
typedef struct {
    uint8_t highlight_rgb[5][3];    /* SAFEPDF_COLOR_* order */
    uint8_t editor_rgb[8][3];       /* the Add text / Draw palette (black first) */
    size_t editor_count;
    uint32_t font_min, font_max, font_step, font_default;          /* free text font size */
    uint32_t width_min, width_max, width_step, width_default;      /* ink thickness */
    uint32_t opacity_min, opacity_max, opacity_step, opacity_default; /* ink opacity % */
    uint32_t text_rgb_default, ink_rgb_default;                    /* 0xRRGGBB */
    double ft_pad;       /* free text: padding around the lines (page units) */
    double line_factor;  /* free text: line height / font size */
    double note_size;    /* a note icon's side (page units) */
} safepdf_tool_params;

/** Fill `out`. 0 on success, -1 on failure. Needs no store. */
int safepdf_marks_tool_params(safepdf_tool_params *out);

/** Add text / Draw modes (Bubble.Editor). */
enum { SAFEPDF_EDITOR_NONE = 0, SAFEPDF_EDITOR_TEXT = 1, SAFEPDF_EDITOR_DRAW = 2 };

/** The tool state of a window (Bubble.Ui). */
typedef struct {
    int tool;          /* the Highlight tool is on */
    int popover;       /* its pop-over is open */
    int show_all;      /* highlights are shown */
    int picker;        /* the edit bubble's colour picker is open */
    int editor;        /* SAFEPDF_EDITOR_* */
    int ed_pop;        /* the Add text / Draw pop-over is open */
    uint32_t thickness;              /* free-highlight thickness (kept, unused) */
    uint32_t ft_size, ft_rgb;        /* new free text: font size, 0xRRGGBB */
    uint32_t ink_rgb, ink_thick, ink_opacity; /* new drawings */
} safepdf_tool_ui;

/** Tool state steps (safepdf_marks_ui_step). */
enum {
    SAFEPDF_UI_INIT = 0,          /* the initial state (`in` ignored) */
    SAFEPDF_UI_TOOL_CLICK = 1,    /* the toolbar's Highlight button; arg: there is a selection */
    SAFEPDF_UI_TOGGLE_TOOL = 2,   /* Edit -> Highlight tool */
    SAFEPDF_UI_SELECT_EDITOR = 3, /* the Add text / Draw button; arg: SAFEPDF_EDITOR_* */
    SAFEPDF_UI_SELECT_TOOL = 4,   /* the Select text button */
    SAFEPDF_UI_ESCAPE = 5         /* Escape: pop-overs and picker close, the tool stays */
};

/** One step of the tool state (Bubble.Ui.toolClick / toggleTool / selectEditor,
    Toolbar.selectTool, Ui.escape): `*out` the new state (may alias `in`), `*highlight` (may be
    NULL) whether the Highlight button highlights the selection instead. Returns the new state's
    mode (SAFEPDF_MODE_* of safepdf_view.h, Toolbar.Mode.of), -1 for an unknown op. */
int safepdf_marks_ui_step(const safepdf_tool_ui *in, int op, int arg, safepdf_tool_ui *out,
                          int *highlight);

/** Bubbles (Bubble.Kind) and their buttons (Bubble.Btn). */
enum { SAFEPDF_BUBBLE_FLOAT = 0, SAFEPDF_BUBBLE_EDIT = 1, SAFEPDF_BUBBLE_EDITOR = 2 };
enum {
    SAFEPDF_BTN_HIGHLIGHT = 0, SAFEPDF_BTN_COLOR = 1, SAFEPDF_BTN_COMMENT = 2,
    SAFEPDF_BTN_DELETE = 3
};

/** The bubble after a selection (`sel_here`) or on a selected highlight (`mark_here`)
    (Bubble.kindFor): SAFEPDF_BUBBLE_FLOAT / _EDIT, or -1 for none. */
int safepdf_marks_bubble_kind(int sel_here, int mark_here, int show_all);

/** A bubble's button (Bubble.Kind.layout, Btn.cmd?, Btn.tip). */
typedef struct {
    int button;        /* SAFEPDF_BTN_* */
    int cmd;           /* the safepdf_cmd it runs, -1 for none (the colour button) */
    double x0, x1;     /* range from the bubble's left edge (canvas pixels) */
    char tip[48];      /* tooltip */
} safepdf_bubble_button;

/** A bubble's size and buttons, left to right. */
typedef struct {
    double width, height;
    safepdf_bubble_button buttons[4];
    size_t count;
} safepdf_bubble_layout;

/** The layout of bubble `kind`. 0 on success, -1 for an unknown kind. */
int safepdf_marks_bubble_layout(int kind, safepdf_bubble_layout *out);

/** Where a `w` x `h` bubble goes for the selection rectangles `sel` inside `area`
    (Bubble.place: right edge at the selection's last point, `gap` below, above the selection
    when it does not fit, clamped; theorem place_inside). Rectangles are canvas coordinates
    with y DOWN: llx/lly = left/top, urx/ury = right/bottom. 1 with `*out` set, 0 when there is
    no place (no rectangles), -1 on bad numbers. */
int safepdf_marks_bubble_place(const safepdf_box *sel, size_t n, double w, double h,
                               const safepdf_box *area, safepdf_box *out);

/** Transients (Toolbar.Transient.order), as mask bits. */
enum {
    SAFEPDF_TRANSIENT_NOTE = 1, SAFEPDF_TRANSIENT_PICKER = 2, SAFEPDF_TRANSIENT_HL_POP = 4,
    SAFEPDF_TRANSIENT_ED_POP = 8, SAFEPDF_TRANSIENT_GOTO = 16, SAFEPDF_TRANSIENT_FIND = 32
};

/** What Escape closes when the transients in `opened` are open (Toolbar.onEscape: the topmost
    one), as a mask; 0 when none is open. */
uint32_t safepdf_marks_escape_closes(uint32_t opened);

/* ---- Preview, save texts and dialogs (task 11.3e2) ------------------------------------- */

/** The preview (Save.preview, task 9.5g): while saved marks are changed or deleted, the bytes of
    the document with only those changes applied (task 13.15: the document's worker builds the
    update and reopens it strictly; the result is the opened bytes followed by it; never
    written), which the GUI opens in a second session (safepdf_doc_open_bytes: another worker)
    and renders its pages from, as the Tk viewer does. Blocks the calling thread for the worker
    (at most the deadline). `date` as for save (NULL: now). 0 with `*out` filled — empty
    (`size` 0) when no saved mark is changed or deleted (render the document itself); -1 with
    `*error` (the pages stay as they are; Save would report the same error). Works on a
    snapshot of the store taken under its lock (its objects are marked thread-shared first), so
    it may run on a background thread while the GUI edits. Release `*out` with safepdf_free_marks_bytes. */
int safepdf_marks_preview(safepdf_marks *m, const char *date, safepdf_marks_bytes *out,
                          char **error);

/** The output ceiling for safepdf_marks_save_build and safepdf_marks_xfdf_export: the Tk
    viewer's work pool (Budget.ceilings.poolBytes, 192 MiB), in which it reserves a Save's or an
    export's output first (Viewer.withOutput, task 12.3b). */
size_t safepdf_marks_output_ceiling(void);

/** The status after a save wrote `path` (Save.savedStatus, as the Tk viewer's status line):
    from `r`'s counts, its protection notes and the revision-retention note when saved marks
    were deleted. malloc'd; free(). */
char *safepdf_marks_saved_status(const char *path, const safepdf_save_result *r);

/** The status after an import of `name` (Xfdf.importStatus). malloc'd; free(). */
char *safepdf_marks_import_status(const char *name, const safepdf_xfdf_import *r);

/** STEM.xfdf next to the PDF `path` (Xfdf.exportTarget). malloc'd; free(). */
char *safepdf_marks_xfdf_target(const char *path);

/** "NAME already exists. Replace it?" (Save.replaceQuestion). malloc'd; free(). */
char *safepdf_marks_replace_question(const char *name);

/** Save As… naming the opened file (Save.openedOverwriteQuestion). malloc'd; free(). */
char *safepdf_marks_opened_overwrite_question(const char *name);

/** Dialogs (safepdf_marks_dialog_buttons). */
enum {
    SAFEPDF_DIALOG_UNSAVED = 0,   /* Save / Don't Save / Cancel */
    SAFEPDF_DIALOG_OVERWRITE = 1, /* Overwrite / Save As… / Cancel */
    SAFEPDF_DIALOG_CHANGED = 2    /* Save As… / Cancel */
};

/** A dialog's buttons in display order, left to right (keys "save", "dontsave", "overwrite",
    "saveas", "cancel"). */
typedef struct {
    size_t count;
    char key[3][16];
    char label[3][32];
} safepdf_dialog_buttons;

/** The buttons of dialog `dialog` (Save.unsavedButtons / overwriteButtons / changedButtons;
    `aqua` nonzero: the macOS order). 0 on success, -1 for an unknown dialog. */
int safepdf_marks_dialog_buttons(int dialog, int aqua, safepdf_dialog_buttons *out);

/** Unsaved-changes answers (safepdf_marks_unsaved_answer). */
enum { SAFEPDF_ANSWER_CANCEL = 0, SAFEPDF_ANSWER_SAVE = 1, SAFEPDF_ANSWER_DONT_SAVE = 2 };

/** The answer of the unsaved-changes question given the button `key` (Save.onUnsavedAnswer;
    NULL or anything else: Cancel). */
int safepdf_marks_unsaved_answer(const char *key);

/** Whether a close / quit / open goes on (Save.closeGoesOn): `dirty` unsaved marks, `answer`
    SAFEPDF_ANSWER_*, `saved` the Save it asked for succeeded. 1 or 0. */
int safepdf_marks_close_goes_on(int dirty, int answer, int saved);

/** The folder a file dialog starts in (Save.dialogDir): `dir` when `usable`, else `home`
    (NULL / "": none), else ".". malloc'd; free(). */
char *safepdf_marks_dialog_dir(const char *dir, int usable, const char *home);

/** A message on one line (Save.oneLine). malloc'd; free(). */
char *safepdf_marks_one_line(const char *s);

/** The temporary file name of a save of the file named `base` (Save.tmpName:
    ".BASE.safepdf-STAMP.tmp", BASE cut to 100 UTF-8 bytes). The GUI writes it in the target's
    folder, reads it back, copies the replaced file's permissions and renames it over the
    target, as Save.writeAtomic. malloc'd; free(). */
char *safepdf_marks_tmp_name(const char *base, uint64_t stamp);

#ifdef __cplusplus
}
#endif

#endif /* SAFEPDF_MARKS_H */
