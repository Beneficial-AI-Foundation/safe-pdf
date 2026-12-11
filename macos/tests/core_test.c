/*
 * core_test.c — end-to-end test of the C API v2 (task 11.3a1) on the goldens under
 * Tests/golden/, through the real confined worker.
 *
 *   core_test WORKER GOLDEN_DIR      (macos/tests/run.sh passes .lake/build/bin/worker and
 *                                     Tests/golden)
 *
 * Headless: no window, no AppKit. Every callback runs on a private serial dispatch queue and
 * signals a semaphore the main thread waits on (with a timeout, so a lost callback fails the
 * test instead of hanging it). Exit status 0 iff every check passed.
 *
 * Task 13.15: an open parses only in the worker; test_stalled_open checks that a worker
 * stalled in its open or its facts fails the open at the deadline (synchronously and through
 * safepdf_doc_open_file_async, which returns at once). The stalls use the worker hook's request
 * names (`--test-stall-ms` with the request kinds of task 13.14a: openDoc, docFacts). Task
 * 13.32: test_partial renders with a zero render work allowance (safepdf_image.partial).
 * Task 14.10b: test_sigs verifies the signature fixtures (Tests/golden/sig,
 * Tests/fixtures-sig-verify, Tests/adversarial/sig-*, found next to GOLDEN_DIR) through
 * safepdf_doc_verify_sigs: the badge, its text and the details for valid, changed, untrusted,
 * invalid and unverifiable files, anchors as DER and as PEM, none, too many, and a release
 * with the verification still queued; task 14.21 adds an unsupported signature (its own class).
 */
#include "../safepdf_core.h"

#include <dispatch/dispatch.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static int checks = 0, failures = 0;

#define CHECK(cond, ...) do { \
    checks++; \
    if (!(cond)) { failures++; printf("FAIL %s:%d: ", __FILE__, __LINE__); printf(__VA_ARGS__); printf("\n"); } \
} while (0)

static const char *worker;
static const char *golden;
static dispatch_queue_t q;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec / 1e6;
}

static char *path_of(const char *rel) {
    size_t n = strlen(golden) + strlen(rel) + 2;
    char *p = malloc(n);
    snprintf(p, n, "%s/%s", golden, rel);
    return p;
}

static uint8_t *read_all(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *b = malloc(n > 0 ? (size_t)n : 1);
    *len = fread(b, 1, (size_t)n, f);
    fclose(f);
    return b;
}

/* What a callback reports back to the waiting test. */
typedef struct {
    dispatch_semaphore_t done;
    safepdf_request_id id;
    safepdf_status status;
    char error[512];
    void *result;
    int calls;
} reply;

static void reply_init(reply *r) {
    memset(r, 0, sizeof *r);
    r->done = dispatch_semaphore_create(0);
}

static void got(void *ctx, safepdf_request_id id, safepdf_status st, const char *err, void *res) {
    reply *r = ctx;
    r->id = id;
    r->status = st;
    r->result = res;
    r->calls++;
    if (err) snprintf(r->error, sizeof r->error, "%s", err);
    dispatch_semaphore_signal(r->done);
}

static void on_image(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_image *x) { got(c, i, s, e, x); }
static void on_index(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_page_index *x) { got(c, i, s, e, x); }
static void on_links(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_link_list *x) { got(c, i, s, e, x); }
static void on_outline(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_outline *x) { got(c, i, s, e, x); }
static void on_labels(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_label_list *x) { got(c, i, s, e, x); }
static void on_atts(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_attachment_list *x) { got(c, i, s, e, x); }
static void on_bytes(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_bytes *x) { got(c, i, s, e, x); }
static void on_layers(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_layers *x) { got(c, i, s, e, x); }
static void on_sigs(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_sig_list *x) { got(c, i, s, e, x); }

/* Waits for the callback (at most `ms`); 0 when it came. */
static int wait_for(reply *r, long ms) {
    return dispatch_semaphore_wait(r->done, dispatch_time(DISPATCH_TIME_NOW, ms * 1000000L)) == 0 ? 0 : -1;
}

static safepdf_document *open_golden(const char *rel, const safepdf_open_options *o) {
    char *p = path_of(rel);
    size_t len = 0;
    uint8_t *b = read_all(p, &len);
    char *err = NULL;
    safepdf_document *d = b ? safepdf_doc_open_bytes(b, len, o, &err) : NULL;
    if (!d) printf("open %s failed: %s\n", p, err ? err : "(cannot read)");
    free(err);
    free(b);
    free(p);
    return d;
}

/* Renders `page` of `d` through the worker and in process (safepdf_test_render_sync, the same
   renderer call) and checks the two images are equal byte for byte. */
static void check_render_equal(safepdf_document *d, const char *name, size_t page, uint32_t num,
                               uint32_t den, unsigned rot) {
    reply r;
    reply_init(&r);
    safepdf_request_id id = safepdf_doc_render(d, page, num, den, rot, NULL, SAFEPDF_PRIO_CURRENT,
                                               q, on_image, &r);
    CHECK(id > 0, "render id");
    CHECK(wait_for(&r, 30000) == 0, "render callback");
    CHECK(r.status == SAFEPDF_STATUS_OK && r.id == id, "%s p%zu render status %d (%s)", name, page,
          r.status, r.error);
    char *err = NULL;
    safepdf_image *b = safepdf_test_render_sync(d, page, num, den, rot, &err);
    CHECK(b != NULL, "%s p%zu in-process render: %s", name, page, err ? err : "");
    safepdf_image *a = r.result;
    if (a && b) {
        CHECK(a->width == b->width && a->height == b->height && a->stride == b->stride,
              "%s p%zu sizes %zux%zu vs %zux%zu", name, page, a->width, a->height, b->width, b->height);
        CHECK(a->width == b->width && a->height == b->height &&
                  memcmp(a->rgba, b->rgba, 4 * a->width * a->height) == 0,
              "%s p%zu rot %u: worker render equals the in-process render byte for byte", name, page, rot);
        printf("render %s p%zu at %u/%u rot %u: %zux%zu, worker == in-process\n", name, page, num, den,
               rot, a->width, a->height);
    }
    safepdf_free_image(a);
    safepdf_free_image(b);
    free(err);
}

/* ---- open from bytes, page count and size; the worker's render equals the in-process one
   (task 11.3c1: replaces the comparison with the retired v1 synchronous render) ---- */
static void test_render_equal(void) {
    safepdf_document *d = open_golden("text/latin.pdf", NULL);
    CHECK(d != NULL, "open latin.pdf from bytes");
    if (!d) return;
    CHECK(safepdf_doc_page_count(d) >= 1, "page count %zu", safepdf_doc_page_count(d));
    double w = 0, h = 0;
    CHECK(safepdf_doc_page_size(d, 0, &w, &h) == 0 && w > 0 && h > 0, "page size %gx%g", w, h);
    CHECK(safepdf_doc_page_size(d, 100000, &w, &h) == -1, "page size out of range");

    check_render_equal(d, "latin.pdf", 0, 3, 2, 0);
    check_render_equal(d, "latin.pdf", 0, 1, 1, 1);

    /* The test render's own error path. */
    char *err = NULL;
    CHECK(safepdf_test_render_sync(d, 9999, 1, 1, 0, &err) == NULL && err != NULL,
          "in-process render of a bad page -> error");
    free(err);

    /* Bad arguments are delivered as errors, not crashes. */
    reply r;
    reply_init(&r);
    safepdf_doc_render(d, 0, 0, 1, 0, NULL, 0, q, on_image, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_ERROR, "zero zoom -> error (%s)", r.error);
    reply_init(&r);
    safepdf_doc_render(d, 9999, 1, 1, 0, NULL, 0, q, on_image, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_ERROR, "bad page -> error (%s)", r.error);
    CHECK(safepdf_doc_render(NULL, 0, 1, 1, 0, NULL, 0, q, on_image, &r) == 0, "NULL doc -> 0");
    safepdf_doc_release(d);
}

/* ---- page geometry (task 11.3c1): exact CropBox and /Rotate, as Tests/golden/pages/tree.pdf's
   expected inspector output lists them ---- */
static int rat_is(safepdf_rat q, int64_t num, int64_t den) { return q.num == num && q.den == den; }

static double rat_d(safepdf_rat q) { return (double)q.num / (double)q.den; }

static void test_geom(void) {
    safepdf_document *d = open_golden("pages/tree.pdf", NULL);
    CHECK(d != NULL, "open tree.pdf");
    if (!d) return;
    CHECK(safepdf_doc_page_count(d) == 4, "tree.pdf has 4 pages (%zu)", safepdf_doc_page_count(d));
    /* crop [0 0 595.276 841.89] rotate 270; [0 0 300.5 400] 180; [0 0 595.276 841.89] 0;
       [0 0 612 792] 90 (tree.pdf.expected). */
    static const int64_t want[4][9] = {
        { 0, 1, 0, 1, 148819, 250, 84189, 100, 270 },
        { 0, 1, 0, 1, 601, 2, 400, 1, 180 },
        { 0, 1, 0, 1, 148819, 250, 84189, 100, 0 },
        { 0, 1, 0, 1, 612, 1, 792, 1, 90 },
    };
    for (size_t p = 0; p < 4 && p < safepdf_doc_page_count(d); p++) {
        safepdf_page_geom g;
        int rc = safepdf_doc_page_geom(d, p, &g);
        CHECK(rc == 0, "page_geom %zu", p);
        const int64_t *e = want[p];
        CHECK(rat_is(g.box.llx, e[0], e[1]) && rat_is(g.box.lly, e[2], e[3]) &&
                  rat_is(g.box.urx, e[4], e[5]) && rat_is(g.box.ury, e[6], e[7]) && g.rotate == e[8],
              "page %zu geom [%lld/%lld %lld/%lld %lld/%lld %lld/%lld] rot %u", p,
              (long long)g.box.llx.num, (long long)g.box.llx.den, (long long)g.box.lly.num,
              (long long)g.box.lly.den, (long long)g.box.urx.num, (long long)g.box.urx.den,
              (long long)g.box.ury.num, (long long)g.box.ury.den, g.rotate);
        /* Consistent with the displayed size (/Rotate swaps the sides). */
        double w = 0, h = 0;
        double bw = rat_d(g.box.urx) - rat_d(g.box.llx), bh = rat_d(g.box.ury) - rat_d(g.box.lly);
        safepdf_doc_page_size(d, p, &w, &h);
        int swap = g.rotate == 90 || g.rotate == 270;
        CHECK(fabs((swap ? bh : bw) - w) < 1e-6 && fabs((swap ? bw : bh) - h) < 1e-6,
              "page %zu size %gx%g vs geom %gx%g rot %u", p, w, h, bw, bh, g.rotate);
    }
    printf("geom: tree.pdf pages 0-3 match tree.pdf.expected (crop boxes exact, /Rotate 270 180 0 90)\n");
    safepdf_page_geom g;
    CHECK(safepdf_doc_page_geom(d, 4, &g) == -1 && g.box.llx.den == 0, "page_geom out of range -> -1, zeroed");
    CHECK(safepdf_doc_page_geom(NULL, 0, &g) == -1, "page_geom NULL doc -> -1");
    CHECK(safepdf_doc_page_geom(d, 0, NULL) == -1, "page_geom NULL out -> -1");

    /* Rotated pages render the same through the worker and in process, with and without an
       extra rotation. */
    check_render_equal(d, "tree.pdf", 1, 1, 2, 0);
    check_render_equal(d, "tree.pdf", 0, 1, 2, 3);
    check_render_equal(d, "tree.pdf", 3, 1, 2, 1);
    safepdf_doc_release(d);
}

/* ---- page index non-empty on a text page; in-process requests ---- */
static void test_text(void) {
    safepdf_document *d = open_golden("text/latin.pdf", NULL);
    if (!d) { CHECK(0, "open latin.pdf"); return; }
    reply r;
    reply_init(&r);
    safepdf_doc_page_index(d, 0, NULL, SAFEPDF_PRIO_CURRENT, q, on_index, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "page index (%s)", r.error);
    safepdf_page_index *x = r.result;
    if (x) {
        CHECK(x->cell_count > 0 && x->line_count > 0, "cells %zu lines %zu", x->cell_count, x->line_count);
        size_t chars = 0, badline = 0, badbox = 0;
        for (size_t i = 0; i < x->cell_count; i++) {
            chars += strlen(x->cells[i].text);
            if (x->cells[i].line >= x->line_count) badline++;
            if (!(x->cells[i].box.llx <= x->cells[i].box.urx)) badbox++;
        }
        CHECK(chars > 0, "cell text present");
        CHECK(badline == 0 && badbox == 0, "cells consistent (%zu bad lines, %zu bad boxes)", badline, badbox);
        printf("page index: %zu cells, %zu lines, first \"%s\"\n", x->cell_count, x->line_count,
               x->cell_count ? x->cells[0].text : "");
    }
    safepdf_free_page_index(x);

    reply_init(&r);
    safepdf_doc_attachments(d, q, on_atts, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "attachments (%s)", r.error);
    safepdf_attachment_list *al = r.result;
    CHECK(al && al->count == 0 && al->icon_count == 0, "no attachments in latin.pdf");
    safepdf_free_attachments(al);

    reply_init(&r);
    safepdf_doc_attachment_bytes(d, 0, q, on_bytes, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_ERROR, "attachment 0 -> error (%s)", r.error);

    reply_init(&r);
    safepdf_doc_layers(d, q, on_layers, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "layers (%s)", r.error);
    safepdf_layers *ly = r.result;
    CHECK(ly && ly->count == 0 && ly->initial.known_count == 0, "no layers in latin.pdf");
    safepdf_free_layers(ly);

    safepdf_layers_state st;
    char *err = NULL;
    CHECK(safepdf_layers_toggle(d, NULL, 0, &st, &err) == 0 && st.known_count == 0, "toggle without layers");
    safepdf_free_layers_state(&st);
    free(err);

    /* A page index under an explicit (empty) layers state. */
    safepdf_layers_state empty = { 0 };
    reply_init(&r);
    safepdf_doc_page_index(d, 0, &empty, 0, q, on_index, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "page index with a layers state (%s)", r.error);
    safepdf_free_page_index(r.result);
    safepdf_doc_release(d);
}

/* ---- links, labels and outline on files that have them ---- */
static void test_nav(void) {
    safepdf_document *d = open_golden("pages/outline.pdf", NULL);
    CHECK(d != NULL, "open outline.pdf");
    if (d) {
        reply r;
        reply_init(&r);
        safepdf_doc_outline(d, SAFEPDF_PRIO_CURRENT, q, on_outline, &r);
        CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "outline (%s)", r.error);
        safepdf_outline *o = r.result;
        CHECK(o && o->count > 0, "outline has items");
        if (o) {
            int depth_ok = 1;
            for (size_t i = 0; i < o->count; i++) {
                if (i == 0 ? o->items[i].depth != 0 : o->items[i].depth > o->items[i - 1].depth + 1) depth_ok = 0;
                if (!o->items[i].title || !o->items[i].action.text) depth_ok = 0;
            }
            CHECK(depth_ok, "outline depths clamped, strings present");
            printf("outline: %zu items, first \"%s\" (action %d page %zu)\n", o->count,
                   o->count ? o->items[0].title : "", o->count ? (int)o->items[0].action.kind : -1,
                   o->count ? o->items[0].action.page : 0);
        }
        safepdf_free_outline(o);
        safepdf_doc_release(d);
    }

    d = open_golden("pages/tree.pdf", NULL);
    CHECK(d != NULL, "open tree.pdf");
    if (!d) return;
    size_t n = safepdf_doc_page_count(d), total = 0;
    for (size_t p = 0; p < n; p++) {
        reply r;
        reply_init(&r);
        safepdf_doc_links(d, p, SAFEPDF_PRIO_VISIBLE, q, on_links, &r);
        CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "links of page %zu (%s)", p, r.error);
        safepdf_link_list *l = r.result;
        if (l) {
            total += l->count;
            for (size_t i = 0; i < l->count; i++)
                printf("link p%zu: [%g %g %g %g] kind %d page %zu text \"%s\"\n", p, l->links[i].box.llx,
                       l->links[i].box.lly, l->links[i].box.urx, l->links[i].box.ury,
                       (int)l->links[i].action.kind, l->links[i].action.page, l->links[i].action.text);
        }
        safepdf_free_links(l);
    }
    CHECK(total > 0, "tree.pdf has links (%zu)", total);

    reply r;
    reply_init(&r);
    safepdf_doc_page_labels(d, q, on_labels, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "labels (%s)", r.error);
    safepdf_label_list *lb = r.result;
    CHECK(lb && lb->count == n, "one label per page");
    if (lb) {
        size_t named = 0;
        for (size_t i = 0; i < lb->count; i++) if (lb->labels[i][0]) named++;
        CHECK(named > 0, "tree.pdf has page labels");
        printf("labels: %zu pages, first \"%s\"\n", lb->count, lb->count ? lb->labels[0] : "");
    }
    safepdf_free_labels(lb);
    safepdf_doc_release(d);
}

/* ---- open settings (task 11.3c2): generated three-page files, as the Tk smoke case 1s ---- */

/* A three-page PDF whose catalog adds `cat` and whose /Info /Title is `title`, malloc'd. */
static uint8_t *settings_pdf(const char *cat, const char *title, size_t *len) {
    char objs[10][256];
    snprintf(objs[1], 256, "<< /Type /Catalog /Pages 2 0 R %s >>", cat);
    snprintf(objs[2], 256, "<< /Type /Pages /Kids [3 0 R 4 0 R 5 0 R] /Count 3 /MediaBox [0 0 612 792] >>");
    for (int i = 0; i < 3; i++) {
        snprintf(objs[3 + i], 256, "<< /Type /Page /Parent 2 0 R /Contents %d 0 R >>", 6 + i);
        char c[64];
        snprintf(c, sizeof c, "0.%d g 72 72 %d %d re f", 2 + i, 100 + 60 * i, 100 + 100 * i);
        snprintf(objs[6 + i], 256, "<< /Length %zu >>\nstream\n%s\nendstream", strlen(c), c);
    }
    snprintf(objs[9], 256, "<< /Title (%s) >>", title);
    size_t cap = 8192, n = 0;
    char *b = malloc(cap);
    if (!b) return NULL;
    long offs[10];
    n += (size_t)snprintf(b + n, cap - n, "%%PDF-1.7\n");
    for (int i = 1; i <= 9; i++) {
        offs[i] = (long)n;
        n += (size_t)snprintf(b + n, cap - n, "%d 0 obj\n%s\nendobj\n", i, objs[i]);
    }
    long x = (long)n;
    n += (size_t)snprintf(b + n, cap - n, "xref\n0 10\n0000000000 65535 f \n");
    for (int i = 1; i <= 9; i++) n += (size_t)snprintf(b + n, cap - n, "%010ld 00000 n \n", offs[i]);
    n += (size_t)snprintf(b + n, cap - n,
                          "trailer\n<< /Size 10 /Root 1 0 R /Info 9 0 R >>\nstartxref\n%ld\n%%%%EOF\n", x);
    *len = n;
    return (uint8_t *)b;
}

static int open_settings_of(const char *cat, const char *title, safepdf_open_settings *os) {
    size_t len = 0;
    uint8_t *b = settings_pdf(cat, title, &len);
    char *err = NULL;
    safepdf_document *d = b ? safepdf_doc_open_bytes(b, len, NULL, &err) : NULL;
    free(b);
    if (!d) { CHECK(0, "open settings fixture (%s): %s", cat, err ? err : "?"); free(err); return -1; }
    int rc = safepdf_doc_open_settings(d, os);
    CHECK(rc == 0, "safepdf_doc_open_settings (%s)", cat);
    safepdf_doc_release(d);
    return rc;
}

static void test_open_settings(void) {
    safepdf_open_settings os;
    CHECK(safepdf_doc_open_settings(NULL, &os) == -1, "open settings of NULL");
    /* No settings: the default view, nothing to note. */
    if (open_settings_of("", "unused", &os) == 0) {
        CHECK(!os.has_layout && os.scroll == SAFEPDF_SCROLL_VERTICAL && os.spread == SAFEPDF_SPREAD_NONE &&
              !os.rtl && os.page_mode == SAFEPDF_PAGE_MODE_UNSET && !os.has_dest &&
              os.zoom.kind == SAFEPDF_ZOOM_AUTO && !os.title && os.note_count == 0,
              "no settings: defaults");
        safepdf_free_open_settings(&os);
    }
    /* Two pages, page 1 on the right; open at page 3, 150 %, its top-left. */
    if (open_settings_of("/PageLayout /TwoPageRight /OpenAction [5 0 R /XYZ 0 792 1.5]", "unused", &os) == 0) {
        CHECK(os.has_layout && os.scroll == SAFEPDF_SCROLL_PAGE && os.spread == SAFEPDF_SPREAD_EVEN,
              "TwoPageRight: page scrolling, even spreads (%u, %u)", os.scroll, os.spread);
        CHECK(os.has_dest && os.dest_page == 2 && os.has_left && os.left.num == 0 && os.has_top &&
              os.top.num == 792 && os.top.den == 1 && os.zoom.kind == SAFEPDF_ZOOM_PERCENT &&
              os.zoom.pct == 150, "XYZ open action: page %zu zoom %u/%u", os.dest_page,
              os.zoom.kind, os.zoom.pct);
        printf("open settings: TwoPageRight + XYZ -> scroll %u spread %u page %zu zoom %u%%\n",
               os.scroll, os.spread, os.dest_page + 1, os.zoom.pct);
        safepdf_free_open_settings(&os);
    }
    /* FitH: Page Width, a top and no left. */
    if (open_settings_of("/PageLayout /TwoColumnLeft /OpenAction [4 0 R /FitH 700]", "unused", &os) == 0) {
        CHECK(os.scroll == SAFEPDF_SCROLL_VERTICAL && os.spread == SAFEPDF_SPREAD_ODD &&
              os.dest_page == 1 && !os.has_left && os.has_top && os.top.num == 700 &&
              os.zoom.kind == SAFEPDF_ZOOM_PAGE_WIDTH, "TwoColumnLeft + FitH");
        safepdf_free_open_settings(&os);
    }
    /* JavaScript is never run: no destination, a note. */
    if (open_settings_of("/OpenAction << /S /JavaScript /JS (app.alert\\(1\\)) >>", "unused", &os) == 0) {
        CHECK(!os.has_dest && os.zoom.kind == SAFEPDF_ZOOM_AUTO && os.note_count == 1 &&
              strstr(os.notes[0], "JavaScript") && strstr(os.notes[0], "not executed"),
              "JavaScript open action ignored with a note (%s)", os.note_count ? os.notes[0] : "-");
        if (os.note_count) printf("open settings note: %s\n", os.notes[0]);
        safepdf_free_open_settings(&os);
    }
    /* Right to left, the outline page mode, the document title. */
    if (open_settings_of("/PageMode /UseOutlines /ViewerPreferences << /Direction /R2L /DisplayDocTitle true "
                         "/HideToolbar true /CenterWindow true >>", "Open Settings Test", &os) == 0) {
        CHECK(os.rtl && os.page_mode == SAFEPDF_PAGE_MODE_USE_OUTLINES && os.hide_toolbar &&
              os.center_window && !os.fit_window && os.display_doc_title && os.title &&
              strcmp(os.title, "Open Settings Test") == 0, "R2L, UseOutlines, title %s",
              os.title ? os.title : "(none)");
        safepdf_free_open_settings(&os);
    }
    /* A bad /PageLayout value: ignored with a note. */
    if (open_settings_of("/PageLayout /Sideways", "unused", &os) == 0) {
        CHECK(!os.has_layout && os.note_count == 1 && strstr(os.notes[0], "PageLayout"),
              "bad /PageLayout noted (%s)", os.note_count ? os.notes[0] : "-");
        safepdf_free_open_settings(&os);
    }
}

/* ---- cancel a queued request and one in flight ---- */
static void test_cancel(void) {
    safepdf_open_options o = { .test_stall_ms = 4000 };
    safepdf_document *d = open_golden("text/latin.pdf", &o);
    if (!d) { CHECK(0, "open with stall"); return; }
    reply a, b;
    reply_init(&a);
    reply_init(&b);
    safepdf_request_id ia = safepdf_doc_render(d, 0, 1, 1, 0, NULL, SAFEPDF_PRIO_CURRENT, q, on_image, &a);
    usleep(1000 * 1000); /* the worker is spawned and A is in flight (stalled for 4 s) */
    CHECK(dispatch_semaphore_wait(a.done, DISPATCH_TIME_NOW) != 0, "A still running");
    safepdf_request_id ib = safepdf_doc_render(d, 0, 2, 1, 0, NULL, SAFEPDF_PRIO_THUMBNAIL, q, on_image, &b);
    double t0 = now_ms();
    safepdf_doc_cancel(d, ib);
    safepdf_doc_cancel(d, ia);
    CHECK(wait_for(&a, 30000) == 0, "in-flight cancel delivered");
    CHECK(wait_for(&b, 30000) == 0, "queued cancel delivered");
    double dt = now_ms() - t0;
    CHECK(a.status == SAFEPDF_STATUS_CANCELLED && a.result == NULL, "in flight -> cancelled (%d %s)", a.status, a.error);
    CHECK(b.status == SAFEPDF_STATUS_CANCELLED && b.result == NULL, "queued -> cancelled (%d %s)", b.status, b.error);
    CHECK(dt < 2000, "cancel did not wait for the stalled render (%.0f ms)", dt);
    printf("cancel: in-flight and queued delivered %.0f ms after the cancel\n", dt);

    /* The next request works (fresh worker): a page index is not stalled. */
    reply c;
    reply_init(&c);
    safepdf_doc_page_index(d, 0, NULL, 0, q, on_index, &c);
    CHECK(wait_for(&c, 30000) == 0 && c.status == SAFEPDF_STATUS_OK, "request after a cancel (%s)", c.error);
    safepdf_free_page_index(c.result);

    /* raise: harmless on queued and unknown ids. */
    safepdf_doc_raise(d, 999999, 0);
    safepdf_doc_cancel(d, 999999);
    safepdf_doc_release(d);
}

/* ---- release while a request is pending; retain/release ---- */
static void test_release_pending(void) {
    safepdf_open_options o = { .test_stall_ms = 5000 };
    safepdf_document *d = open_golden("text/latin.pdf", &o);
    if (!d) { CHECK(0, "open with stall"); return; }
    CHECK(safepdf_doc_retain(d) == d, "retain");
    safepdf_doc_release(d); /* back to one reference: nothing closes */
    reply a, b;
    reply_init(&a);
    reply_init(&b);
    safepdf_doc_render(d, 0, 1, 1, 0, NULL, 0, q, on_image, &a);
    safepdf_doc_render(d, 0, 2, 1, 0, NULL, 1, q, on_image, &b);
    usleep(1000 * 1000); /* A in flight (stalled for 5 s), B queued */
    CHECK(dispatch_semaphore_wait(a.done, DISPATCH_TIME_NOW) != 0, "A still running");
    double t0 = now_ms();
    safepdf_doc_release(d);
    double dt = now_ms() - t0;
    CHECK(wait_for(&a, 5000) == 0 && wait_for(&b, 5000) == 0, "pending callbacks delivered after release");
    CHECK(a.status == SAFEPDF_STATUS_CANCELLED && b.status == SAFEPDF_STATUS_CANCELLED,
          "pending -> cancelled (%d %d)", a.status, b.status);
    CHECK(a.calls == 1 && b.calls == 1, "exactly once");
    CHECK(dt < 4000, "release drained without waiting for the stalled render (%.0f ms)", dt);
    printf("release with 2 pending: %.0f ms\n", dt);
}

/* ---- the deadline kills the worker; the next request respawns it ---- */
static void test_deadline(void) {
    safepdf_open_options o = { .test_stall_ms = 3000, .deadline_ms = 700 };
    safepdf_document *d = open_golden("text/latin.pdf", &o);
    if (!d) { CHECK(0, "open with deadline"); return; }
    reply a;
    reply_init(&a);
    safepdf_doc_render(d, 0, 1, 1, 0, NULL, 0, q, on_image, &a);
    CHECK(wait_for(&a, 30000) == 0, "deadline delivered");
    CHECK(a.status == SAFEPDF_STATUS_ERROR && strstr(a.error, "too long"), "deadline -> error (%d %s)", a.status, a.error);
    printf("deadline: \"%s\"\n", a.error);
    reply b;
    reply_init(&b);
    safepdf_doc_page_index(d, 0, NULL, 0, q, on_index, &b);
    CHECK(wait_for(&b, 30000) == 0 && b.status == SAFEPDF_STATUS_OK, "respawned after the deadline (%s)", b.error);
    safepdf_free_page_index(b.result);
    safepdf_doc_release(d);
}

/* ---- task 13.15: a stalled open fails at the deadline; the asynchronous open returns at once ---- */
typedef struct {
    dispatch_semaphore_t done;
    safepdf_document *doc;
    char error[512];
    int calls;
} opened;

static void on_open(void *ctx, safepdf_document *doc, const char *err) {
    opened *o = ctx;
    o->doc = doc;
    o->calls++;
    if (err) snprintf(o->error, sizeof o->error, "%s", err);
    dispatch_semaphore_signal(o->done);
}

static void test_stalled_open(void) {
    char *p = path_of("text/latin.pdf");
    const char *kinds[] = { "openDoc", "docFacts" };
    for (size_t k = 0; k < 2; k++) {
        safepdf_open_options o = { .deadline_ms = 1000, .test_stall_ms = 6000,
                                   .test_stall_on = kinds[k] };
        char *err = NULL;
        double t0 = now_ms();
        safepdf_document *d = safepdf_doc_open_file(p, &o, &err);
        double dt = now_ms() - t0;
        CHECK(d == NULL && err && strstr(err, "too long"), "open stalled in %s -> error (%s)",
              kinds[k], err ? err : "");
        CHECK(dt < 5000, "the open stalled in %s ended at the deadline (%.0f ms)", kinds[k], dt);
        printf("stalled open (%s): %.0f ms: \"%s\"\n", kinds[k], dt, err ? err : "");
        safepdf_doc_release(d);
        free(err);
    }
    /* The asynchronous open: returns at once, calls back exactly once with the error. */
    safepdf_open_options o = { .deadline_ms = 1000, .test_stall_ms = 6000, .test_stall_on = "docFacts" };
    opened a = { .done = dispatch_semaphore_create(0) };
    double t0 = now_ms();
    CHECK(safepdf_doc_open_file_async(p, &o, q, on_open, &a) == 0, "async open submitted");
    double dt = now_ms() - t0;
    CHECK(dt < 200, "the asynchronous open returned at once (%.0f ms)", dt);
    CHECK(dispatch_semaphore_wait(a.done, dispatch_time(DISPATCH_TIME_NOW, 30000000000L)) == 0,
          "async open called back");
    CHECK(a.calls == 1 && a.doc == NULL && strstr(a.error, "too long"), "async stalled open -> error (%s)",
          a.error);
    /* ... and opens a good file. */
    opened b = { .done = dispatch_semaphore_create(0) };
    CHECK(safepdf_doc_open_file_async(p, NULL, q, on_open, &b) == 0, "async open submitted");
    CHECK(dispatch_semaphore_wait(b.done, dispatch_time(DISPATCH_TIME_NOW, 30000000000L)) == 0 &&
              b.doc != NULL && safepdf_doc_page_count(b.doc) >= 1,
          "async open of latin.pdf (%s)", b.error);
    safepdf_doc_release(b.doc);
    CHECK(safepdf_doc_open_file_async(NULL, NULL, q, on_open, &b) == -1, "async open without a path");
    free(p);
}

/* ---- task 13.32: a page stopped by the render work allowance is delivered as partial ---- */
static void test_partial(void) {
    safepdf_open_options zero = { .test_zero_render_work = 1 };
    safepdf_document *d = open_golden("text/latin.pdf", &zero);
    CHECK(d != NULL, "open with a zero render work allowance");
    if (!d) return;
    reply r;
    reply_init(&r);
    safepdf_doc_render(d, 0, 1, 2, 0, NULL, 0, q, on_image, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "partial render delivered (%s)", r.error);
    safepdf_image *img = r.result;
    CHECK(img && img->partial, "the page is marked partial");
    safepdf_free_image(img);
    safepdf_doc_release(d);
    d = open_golden("text/latin.pdf", NULL);
    if (!d) { CHECK(0, "open"); return; }
    reply_init(&r);
    safepdf_doc_render(d, 0, 1, 2, 0, NULL, 0, q, on_image, &r);
    CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "render delivered (%s)", r.error);
    img = r.result;
    CHECK(img && !img->partial, "a complete page is not marked partial");
    safepdf_free_image(img);
    printf("partial: a zero allowance stops latin.pdf page 1; the default allowance does not\n");
    safepdf_doc_release(d);
}

/* ---- the API from a callback (a GCD thread the runtime has not seen) ---- */
typedef struct { safepdf_document *d; reply inner; dispatch_semaphore_t done; } chain;

static void chain_first(void *c, safepdf_request_id i, safepdf_status s, const char *e, safepdf_image *x) {
    (void)i; (void)s; (void)e;
    chain *ch = c;
    safepdf_free_image(x);
    safepdf_doc_page_index(ch->d, 0, NULL, 0, q, on_index, &ch->inner);
    dispatch_semaphore_signal(ch->done);
}

static void test_chain(void) {
    safepdf_document *d = open_golden("text/latin.pdf", NULL);
    if (!d) { CHECK(0, "open"); return; }
    chain ch = { .d = d, .done = dispatch_semaphore_create(0) };
    reply_init(&ch.inner);
    dispatch_queue_t other = dispatch_get_global_queue(QOS_CLASS_UTILITY, 0);
    safepdf_doc_render(d, 0, 1, 2, 0, NULL, 0, other, chain_first, &ch);
    CHECK(dispatch_semaphore_wait(ch.done, dispatch_time(DISPATCH_TIME_NOW, 30000000000L)) == 0, "first callback");
    CHECK(wait_for(&ch.inner, 30000) == 0 && ch.inner.status == SAFEPDF_STATUS_OK,
          "request submitted from a callback (%s)", ch.inner.error);
    safepdf_free_page_index(ch.inner.result);
    safepdf_doc_release(d);
}

/* ---- malformed and missing files: errors, not crashes ---- */
static void test_errors(void) {
    char *err = NULL;
    const char junk[] = "this is not a PDF at all";
    safepdf_document *d = safepdf_doc_open_bytes((const uint8_t *)junk, sizeof junk - 1, NULL, &err);
    CHECK(d == NULL && err != NULL, "garbage bytes -> error");
    printf("garbage: \"%s\"\n", err ? err : "");
    free(err);
    err = NULL;
    d = open_golden("header/missing-header.bin", NULL);
    CHECK(d == NULL, "missing header -> error");
    char *p = path_of("header/broken-startxref.pdf");
    d = safepdf_doc_open_file(p, NULL, &err);
    printf("broken-startxref: %s%s\n", d ? "opened (repaired: " : "error: ", d ? (safepdf_doc_is_repaired(d) ? "yes)" : "no)") : (err ? err : ""));
    safepdf_doc_release(d);
    free(err);
    err = NULL;
    safepdf_open_options strict = { .strict = 1 };
    d = safepdf_doc_open_file(p, &strict, &err);
    CHECK(d == NULL || !safepdf_doc_is_repaired(d), "strict mode never repairs");
    safepdf_doc_release(d);
    free(err);
    err = NULL;
    free(p);
    d = safepdf_doc_open_file("/nonexistent/file.pdf", NULL, &err);
    CHECK(d == NULL && err != NULL, "missing file -> error");
    free(err);
    err = NULL;
    p = path_of("text/latin.pdf");
    d = safepdf_doc_open_file(p, NULL, &err);
    CHECK(d != NULL, "open_file latin.pdf (%s)", err ? err : "");
    CHECK(d && safepdf_doc_byte_count(d) > 0, "byte count");
    safepdf_doc_release(d);
    free(err);
    err = NULL;
    safepdf_open_options nowk = { .worker_path = "/nonexistent/worker" };
    d = safepdf_doc_open_file(p, &nowk, &err);
    CHECK(d == NULL && err && strstr(err, "no document worker"), "missing worker -> error (%s)", err ? err : "");
    free(err);
    free(p);
}

/* ---- the sidebar's rules and the identity line (task 11.3d2) ---- */

/* A PDF of `n` objects (objs[0] is object 1) with an xref table; malloc'd, length in *len. */
static uint8_t *mini_pdf(const char *const *objs, size_t n, size_t *len) {
    size_t cap = 4096;
    for (size_t i = 0; i < n; i++) cap += strlen(objs[i]) + 64;
    char *b = malloc(cap + 64 * n);
    size_t *offs = calloc(n, sizeof *offs);
    size_t k = (size_t)sprintf(b, "%%PDF-1.7\n");
    for (size_t i = 0; i < n; i++) {
        offs[i] = k;
        k += (size_t)sprintf(b + k, "%zu 0 obj\n%s\nendobj\n", i + 1, objs[i]);
    }
    size_t x = k;
    k += (size_t)sprintf(b + k, "xref\n0 %zu\n0000000000 65535 f \n", n + 1);
    for (size_t i = 0; i < n; i++) k += (size_t)sprintf(b + k, "%010zu 00000 n \n", offs[i]);
    k += (size_t)sprintf(b + k, "trailer\n<< /Size %zu /Root 1 0 R >>\nstartxref\n%zu\n%%%%EOF\n", n + 1, x);
    free(offs);
    *len = k;
    return (uint8_t *)b;
}

static void test_sidebar(void) {
    safepdf_sidebar_content none = { false, false, false };
    safepdf_sidebar_content outl = { true, false, false };
    safepdf_sidebar_content all = { true, true, true };
    CHECK(safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_UNSET, outl) == SAFEPDF_PANEL_OUTLINE &&
          safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_UNSET, none) == SAFEPDF_PANEL_NONE &&
          safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_USE_THUMBS, none) == SAFEPDF_PANEL_THUMBNAILS &&
          safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_USE_ATTACHMENTS, outl) == SAFEPDF_PANEL_OUTLINE &&
          safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_USE_ATTACHMENTS, all) == SAFEPDF_PANEL_ATTACHMENTS &&
          safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_USE_OC, all) == SAFEPDF_PANEL_LAYERS &&
          safepdf_sidebar_on_load(SAFEPDF_PAGE_MODE_FULL_SCREEN, all) == SAFEPDF_PANEL_NONE,
          "Sidebar.onLoad");
    CHECK(safepdf_sidebar_available(SAFEPDF_PANEL_THUMBNAILS, none) &&
          !safepdf_sidebar_available(SAFEPDF_PANEL_OUTLINE, none) &&
          safepdf_sidebar_available(SAFEPDF_PANEL_LAYERS, all) &&
          !safepdf_sidebar_available(SAFEPDF_PANEL_NONE, all), "Sidebar.buttons");
    CHECK(safepdf_sidebar_pick(SAFEPDF_PANEL_LAYERS, outl) == SAFEPDF_PANEL_OUTLINE &&
          safepdf_sidebar_pick(SAFEPDF_PANEL_LAYERS, none) == SAFEPDF_PANEL_THUMBNAILS, "Sidebar.pick");
    safepdf_thumb_constants k;
    CHECK(safepdf_sidebar_constants(&k) == 0 && k.width == 98 && k.top == 12 && k.label_h == 20 &&
          k.gap == 14 && k.margin == 3 && k.budget == 40, "thumbnail constants");
    CHECK(safepdf_sidebar_thumb_scale(196, 254) == 0 && safepdf_sidebar_thumb_scale(512, 512) == 1,
          "thumbnail scale (12.3b)");

    uint32_t hs[100];
    for (size_t i = 0; i < 100; i++) hs[i] = 127;
    size_t *w = NULL, nw = 0;
    CHECK(safepdf_sidebar_thumbs_wanted(hs, 100, 98, 0, 400, &w, &nw) == 0 && nw == 6 && w &&
          w[0] == 1 && w[1] == 0 && w[2] == 2 && w[5] == 5, "Sidebar.thumbsWanted");
    free(w);
    uint64_t ys[2], total = 0;
    uint32_t two[2] = { 127, 76 };
    CHECK(safepdf_sidebar_thumb_layout(two, 2, 98, ys, &total) == 0 && ys[0] == 12 &&
          ys[1] == 12 + 127 + 34 && total == 12 + 127 + 34 + 76 + 34, "Sidebar.thumbLayout");
    size_t held[45], want[2] = { 0, 1 };
    for (size_t i = 0; i < 45; i++) held[i] = i;
    size_t *ev = NULL, nev = 0;
    CHECK(safepdf_sidebar_thumb_evict(held, 45, want, 2, 0, &ev, &nev) == 0 && nev == 5 && ev &&
          ev[0] == 44, "Sidebar.thumbEvict");
    free(ev);
    size_t depths[4] = { 0, 1, 2, 0 };
    bool opens[4] = { true, false, false, false };
    safepdf_tree_row rows[4];
    CHECK(safepdf_sidebar_tree(depths, opens, 4, rows) == 0 && rows[0].parent == -1 &&
          rows[1].parent == 0 && rows[2].parent == 1 && rows[3].parent == -1 && rows[0].has_kids &&
          rows[0].open && rows[1].has_kids && !rows[1].open && !rows[2].has_kids, "Sidebar.rows");

    char *s = safepdf_identity_line("/a/b\xE2\x80\xAE" "fdp.pdf", false);
    CHECK(s && strcmp(s, "SafePDF is showing b fdp.pdf (/a/b fdp.pdf) - this line is drawn by SafePDF, never by the document") == 0,
          "identity line: %s", s ? s : "(null)");
    free(s);
    s = safepdf_identity_line(NULL, false);
    CHECK(s && strcmp(s, "SafePDF: no document") == 0, "identity line without a document");
    free(s);
    s = safepdf_attachment_target_problem("x.txt", false, true, false, true, false);
    CHECK(s && strcmp(s, "x.txt is read-only; choose another name") == 0, "target problem: %s", s ? s : "(null)");
    free(s);
    CHECK(safepdf_attachment_target_problem("x.txt", false, false, false, true, false) == NULL, "target ok");
    safepdf_action act = { .kind = SAFEPDF_ACTION_OTHER, .text = "Launch" };
    s = safepdf_action_describe(&act, NULL, 0, 3);
    CHECK(s && strcmp(s, "link action /Launch (not followed)") == 0, "Links.describe: %s", s ? s : "(null)");
    free(s);

    /* The thumbnail of a page: outline.pdf's first page. */
    safepdf_document *d = open_golden("pages/outline.pdf", NULL);
    CHECK(d != NULL, "open outline.pdf");
    if (d) {
        double pw = 0, ph = 0;
        safepdf_doc_page_size(d, 0, &pw, &ph);
        safepdf_thumb t, t1;
        CHECK(safepdf_doc_thumb(d, 0, 0, &t) == 0 && t.width == 98 && t.zoom_den > 0 &&
              fabs((double)t.zoom_num / (double)t.zoom_den * pw - 98) < 1e-6 &&
              fabs(t.height - 98 * ph / pw) <= 1, "thumbnail of page 1: %u x %u", t.width, t.height);
        CHECK(safepdf_doc_thumb(d, 0, 1, &t1) == 0 && fabs(t1.height - 98 * pw / ph) <= 1,
              "thumbnail of page 1 turned: %u x %u", t1.width, t1.height);
        CHECK(safepdf_doc_thumb(d, 99999, 0, &t) == -1 && safepdf_doc_thumb(d, 0, 4, &t) == -1,
              "thumbnail out of range");
        printf("thumbnail of outline.pdf page 1: %u x %u px at %llu/%llu px/pt\n", t1.width, t1.height,
               (unsigned long long)t1.zoom_num, (unsigned long long)t1.zoom_den);
        safepdf_doc_release(d);
    }

    /* Attachments: what the panel shows before decoding, and the bytes. */
    static const char hello[] = "Hello from an attachment.\n";
    char ef[256];
    snprintf(ef, sizeof ef, "<< /Type /EmbeddedFile /Subtype /text#2Fplain /Params << /Size %zu >> /Length %zu >>\nstream\n%s\nendstream",
             strlen(hello), strlen(hello), hello);
    const char *objs[] = {
        "<< /Type /Catalog /Pages 2 0 R /PageMode /UseAttachments /Names << /EmbeddedFiles << /Names [(hello.txt) 5 0 R (ext) 6 0 R] >> >> >>",
        "<< /Type /Pages /Kids [3 0 R] /Count 1 /MediaBox [0 0 612 792] >>",
        "<< /Type /Page /Parent 2 0 R /Contents 4 0 R >>",
        "<< /Length 0 >>\nstream\n\nendstream",
        "<< /Type /Filespec /F (hello.txt) /UF (hello.txt) /Desc (A greeting) /EF << /F 7 0 R >> >>",
        "<< /Type /Filespec /F (external.pdf) >>",
        ef,
    };
    size_t len = 0;
    uint8_t *pdf = mini_pdf(objs, 7, &len);
    char *err = NULL;
    d = safepdf_doc_open_bytes(pdf, len, NULL, &err);
    free(pdf);
    CHECK(d != NULL, "open the attachments PDF (%s)", err ? err : "");
    free(err);
    if (d) {
        reply r;
        reply_init(&r);
        safepdf_doc_attachments(d, q, on_atts, &r);
        CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "attachments (%s)", r.error);
        safepdf_attachment_list *al = r.result;
        CHECK(al && al->count == 2, "two attachments (%zu)", al ? al->count : 0);
        if (al && al->count == 2) {
            safepdf_attachment *a = &al->items[0], *e = &al->items[1];
            CHECK(strcmp(a->size_text, "26 B") == 0 && a->has_stream &&
                  strstr(a->tooltip, "A greeting") && strstr(a->tooltip, "Type: text/plain"),
                  "hello.txt row: %s / %s", a->size_text, a->tooltip);
            CHECK(strcmp(e->size_text, "\xE2\x80\x94") == 0 && !e->has_stream && e->problem == 1,
                  "external row: %s problem %d", e->size_text, e->problem);
            char *after = safepdf_attachment_size_after(a, true, 26);
            CHECK(after && strcmp(after, "26 B") == 0, "size after decoding");
            free(after);
            printf("attachments: %s %s [%s]; %s %s\n", a->name, a->size_text, a->tooltip, e->name, e->size_text);
        }
        safepdf_free_attachments(al);
        reply_init(&r);
        safepdf_doc_attachment_bytes(d, 0, q, on_bytes, &r);
        CHECK(wait_for(&r, 30000) == 0 && r.status == SAFEPDF_STATUS_OK, "attachment bytes (%s)", r.error);
        safepdf_bytes *by = r.result;
        CHECK(by && by->len == strlen(hello) && memcmp(by->data, hello, by->len) == 0, "attachment bytes equal");
        safepdf_free_bytes(by);
        safepdf_open_settings os;
        CHECK(safepdf_doc_open_settings(d, &os) == 0 && os.page_mode == SAFEPDF_PAGE_MODE_USE_ATTACHMENTS,
              "UseAttachments page mode");
        safepdf_free_open_settings(&os);
        safepdf_doc_release(d);
    }
}

/* ---- signatures (task 14.10b): the badge and the details through the worker ---- */

/* 2026-12-05 12:00:00Z: inside every fixture certificate's validity
   (scripts/differential-signatures.sh). */
static const int64_t sig_now = 1796472000;

/* A PEM text (one CERTIFICATE block, 64-column base64) of `der`; malloc'd. */
static char *pem_of(const uint8_t *der, size_t n) {
    static const char b64[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    size_t cap = 64 + (n / 3 + 1) * 4 + n / 48 + 64;
    char *out = malloc(cap);
    size_t o = (size_t)snprintf(out, cap, "-----BEGIN CERTIFICATE-----\n");
    size_t col = 0;
    for (size_t i = 0; i < n; i += 3) {
        uint32_t v = (uint32_t)der[i] << 16 | (i + 1 < n ? (uint32_t)der[i + 1] << 8 : 0) |
                     (i + 2 < n ? der[i + 2] : 0);
        out[o++] = b64[v >> 18 & 63];
        out[o++] = b64[v >> 12 & 63];
        out[o++] = i + 1 < n ? b64[v >> 6 & 63] : '=';
        out[o++] = i + 2 < n ? b64[v & 63] : '=';
        if ((col += 4) == 64) { out[o++] = '\n'; col = 0; }
    }
    snprintf(out + o, cap - o, "%s-----END CERTIFICATE-----\n", col ? "\n" : "");
    return out;
}

/* Verifies `rel` (relative to GOLDEN_DIR) with `n` anchors; the list (NULL on a failed call). */
static safepdf_sig_list *verify(const char *rel, const safepdf_bytes *anchors, size_t n) {
    safepdf_document *d = open_golden(rel, NULL);
    if (!d) { CHECK(0, "open %s", rel); return NULL; }
    reply r;
    reply_init(&r);
    safepdf_request_id id = safepdf_doc_verify_sigs(d, anchors, n, sig_now, q, on_sigs, &r);
    CHECK(id > 0, "verify %s: id", rel);
    CHECK(wait_for(&r, 60000) == 0, "verify %s: callback", rel);
    CHECK(r.status == SAFEPDF_STATUS_OK && r.id == id && r.calls == 1, "verify %s: status %d (%s)",
          rel, r.status, r.error);
    safepdf_doc_release(d);
    safepdf_sig_list *x = r.result;
    if (x) {
        printf("verify %s (%zu anchors): state %d badge %d \"%s\"%s%s\n", rel, n, x->state, x->badge,
               x->badge_text, x->why[0] ? " why: " : "", x->why);
    }
    return x;
}

/* The value of the first line labelled `label` of `g` (NULL when none). */
static const char *line_of(const safepdf_sig *g, const char *label) {
    for (size_t i = 0; i < g->line_count; i++)
        if (strcmp(g->lines[i].label, label) == 0) return g->lines[i].value;
    return NULL;
}

/* The number of lines labelled `label` of `g`. */
static size_t lines_labelled(const safepdf_sig *g, const char *label) {
    size_t k = 0;
    for (size_t i = 0; i < g->line_count; i++) k += strcmp(g->lines[i].label, label) == 0;
    return k;
}

static void test_sigs(void) {
    size_t rlen = 0, vlen = 0;
    char *rp = path_of("sig/root.der"), *vp = path_of("../fixtures-sig-verify/root.der");
    uint8_t *root = read_all(rp, &rlen), *vroot = read_all(vp, &vlen);
    free(rp);
    free(vp);
    if (!root || !vroot) {
        CHECK(0, "read the fixtures' root certificates");
        free(root);
        free(vroot);
        return;
    }
    safepdf_bytes der = { root, rlen };
    char *pem = pem_of(root, rlen);
    safepdf_bytes pemb = { (uint8_t *)pem, strlen(pem) };

    /* Valid and covering the whole document, with the root as DER and as PEM. */
    safepdf_bytes *ways[] = { &der, &pemb };
    for (int k = 0; k < 2; k++) {
        safepdf_sig_list *x = verify("sig/p256-sha512-detached.pdf", ways[k], 1);
        if (!x) continue;
        CHECK(x->state == SAFEPDF_SIGS_VERDICTS && x->badge == SAFEPDF_SIG_BADGE_VALID,
              "%s anchor: valid (state %d badge %d)", k ? "PEM" : "DER", x->state, x->badge);
        CHECK(strcmp(x->badge_text, "signature valid") == 0, "badge text \"%s\"", x->badge_text);
        CHECK(x->count == 1 && x->total == 1, "one signature (%zu of %zu)", x->count, x->total);
        if (x->count == 1) {
            const safepdf_sig *g = &x->sigs[0];
            CHECK(g->badge == SAFEPDF_SIG_BADGE_VALID, "signature class %d", g->badge);
            CHECK(strcmp(g->summary, "valid, covers the whole document") == 0, "summary \"%s\"", g->summary);
            CHECK(strstr(g->headline, "revocation not checked") != NULL, "headline \"%s\"", g->headline);
            CHECK(strstr(x->detail, "revocation not checked") != NULL, "detail \"%s\"", x->detail);
            const char *rev = line_of(g, "revocation");
            CHECK(rev && strcmp(rev, "not checked") == 0, "revocation line");
            const char *st = line_of(g, "signing time");
            CHECK(st && strstr(st, "not verified") && strstr(st, "2026-12-11"),
                  "signing time line \"%s\"", st ? st : "");
            CHECK(strcmp(g->signing_time, "2026-12-11 20:35:23 UTC") == 0, "signing time \"%s\"",
                  g->signing_time);
            CHECK(lines_labelled(g, "path") == 3, "chain path signer, EC CA, root (%zu)", lines_labelled(g, "path"));
            const char *ch = line_of(g, "chain");
            CHECK(ch && strncmp(ch, "trusted", 7) == 0, "chain line \"%s\"", ch ? ch : "");
            CHECK(g->signer[0] != 0, "a signer name");
            if (k == 0)
                for (size_t i = 0; i < g->line_count; i++)
                    printf("    %s: %s\n", g->lines[i].label, g->lines[i].value);
        }
        safepdf_free_sigs(x);
    }

    /* No anchors: the cryptography holds, the signer is not trusted. */
    safepdf_sig_list *x = verify("sig/p256-sha512-detached.pdf", NULL, 0);
    if (x) {
        CHECK(x->badge == SAFEPDF_SIG_BADGE_NOT_TRUSTED && strcmp(x->badge_text, "signer not trusted") == 0,
              "no anchors: not trusted (%d \"%s\")", x->badge, x->badge_text);
        CHECK(x->count == 1 && strncmp(x->sigs[0].summary, "signer not trusted", 18) == 0, "summary");
        safepdf_free_sigs(x);
    }

    /* Changed after signing: the core's summary is the badge, the coverage is in the lines. */
    x = verify("sig/annotated.pdf", &der, 1);
    if (x) {
        CHECK(x->badge == SAFEPDF_SIG_BADGE_CHANGED &&
                  strcmp(x->badge_text, "valid, 2 objects changed after signing") == 0,
              "annotated: changed (%d \"%s\")", x->badge, x->badge_text);
        const char *cov = x->count ? line_of(&x->sigs[0], "coverage") : NULL;
        CHECK(cov && strstr(cov, "revisions 1 of 2"), "coverage line \"%s\"", cov ? cov : "");
        safepdf_free_sigs(x);
    }

    /* Invalid: the signed bytes were changed. */
    safepdf_bytes vder = { vroot, vlen };
    x = verify("../fixtures-sig-verify/tampered.pdf", &vder, 1);
    if (x) {
        CHECK(x->badge == SAFEPDF_SIG_BADGE_INVALID && strcmp(x->badge_text, "signature invalid") == 0,
              "tampered: invalid (%d \"%s\")", x->badge, x->badge_text);
        safepdf_free_sigs(x);
    }

    /* Unsupported (task 14.21): its own class, the core's "unsupported: ..." headline in the
       details. */
    x = verify("../fixtures-sig-verify/rfc3161.pdf", &vder, 1);
    if (x) {
        CHECK(x->state == SAFEPDF_SIGS_VERDICTS && x->badge == SAFEPDF_SIG_BADGE_UNSUPPORTED &&
                  strcmp(x->badge_text, "signature unsupported") == 0,
              "rfc3161: unsupported (%d \"%s\")", x->badge, x->badge_text);
        CHECK(x->count == 1 && x->sigs[0].badge == SAFEPDF_SIG_BADGE_UNSUPPORTED &&
                  strncmp(x->sigs[0].headline, "unsupported: ", 13) == 0,
              "rfc3161: headline \"%s\"", x->count ? x->sigs[0].headline : "");
        CHECK(strstr(x->detail, "unsupported: SubFilter ETSI.RFC3161") != NULL, "detail \"%s\"", x->detail);
        safepdf_free_sigs(x);
    }

    /* No verdict: the file does not open strictly -> not verified, with the reason. */
    x = verify("../adversarial/sig-br-trailing-junk.pdf", &der, 1);
    if (x) {
        CHECK(x->state == SAFEPDF_SIGS_NOT_VERIFIED && x->badge == SAFEPDF_SIG_BADGE_NOT_VERIFIED &&
                  x->count == 0 && x->why[0] != 0,
              "trailing junk: not verified (state %d badge %d)", x->state, x->badge);
        CHECK(strncmp(x->detail, "not verified (", 14) == 0, "detail \"%s\"", x->detail);
        CHECK(strcmp(x->badge_text, "signatures not verified") == 0, "badge text \"%s\"", x->badge_text);
        safepdf_free_sigs(x);
    }

    /* No signature field: no badge. */
    x = verify("text/latin.pdf", &der, 1);
    if (x) {
        CHECK(x->state == SAFEPDF_SIGS_VERDICTS && x->badge == SAFEPDF_SIG_BADGE_NONE && x->count == 0 &&
                  x->badge_text[0] == 0,
              "unsigned: no badge (state %d badge %d)", x->state, x->badge);
        safepdf_free_sigs(x);
    }

    /* Anchors beyond the limits: not verified, without asking the worker. */
    size_t many = 1025;
    safepdf_bytes *lots = calloc(many, sizeof *lots);
    for (size_t i = 0; lots && i < many; i++) lots[i] = der;
    x = lots ? verify("sig/p256-sha512-detached.pdf", lots, many) : NULL;
    if (x) {
        CHECK(x->state == SAFEPDF_SIGS_FAILED && x->badge == SAFEPDF_SIG_BADGE_NOT_VERIFIED &&
                  strstr(x->why, "exceed the limits"),
              "too many anchors: failed (%d %d \"%s\")", x->state, x->badge, x->why);
        safepdf_free_sigs(x);
    }
    free(lots);

    /* Bad arguments: no request, no callback. */
    reply r;
    reply_init(&r);
    CHECK(safepdf_doc_verify_sigs(NULL, NULL, 0, sig_now, q, on_sigs, &r) == 0, "NULL doc -> 0");
    safepdf_document *d = open_golden("sig/annotated.pdf", NULL);
    if (d) {
        CHECK(safepdf_doc_verify_sigs(d, NULL, 2, sig_now, q, on_sigs, &r) == 0, "NULL anchors, count 2 -> 0");
        CHECK(safepdf_doc_verify_sigs(d, NULL, 0, sig_now, q, NULL, &r) == 0, "NULL callback -> 0");
        safepdf_doc_release(d);
    }
    CHECK(r.calls == 0, "no callback for a refused call");

    /* Closed with the verification queued behind a stalled render: cancelled, exactly once. */
    safepdf_open_options o = { .test_stall_ms = 5000 };
    d = open_golden("sig/annotated.pdf", &o);
    if (d) {
        reply a, b;
        reply_init(&a);
        reply_init(&b);
        safepdf_doc_render(d, 0, 1, 1, 0, NULL, 0, q, on_image, &a);
        safepdf_doc_verify_sigs(d, &der, 1, sig_now, q, on_sigs, &b);
        usleep(500 * 1000);
        safepdf_doc_release(d);
        CHECK(wait_for(&a, 5000) == 0 && wait_for(&b, 5000) == 0, "callbacks after release");
        CHECK(b.status == SAFEPDF_STATUS_CANCELLED && b.calls == 1 && b.result == NULL,
              "queued verification -> cancelled once (%d, %d calls)", b.status, b.calls);
    } else {
        CHECK(0, "open annotated.pdf with a stall");
    }
    free(pem);
    free(root);
    free(vroot);
}

/* Task 14.22b: the macOS app's anchor folder order and its bounded anchor set (the rules of
   task 14.22a, decided in Lean: Sigs.anchorOrder, Views.Signatures.AnchorSet). */
static void test_anchor_set(void) {
    const char *names[] = { "b.pem", "notes.txt", "a.der", "A.der", "c.CRT", ".pem", "root.der.bak" };
    size_t order[7], count = 99;
    CHECK(safepdf_anchor_names(names, 7, order, &count) == 0 && count == 4 && order[0] == 3 &&
              order[1] == 2 && order[2] == 0 && order[3] == 4,
          "anchor names: A.der a.der b.pem c.CRT (count %zu)", count);
    CHECK(safepdf_anchor_names(NULL, 0, NULL, &count) == 0 && count == 0, "no names");
    CHECK(safepdf_anchor_names(NULL, 2, order, &count) != 0, "NULL names, count 2 -> error");

    size_t rlen = 0;
    char *rp = path_of("sig/root.der");
    uint8_t *root = read_all(rp, &rlen);
    free(rp);
    if (!root) { CHECK(0, "read sig/root.der"); return; }
    char *pem = pem_of(root, rlen);
    size_t plen = strlen(pem);
    char *two = malloc(2 * plen + 1);
    if (!two) { CHECK(0, "malloc"); free(pem); free(root); return; }
    memcpy(two, pem, plen);
    memcpy(two + plen, pem, plen + 1);

    /* DER, a PEM file with two blocks, a file that could not be read. */
    safepdf_anchor_set *s = safepdf_anchor_set_new();
    CHECK(s != NULL, "new anchor set");
    if (s) {
        CHECK(safepdf_anchor_set_add(s, "/d/root.der", root, rlen) == 0, "add DER");
        CHECK(safepdf_anchor_set_add(s, "/d/two.pem", (const uint8_t *)two, 2 * plen) == 0, "add PEM");
        CHECK(safepdf_anchor_set_skip(s, "/d/x.cer", "cannot read") == 0, "skip");
        CHECK(!safepdf_anchor_set_full(s), "not full");
        safepdf_bytes *certs = NULL;
        size_t n = 0;
        CHECK(safepdf_anchor_set_certs(s, &certs, &n) == 0 && n == 3, "three certificates (%zu)", n);
        for (size_t i = 0; certs && i < n; i++)
            CHECK(certs[i].len == rlen && memcmp(certs[i].data, root, rlen) == 0, "certificate %zu is the root", i);
        char *notes = safepdf_anchor_set_notes(s);
        CHECK(notes && strcmp(notes, "/d/x.cer: cannot read") == 0, "notes \"%s\"", notes ? notes : "");
        free(notes);
        safepdf_sig_list *x = n ? verify("sig/p256-sha512-detached.pdf", certs, n) : NULL;
        if (x) {
            CHECK(x->badge == SAFEPDF_SIG_BADGE_VALID, "the set's certificates: valid (%d)", x->badge);
            safepdf_free_sigs(x);
        }
        safepdf_free_anchor_certs(certs, n);
        safepdf_free_anchor_set(s);
    }

    /* Past the limit (1024 certificates): the first ones are kept, a note says so, no further
       file is wanted, and a verification with them is not refused. */
    s = safepdf_anchor_set_new();
    if (s) {
        safepdf_anchor_set_add(s, "/d/0-root.der", root, rlen);
        uint8_t junk = 0x5a;
        size_t added = 1;
        while (!safepdf_anchor_set_full(s) && added < 2000) {
            safepdf_anchor_set_add(s, "/d/junk.der", &junk, 1);
            added++;
        }
        CHECK(safepdf_anchor_set_full(s) && added == 1025, "full after 1025 files (%zu)", added);
        safepdf_bytes *certs = NULL;
        size_t n = 0;
        CHECK(safepdf_anchor_set_certs(s, &certs, &n) == 0 && n == 1024, "1024 kept (%zu)", n);
        CHECK(n && certs[0].len == rlen, "the first file's certificate is kept");
        char *notes = safepdf_anchor_set_notes(s);
        CHECK(notes && strstr(notes, "/d/junk.der: over the anchor limit (1024 certificates"),
              "limit note \"%s\"", notes ? notes : "");
        free(notes);
        safepdf_sig_list *x = n ? verify("sig/p256-sha512-detached.pdf", certs, n) : NULL;
        if (x) {
            CHECK(x->state == SAFEPDF_SIGS_VERDICTS && x->badge == SAFEPDF_SIG_BADGE_VALID,
                  "1024 anchors, the root first: valid, not refused (%d %d \"%s\")", x->state, x->badge,
                  x->why);
            safepdf_free_sigs(x);
        }
        safepdf_free_anchor_certs(certs, n);
        safepdf_free_anchor_set(s);
    }
    char *none = safepdf_anchor_set_notes(NULL);
    CHECK(safepdf_anchor_set_add(NULL, "x", root, rlen) != 0 && !safepdf_anchor_set_full(NULL) && none == NULL,
          "NULL set -> error");
    free(none);
    safepdf_free_anchor_set(NULL);
    safepdf_free_anchor_certs(NULL, 0);
    free(two);
    free(pem);
    free(root);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s WORKER GOLDEN_DIR\n", argv[0]);
        return 2;
    }
    worker = argv[1];
    golden = argv[2];
    if (safepdf_init() != 0) { fprintf(stderr, "init failed\n"); return 1; }
    safepdf_set_worker_path(worker);
    q = dispatch_queue_create("org.safe-pdf.core-test", DISPATCH_QUEUE_SERIAL);
    double t0 = now_ms();
    test_render_equal();
    test_geom();
    test_text();
    test_nav();
    test_open_settings();
    test_cancel();
    test_release_pending();
    test_deadline();
    test_stalled_open();
    test_partial();
    test_chain();
    test_errors();
    test_sidebar();
    test_sigs();
    test_anchor_set();
    printf("core_test: %d checks, %d failures (%.0f ms)\n", checks, failures, now_ms() - t0);
    return failures ? 1 : 0;
}
