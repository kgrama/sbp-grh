/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Matrices times many vectors: SBP_WIDE_MAX of them side by side for SBP4,
   SBP_TILE at a time for SBP8. */
#include <stdlib.h>
#include <string.h>

#include "sbp_pass.h"
#include "sbp_util.h"

/* ---- packs ---- */

static void drop_packs(sbp_batch *b) {
    for (int k = 0; b->by && k < (b->room + SBP_WIDE_MAX - 1) / SBP_WIDE_MAX; k++) { free(b->by[k].far); free(b->by[k].top); }
    free(b->by);
    b->by = NULL;
}

#if defined(__AVX2__)
/* Room in packs for b's operands of up to cols entries. */
static int open_packs(sbp_batch *b, int cols) {
    size_t n = (size_t)(b->room + SBP_WIDE_MAX - 1) / SBP_WIDE_MAX, nblk = (size_t)(cols + SBP_BLK_MAX - 1) / SBP_BLK_MAX;
    int bad = !(b->by = sbp_grab(n, sizeof *b->by));
    for (size_t k = 0; k < n && !bad; k++) {
        b->by[k].far = sbp_grab(nblk * SBP_BLK_MAX * SBP_WIDE_MAX, sizeof(int16_t));
        b->by[k].top = sbp_grab(nblk * (SBP_BLK_MAX / SBP_BLK) * SBP_WIDE_MAX, sizeof(int32_t));
        bad = !b->by[k].far || !b->by[k].top;
    }
    return bad ? -1 : 0;
}

/* The packs for n operands of m. A last pack of four or more is filled up with
   zeros, in a pack of SBP_WIDE where they fit one. */
static void use_packs(sbp_batch *b, const sbp_mat *m, int n) {
    b->n = n;
    b->packs = b->packed = 0;
    if (m->bits != 4) return;
    int full = n / SBP_WIDE_MAX, rest = n % SBP_WIDE_MAX, last = rest < 4 ? 0 : rest > SBP_WIDE ? SBP_WIDE_MAX : SBP_WIDE;
    b->packs = full + (last > 0);
    b->packed = full * SBP_WIDE_MAX + last;
    for (int k = 0; k < b->packs; k++) { b->by[k].nblk = m->nblk; b->by[k].wide = k < full ? SBP_WIDE_MAX : last; }
}

void sbp_batch_put(sbp_batch *b, int i, int j) {
    if (i >= b->packed) return;
    const sbp_wide *to = &b->by[i / SBP_WIDE_MAX];
    int at = i % SBP_WIDE_MAX, blk = b->x[0].blk, w = to->wide;
    const int16_t *far = i < b->n ? b->x[i].far + (size_t)j * blk : NULL;
    int16_t *y = to->far + (size_t)j * blk * w + at;
    for (int c = 0; c < blk; c++) y[c * w] = far ? far[c] : 0;
    to->top[j * w + at] = far ? b->x[i].top[j] : SBP_EMPTY;
}

/* One row with the operands of pack k. */
static void row_pack(const sbp_batch *b, const sbp_row4 *row, int k, const sbp_rows8 *r) {
    int first = k * SBP_WIDE_MAX, wide = b->by[k].wide, n = b->n - first < wide ? b->n - first : wide, lane = row->row % SBP_LANES;
    sbp_pos w[SBP_WIDE_MAX] = {{0}}, *y = r->y + first * r->step + lane;
    for (int i = 0; i < n; i++) w[i] = y[i * r->step];
    sbp_row_wide(row, &b->by[k], w);
    for (int i = 0; i < n; i++) y[i * r->step] = w[i];
}

/* The packs of an SBP4 matrix; returns how many operands they held. */
static int times_packs(const sbp_batch *b, const sbp_rows8 *r, sbp_head *head) {
    int from = r->g * SBP_LANES, lanes = r->m->rows - from < SBP_LANES ? r->m->rows - from : SBP_LANES;
    if (r->m->bits != 4 || !b->packs) return 0;
    sbp_heads(r->m, (size_t)r->g, head);
    for (int k = 0; k < b->packs * lanes; k++) row_pack(b, &(sbp_row4){r->m, head, from + k % lanes}, k / lanes, r);
    return b->n < b->packed ? b->n : b->packed;
}
#else
static int open_packs(sbp_batch *b, int cols) { (void)b; (void)cols; return 0; }
static void use_packs(sbp_batch *b, const sbp_mat *m, int n) { (void)m; b->n = n; b->packs = b->packed = 0; }
void sbp_batch_put(sbp_batch *b, int i, int j) { (void)b; (void)i; (void)j; }
static int times_packs(const sbp_batch *b, const sbp_rows8 *r, sbp_head *head) { (void)b; (void)r; (void)head; return 0; }
#endif

/* ---- batches ---- */

int sbp_batch_open(sbp_batch *b, sbp_shape s) {
    *b = (sbp_batch){.x = sbp_grab((size_t)s.rows, sizeof *b->x), .room = s.rows};
    int bad = !b->x, cols = (s.cols + SBP_BLK_MAX - 1) / SBP_BLK_MAX * SBP_BLK_MAX;
    for (int i = 0; i < s.rows && !bad; i++) bad = sbp_vec_alloc(&b->x[i], cols);
    if (!bad) bad = open_packs(b, cols);
    if (bad) sbp_batch_close(b);
    return bad ? -1 : 0;
}

void sbp_batch_close(sbp_batch *b) {
    for (int i = 0; b->x && i < b->room; i++) sbp_vec_free(&b->x[i]);
    free(b->x);
    drop_packs(b);
    *b = (sbp_batch){0};
}

void sbp_batch_start(sbp_batch *b, const sbp_mat *m, int n) {
    for (int i = 0; i < n; i++) { b->x[i].n = m->cols; b->x[i].blk = m->blk; b->x[i].nblk = m->nblk; }
    use_packs(b, m, n);
}

void sbp_batch_times(const sbp_batch *b, const sbp_rows8 *r, sbp_head *head) {
    int from = r->g * SBP_LANES, lanes = r->m->rows - from < SBP_LANES ? r->m->rows - from : SBP_LANES;
    for (int i = times_packs(b, r, head), n; i < b->n; i += n) {
        sbp_pos w[SBP_TILE * SBP_LANES] = {{0}};
        sbp_product p = {r->m, &b->x[i], r->sum};
        n = b->n - i < SBP_TILE ? 1 : SBP_TILE;
        for (int t = 0; t < n; t++) memcpy(w + t * SBP_LANES, r->y + (i + t) * r->step, (size_t)lanes * sizeof *w);
        if (n > 1) sbp_group_tile(&p, (size_t)r->g, w);
        else sbp_group_times(&p, (size_t)r->g, w);
        for (int t = 0; t < n; t++) memcpy(r->y + (i + t) * r->step, w + t * SBP_LANES, (size_t)lanes * sizeof *w);
    }
}

int sbp_gemm(const sbp_many *p, sbp_pos *out) {
    const sbp_mat *m = p->m;
    sbp_batch b = {.x = (sbp_vec *)p->x, .room = p->n};
    int bad = m->bits == 4 && open_packs(&b, m->cols);
    if (!bad) use_packs(&b, m, p->n);
#pragma omp parallel if (!bad) reduction(| : bad)
    {
        sbp_head *head = bad ? NULL : sbp_grab((size_t)m->nblk, sizeof *head);
        bad |= !head;
#pragma omp for schedule(static)
        for (int i = 0; i < b.packed; i++)
            for (int j = 0; j < m->nblk; j++) sbp_batch_put(&b, i, j);
#pragma omp for schedule(static)
        for (int g = 0; g < m->groups; g++)
            if (head) sbp_batch_times(&b, &(sbp_rows8){m, p->sum, g, out + (size_t)g * SBP_LANES, (size_t)m->rows}, head);
        free(head);
    }
    drop_packs(&b);
    return bad ? -1 : 0;
}
