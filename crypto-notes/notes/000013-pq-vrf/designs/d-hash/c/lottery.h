/* The spend-on-win lottery (section 3 of ../README.md), at 2^20 slots. It uses no floating point.
 * A fraction is the position's output on (account, 12 zero bytes, which, epoch, beacon), read as a big-endian
 * integer over 2^256. Account and beacon have 32 bytes, and which is 0 for a gap and 1 for a value.
 * The zeros end the second block, so a further draw at one position costs one compression. */
#include "trees.h"
enum { MAX_M = 1498, MAX_LENGTH = 3072, MAX_H = 4 };
typedef struct { u32 num, den; } ratio;
/* Registered before the beacons. window and epoch count slots, and there are 2^h chains of consecutive windows. */
typedef struct { u32 window, m, epoch, h; ratio cap; } terms;

static u32 windows_per_chain(const terms *t) { return SLOTS / t->window >> t->h; }
static u32 chain_length(const terms *t) { return windows_per_chain(t) * t->m; }
static u32 ticket_bytes(const terms *t) { return 32 + 32 * t->h; }
static int terms_valid(const terms *t) {
    return t->window && t->epoch && SLOTS % t->window == 0 && t->window % t->epoch == 0 && t->h <= MAX_H && t->m <= MAX_M &&
           chain_length(t) && chain_length(t) <= MAX_LENGTH && t->cap.num && t->cap.num < t->cap.den;
}
/* The slot's window has positions base + 1 to base + m of chain c. */
static void locate(const terms *t, u32 slot, u32 *c, u32 *base) {
    u32 w = slot / t->window, n = windows_per_chain(t);
    *c = w / n, *base = w % n * t->m;
}

/* ---- Gaps. floor(ln u / ln(1 - p)) is the largest g with u < (1 - p)^g, apart from rounding.
 * Find g bit by bit from the top, with 256-bit products rounded down. */
typedef struct { u64 l[4]; } fixed; /* Least significant limb first. */
typedef struct { fixed q[21]; int top; } powers; /* q[k] = (1 - p)^(2^k), and 2^top is the epoch. */

INLINE fixed to_fixed(const node *x) { fixed u; FOR(i, 4) u.l[3 - i] = (u64)x->w[2 * i] << 32 | x->w[2 * i + 1]; return u; }
INLINE fixed multiply(const fixed *a, const fixed *b) {
    u64 r[8] = {0};
    FOR(i, 4) {
        u128 c = 0;
        FOR(j, 4) c += (u128)a->l[i] * b->l[j] + r[i + j], r[i + j] = c, c >>= 64;
        r[i + 4] = c;
    }
    return (fixed){{r[4], r[5], r[6], r[7]}};
}
static void make_powers(powers *p, const terms *t) {
    u128 r = t->cap.den - t->cap.num;
    FOR(i, 4) r <<= 64, p->q[0].l[3 - i] = r / t->cap.den, r %= t->cap.den;
    p->top = __builtin_ctz(t->epoch);
    FOR(k, p->top) p->q[k + 1] = multiply(p->q + k, p->q + k);
}
/* The definition, with no branch on u. Any result of 2^top or more just means that the gap leaves the epoch. */
static u32 gap_exact(const powers *p, const node *draw) {
    fixed u = to_fixed(draw), a = {0};
    u64 one = -1ull; /* While this mask is set, a stands for 1. */
    u32 g = 0;
    for (int k = p->top; k >= 0; k--) {
        fixed t = multiply(&a, p->q + k);
        u64 below = 0;
        FOR(i, 4) t.l[i] |= one & p->q[k].l[i];
        FOR(i, 4) below = ((u128)u.l[i] - t.l[i] - (below & 1)) >> 64;
        __asm__("" : "+r"(below)); /* Keeps the compiler from turning the mask into a branch. */
        FOR(i, 4) a.l[i] ^= below & (a.l[i] ^ t.l[i]);
        g |= (below & 1) << k, one &= ~below;
    }
    return g;
}
/* The same function for public draws. Each step on the top limbs falls short by less than 2 more units,
 * so by under 64 in all. A comparison that is closer than this goes to the definition. */
static u32 gap_public(const powers *p, const node *draw) {
#ifdef NO_SHORTCUT
    return gap_exact(p, draw);
#endif
    u64 u = (u64)draw->w[0] << 32 | draw->w[1], a = -1ull;
    u32 g = 0;
    for (int k = p->top; k >= 0; k--) {
        u64 t = (u128)a * p->q[k].l[3] >> 64, below = -(u64)(u < t);
        if (u - t < 64) return gap_exact(p, draw);
        a ^= below & (a ^ t), g = 2 * g - below;
    }
    return g;
}
static int rate_valid(const terms *t, ratio rate) { return rate.den && (u64)rate.num * t->cap.den <= (u64)t->cap.num * rate.den; }
/* Whether cap * fraction < rate, exactly. */
static int wins(const terms *t, const node *fraction, ratio rate) {
    fixed v = to_fixed(fraction);
    u128 c = 0;
    FOR(i, 4) c = (c + (u128)v.l[i] * ((u64)t->cap.num * rate.den)) >> 64;
    return (u64)c < (u64)rate.num * t->cap.den;
}

/* ---- Draws. */
static node midstate(const node *root, u32 c, u32 j, const node *x, const u8 account[32]) {
    u32 w[32] = {OUTPUT, [9] = c, j, [20] = 84};
    node s = IV;
    memcpy(w + 1, root, 32), memcpy(w + 11, x, 32), load(w + 21, account, 8);
    block(&s, w), block(&s, w + 16);
    return s;
}
static node draw(node s, u32 which, u32 epoch, const u8 *beacons) {
    u32 w[16] = {which, epoch, [10] = 1u << 31, [15] = 8 * 168};
    load(w + 2, beacons + 32 * epoch, 8);
    block(&s, w);
    return s;
}
/* Gap draws for n <= 16 positions from j, whose secrets run backwards from x, in one epoch. */
static void draw_positions(node16 *out, const node *root, u32 c, u32 j, const node *x, u32 n, const u8 account[32], u32 epoch, const u8 *beacons) {
    u32 s[42] = {OUTPUT, [9] = c, j, [20] = 84, [33] = epoch};
    vec w[48];
    memcpy(s + 1, root, 32), load(s + 21, account, 8), load(s + 34, beacons + 32 * epoch, 8);
    spread(w, s, 42), w[10] += LANE;
    FOR(l, n) FOR(i, 8) w[11 + i][l] = (x - l)->w[i];
    hash16(out, w, 42);
}
/* Gap draws for one position in n <= 16 epochs. */
static void draw_epochs(node16 *out, const node *mid, u32 epoch, u32 n, const u8 *beacons) {
    vec w[16] = {[1] = epoch + LANE, [10] = ALL(1u << 31), [15] = ALL(8 * 168)};
    FOR(l, n) FOR(i, 8) { u32 b; load(&b, beacons + 32 * (epoch + l) + 4 * i, 1); w[2 + i][l] = b; }
    spread(out->w, mid->w, 8);
    block16(out, w);
}

/* ---- The owner. beacons[32e ...] is the beacon of epoch e. */
typedef struct {
    terms t;
    powers p;
    u8 account[32];
    node seed, tree[2 << MAX_H], chain[MAX_LENGTH], mid;
    u32 loaded, slot, spent, have_mid; /* The schedule has reached slot, and spent counts its window's candidates. */
} lottery_key;
typedef struct { u32 slot, c, j; node x, fraction; } candidate;

static int lottery_keygen(lottery_key *k, u8 pk[32], const u8 seed[32], const terms *t, const u8 account[32]) {
    if (!terms_valid(t)) return 0;
    k->t = *t, make_powers(&k->p, t), memcpy(k->account, account, 32), load(k->seed.w, seed, 8);
    k->loaded = k->slot = k->spent = k->have_mid = 0;
    fill_chain(k->chain, &k->seed, 0, chain_length(t));
    if (t->h) build_chain_tree(k->tree, &k->seed, t->h, chain_length(t));
    else step(k->tree + 1, k->chain);
    store(pk, k->tree[1].w, 8);
    return 1;
}
/* Run the schedule to its next candidate. Gives 0 if there is none under the first known beacons. */
static int lottery_next(candidate *out, lottery_key *k, const u8 *beacons, u32 known) {
    const terms *t = &k->t;
    while (k->slot < SLOTS && k->slot / t->epoch < known) {
        u32 c, base, e = k->slot / t->epoch, end = (e + 1) * t->epoch, found = 0;
        locate(t, k->slot, &c, &base);
        if (k->spent < t->m) {
            u32 j = base + k->spent + 1;
            if (k->loaded != c) fill_chain(k->chain, &k->seed, k->loaded = c, chain_length(t));
            if (!k->have_mid) k->mid = midstate(k->tree + 1, c, j, k->chain + j - 1, k->account), k->have_mid = 1;
            node u = draw(k->mid, 0, e, beacons);
            u32 slot = k->slot + gap_exact(&k->p, &u);
            if ((found = slot < end)) {
                *out = (candidate){slot, c, j, k->chain[j - 1], draw(k->mid, 1, e, beacons)};
                end = slot + 1, k->spent++, k->have_mid = 0;
            }
        }
        k->slot = end;
        if (end % t->window == 0) k->spent = k->have_mid = 0;
        if (found) return 1;
    }
    return 0;
}
/* The output y is the second fraction, so the slot's value is cap * y / 2^256. Gives 0 if the candidate loses. */
static int lottery_prove(u8 y[32], u8 *ticket, const lottery_key *k, const candidate *d, ratio rate) {
    if (!rate_valid(&k->t, rate) || !wins(&k->t, &d->fraction, rate)) return 0;
    store(y, d->fraction.w, 8), store(ticket, d->x.w, 8), copy_path(ticket + 32, k->tree, k->t.h, d->c);
    return 1;
}

/* ---- The verifier, which keeps nothing between calls. */
#define MIN(a, b) ((a) < (b) ? (a) : (b))
/* Hash z[0] until it opens, and give its number in the window (1 to m), or 0. z[i] receives its i-th hash. */
static u32 find_position(node *z, const node *root, const terms *t, u32 c, u32 base, const u8 *path) {
    node x = z[0];
    node16 v = {0}, s;
    for (u32 i = 1; i <= base + t->m; i++) {
        step(&x, &x);
        if (i < t->m) z[i] = x;
        if (i <= base) continue;
        u32 n = i - base, l = (n - 1) % 16;
        if (!t->h) { if (equal(&x, root)) return n; continue; }
        set_lane(&v, l, &x); /* Climb from sixteen possible heads at once. */
        if (l < 15 && n < t->m) continue;
        FOR(d, t->h) {
            node sibling;
            load(sibling.w, path + 32 * d, 8), spread(s.w, sibling.w, 8);
            if (c >> d & 1) parent16(&v, &s, &v); else parent16(&v, &v, &s);
        }
        FOR(a, l + 1) { node r = get_lane(&v, a); if (equal(&r, root)) return n - l + a; }
    }
    return 0;
}
/* Reads only the beacons from the start of the slot's window to the slot. They must be authentic. */
static int lottery_verify(u8 y[32], const u8 pk[32], const terms *t, const u8 account[32], const u8 *beacons,
                          u32 slot, ratio rate, const u8 *ticket, size_t len) {
    if (!terms_valid(t) || !rate_valid(t, rate) || slot >= SLOTS || len != ticket_bytes(t)) return 0;
    node root, z[MAX_M];
    node16 v;
    powers p;
    u32 c, base, at = slot - slot % t->window, spent = 0;
    load(root.w, pk, 8), load(z->w, ticket, 8), locate(t, slot, &c, &base);
    u32 n = find_position(z, &root, t, c, base, ticket + 32);
    if (!n) return 0;
    make_powers(&p, t);
    while (spent < n && at <= slot) {
        const node *x = z + n - 1 - spent;
        if (t->epoch > 1) {
            u32 e = at / t->epoch, end = (e + 1) * t->epoch, lanes = MIN(16, n - spent);
            draw_positions(&v, &root, c, base + spent + 1, x, lanes, account, e, beacons);
            for (u32 l = 0; l < lanes && at < end; l++) {
                node u = get_lane(&v, l);
                at += gap_public(&p, &u);
                if (at < end) at++, spent++; else at = end;
            }
        } else {
            node mid = midstate(&root, c, base + spent + 1, x, account);
            for (u32 was = spent; spent == was && at <= slot;) {
                u32 lanes = MIN(16, slot + 1 - at);
                draw_epochs(&v, &mid, at, lanes, beacons);
                for (u32 l = 0; l < lanes && spent == was; l++, at++) {
                    if ((u64)v.w[0][l] + 1 < p.q[0].l[3] >> 32) continue; /* Well below 1 - p. */
                    node u = get_lane(&v, l);
                    spent += !gap_exact(&p, &u);
                }
            }
        }
    }
    if (spent != n || at != slot + 1) return 0;
    node fraction = draw(midstate(&root, c, base + n, z, account), 1, slot / t->epoch, beacons);
    if (!wins(t, &fraction, rate)) return 0;
    store(y, fraction.w, 8);
    return 1;
}
