/* The Merkle table and the chain tree (section 1 of ../README.md), at 2^20 slots.
 * H is SHA-256. Labels and integers are four big-endian bytes, and only the message varies in length.
 *   salt    = H(SALT, seed), first 16 bytes           leaf   = H(LEAF, salt, c, x)
 *   x(c, L) = H(SECRET, seed, c), 16 bytes in a table  parent = H(NODE, left, right)
 *   x(c, j-1) = H(STEP, x(c, j))                       output = H(OUTPUT, pk, c, j, x, length, message)
 * The length has eight bytes. Without it, one output would give others by length extension.
 * A table's public key is (salt, root). A seed must serve only one key.
 * Functions that return int give 1 for success and 0 for rejection. */
#include "sha256.h"
enum { SALT = 1, SECRET, STEP, LEAF, NODE, OUTPUT };
enum { SLOTS = 1 << 20, TABLE_PK = 48, TABLE_PROOF = 16 + 20 * 32, CHAIN_PK = 32, CHAIN_PROOF = 32 + 10 * 32 };

static node secret(const node *seed, u32 c) {
    u32 w[16] = {SECRET};
    memcpy(w + 1, seed, 32), w[9] = c;
    return hash(w, 10);
}
static void secret16(node16 *x, const node *seed, u32 c) {
    vec w[16];
    w[0] = ALL(SECRET), spread(w + 1, seed->w, 8), w[9] = c + LANE;
    hash16(x, w, 10);
}
OUTLINE void step(node *out, const node *x) {
    u32 w[16] = {STEP, x->w[0], x->w[1], x->w[2], x->w[3], x->w[4], x->w[5], x->w[6], x->w[7], 1u << 31, [15] = 288};
    *out = IV;
    compress(out->w, w);
}
OUTLINE void step16(node16 *x) {
    vec w[16] = {ALL(STEP), x->w[0], x->w[1], x->w[2], x->w[3], x->w[4], x->w[5], x->w[6], x->w[7], ALL(1u << 31), [15] = ALL(288)};
    spread(x->w, IV.w, 8);
    compress16(x->w, w);
}
static node parent(const node *l, const node *r) {
    u32 w[32] = {NODE};
    memcpy(w + 1, l, 32), memcpy(w + 9, r, 32);
    return hash(w, 17);
}
static void parent16(node16 *out, const node16 *l, const node16 *r) {
    vec w[32];
    w[0] = ALL(NODE);
    FOR(i, 8) w[1 + i] = l->w[i], w[9 + i] = r->w[i];
    hash16(out, w, 17);
}

/* Reduce 2^h leaves in place to their root. If tree is given, it receives every node, with the root at 1
 * and the children of i at 2i and 2i + 1. If path is given, it receives the siblings of leaf c. */
static node reduce(node16 *v, u32 h, node *tree, u32 c, u8 *path) {
    for (u32 n = 1u << h;; n /= 2, c /= 2) {
        if (tree) FOR(i, n) tree[n + i] = get_lane(v + i / 16, i % 16);
        if (n == 1) return get_lane(v, 0);
        if (path) { node s = get_lane(v + c / 16, (c ^ 1) % 16); store(path, s.w, 8), path += 32; }
        FOR(b, (n + 31) / 32) {
            node16 l, r, *lo = v + 2 * b, *hi = lo + (n > 16);
            FOR(i, 8) {
                l.w[i] = __builtin_shufflevector(lo->w[i], hi->w[i], 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
                r.w[i] = __builtin_shufflevector(lo->w[i], hi->w[i], 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31);
            }
            parent16(v + b, &l, &r);
        }
    }
}
static void copy_path(u8 *path, const node *tree, u32 h, u32 c) {
    for (u32 i = (1u << h) + c; i > 1; i /= 2, path += 32) store(path, tree[i ^ 1].w, 8);
}
static int climbs_to(const node *root, node x, u32 h, u32 c, const u8 *path) {
    FOR(i, h) {
        node s;
        load(s.w, path + 32 * i, 8);
        x = c >> i & 1 ? parent(&s, &x) : parent(&x, &s);
    }
    return equal(&x, root);
}

/* ---- The Merkle table. The key caches the top ten levels, and a proof rebuilds one subtree of 1,024 leaves. */
typedef struct { node seed, top[2048]; } table_key; /* top[0] holds the salt. */

static node table_subtree(const table_key *k, u32 slot, u8 *path) {
    node16 v[64], x;
    FOR(b, 64) {
        u32 c = (slot & ~1023u) + 16 * b;
        vec w[16];
        secret16(&x, &k->seed, c);
        w[0] = ALL(LEAF), spread(w + 1, k->top[0].w, 4), w[5] = c + LANE;
        FOR(i, 4) w[6 + i] = x.w[i];
        hash16(v + b, w, 10);
    }
    return reduce(v, 10, NULL, slot % 1024, path);
}
static void table_output(u8 y[32], const u32 salt[4], const node *root, u32 slot, const u32 x[4], const u8 *m, size_t len) {
    u32 w[21] = {OUTPUT, [13] = slot, 1, [19] = (u64)len >> 32, len};
    memcpy(w + 1, salt, 16), memcpy(w + 5, root, 32), memcpy(w + 15, x, 16);
    node out = hash_message(w, 21, m, len);
    store(y, out.w, 8);
}
static void table_keygen(table_key *k, u8 pk[TABLE_PK], const u8 seed[32]) {
    node16 v[64];
    u32 w[16] = {SALT};
    load(k->seed.w, seed, 8), load(w + 1, seed, 8);
    k->top[0] = hash(w, 9);
    FOR(i, 1024) { node r = table_subtree(k, 1024 * i, NULL); set_lane(v + i / 16, i % 16, &r); }
    reduce(v, 10, k->top, 0, NULL);
    store(pk, k->top[0].w, 4), store(pk + 16, k->top[1].w, 8);
}
/* With proof == NULL this only evaluates. */
static int table_prove(u8 y[32], u8 *proof, const table_key *k, u32 slot, const u8 *m, size_t len) {
    if (slot >= SLOTS) return 0;
    node x = secret(&k->seed, slot);
    table_output(y, k->top[0].w, k->top + 1, slot, x.w, m, len);
    if (proof) {
        store(proof, x.w, 4);
        table_subtree(k, slot, proof + 16);
        copy_path(proof + 16 + 320, k->top, 10, slot / 1024);
    }
    return 1;
}
static int table_verify(u8 y[32], const u8 pk[TABLE_PK], u32 slot, const u8 *m, size_t len, const u8 *proof, size_t proof_len) {
    if (slot >= SLOTS || proof_len != TABLE_PROOF) return 0;
    node root;
    u32 w[16] = {LEAF, [5] = slot};
    load(w + 1, pk, 4), load(root.w, pk + 16, 8), load(w + 6, proof, 4);
    if (!climbs_to(&root, hash(w, 10), 20, slot, proof + 16)) return 0;
    table_output(y, w + 1, &root, slot, w + 6, m, len);
    return 1;
}

/* ---- The chain tree: 1,024 chains of 1,024. The key caches the tree and, if asked, the current chain. */
static node build_chain_tree(node *tree, const node *seed, u32 h, u32 length) { /* h <= 10 */
    node16 v[64];
    FOR(b, ((1u << h) + 15) / 16) {
        secret16(v + b, seed, 16 * b);
        FOR(j, length) step16(v + b);
    }
    return reduce(v, h, tree, 0, NULL);
}
static void fill_chain(node *x, const node *seed, u32 c, u32 length) { /* x[j - 1] = x(c, j) */
    x[length - 1] = secret(seed, c);
    for (u32 j = length - 1; j; j--) step(x + j - 1, x + j);
}

/* CONSECUTIVE serves slots in order. INTERLEAVED allows any order within 1,024 slots, and caches no chain.
 * The protocol fixes the layout: an owner who could choose it would have two outputs for a slot. */
typedef enum { CONSECUTIVE, INTERLEAVED } layout;
typedef struct { node seed, tree[2048], chain[1024]; u32 loaded; } chain_key;

static void position(layout l, u32 slot, u32 *c, u32 *j) {
    *c = l == CONSECUTIVE ? slot / 1024 : slot % 1024;
    *j = 1 + (l == CONSECUTIVE ? slot % 1024 : slot / 1024);
}
static void chain_output(u8 y[32], const node *root, u32 c, u32 j, const node *x, const u8 *m, size_t len) {
    u32 w[21] = {OUTPUT, [9] = c, j, [19] = (u64)len >> 32, len};
    memcpy(w + 1, root, 32), memcpy(w + 11, x, 32);
    node out = hash_message(w, 21, m, len);
    store(y, out.w, 8);
}
static void chain_keygen(chain_key *k, u8 pk[CHAIN_PK], const u8 seed[32]) {
    load(k->seed.w, seed, 8);
    build_chain_tree(k->tree, &k->seed, 10, 1024);
    k->loaded = -1;
    store(pk, k->tree[1].w, 8);
}
static int chain_prove(u8 y[32], u8 *proof, chain_key *k, layout l, u32 slot, const u8 *m, size_t len) {
    if (slot >= SLOTS) return 0;
    u32 c, j;
    node x;
    position(l, slot, &c, &j);
    if (l == CONSECUTIVE) {
        if (k->loaded != c) fill_chain(k->chain, &k->seed, k->loaded = c, 1024);
        x = k->chain[j - 1];
    } else {
        x = secret(&k->seed, c);
        FOR(i, 1024 - j) step(&x, &x);
    }
    chain_output(y, k->tree + 1, c, j, &x, m, len);
    if (proof) store(proof, x.w, 8), copy_path(proof + 32, k->tree, 10, c);
    return 1;
}
static int chain_verify(u8 y[32], const u8 pk[CHAIN_PK], layout l, u32 slot, const u8 *m, size_t len, const u8 *proof, size_t proof_len) {
    if (slot >= SLOTS || proof_len != CHAIN_PROOF) return 0;
    u32 c, j;
    node root, x;
    position(l, slot, &c, &j);
    load(root.w, pk, 8), load(x.w, proof, 8);
    node head = x;
    FOR(i, j) step(&head, &head);
    if (!climbs_to(&root, head, 10, c, proof + 32)) return 0;
    chain_output(y, &root, c, j, &x, m, len);
    return 1;
}
