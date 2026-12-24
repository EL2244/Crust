/* ShannonKEM's part of a test vector, from that scheme's second implementation. check.py compiles and runs it:

       shannonkem parameters.txt ID HEDGING-KEY SIX-ENTROPY-INPUTS

   It prints the master seed, the key hash, the public key, two ciphertexts each followed by its key, and the outputs of
   decapsulation after one byte of the first ciphertext is flipped. */
#include "kem.c"

static u8 hedge[48];
static void print(const u8 *s, int n) { hex("", s, n), puts(""); }
/* Turns two entropy inputs into coins, in place. */
static void coins(u8 *inputs, u8 d, const u8 *info, int n) {
  u8 head[65] = {d};
  memcpy(head + 1, info, n);
  FOR (j, 2) X(10, inputs + 88 * j + 40, 48, head, 1 + n, hedge, 48, inputs + 88 * j + 40, 48);
}

int main(int n, char **v) {
  static Key K;
  u8 inputs[3][176], seed[48], sm[96], key[64], *ct[2];
  v8 zero[25] = {0};
  if (n != 5 || strlen(v[3]) != 2 * sizeof hedge || strlen(v[4]) != 2 * sizeof inputs) die("usage");
  perm(zero); /* fills the round constants */
  parameters = v[1];
  set(strtol(v[2], 0, 16));
  unhex(v[3], hedge);
  unhex(v[4], (u8 *)inputs);
  FOR (a, 2) ct[a] = mem(ctlen);

  coins(inputs[0], 25, &L, 1);
  X(25, seed, 48, &L, 1, inputs[0], 176, 0, 0);
  X(21, K.az, 120, &L, 1, seed, 48, 0, 0);
  if (!keygen(&K, ct[0])) die("key generation fails");
  print(seed, 48), print(K.name, 64), print(K.pk, pklen);
  FOR (a, 2) {
    coins(inputs[1 + a], 22, K.name, 64);
    X(22, sm, 32 + mb, K.name, 64, inputs[1 + a], 176, 0, 0);
    if (!trip(&K, sm, ct[a], key)) die("an honest ciphertext is rejected");
    print(ct[a], ctlen), print(key, klen);
  }
  int at[6] = {0, 15, 16, 40, 200, ctlen - 1};
  FOR (j, 6) {
    ct[0][at[j]] ^= 1;
    if (decaps(&K, ct[0], key, 0) & 1) die("a changed ciphertext is accepted");
    print(key, klen);
    ct[0][at[j]] ^= 1;
  }
}
