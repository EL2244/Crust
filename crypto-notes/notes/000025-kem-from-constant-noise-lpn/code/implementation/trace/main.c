// Holds the running hashes that hook.py updates, and prints them.
// memcpy, memmove and memset are replaced by versions that report their addresses and lengths.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t jump_hash, jump_count, address_hash, address_count;
void run_case(uint64_t number);

void trace_begin(void) { jump_hash = jump_count = address_hash = address_count = 0; }

void trace_end(const char *name) {
  printf("%s %lu jumps %016lx, %lu addresses %016lx\n", name, jump_count, jump_hash, address_count,
         address_hash);
}

static void record(uint64_t x) {
  address_hash = (address_hash ^ x) * 0x9e3779b97f4a7c15u;
  address_hash ^= address_hash >> 29;
  address_count++;
}

void *memmove(void *to, const void *from, size_t n) {
  volatile char *a = to;
  const char *b = from;
  record((uint64_t)to), record((uint64_t)from), record(n);
  if (a < b)
    for (size_t i = 0; i < n; i++) a[i] = b[i];
  else
    while (n--) a[n] = b[n];
  return to;
}

void *memcpy(void *to, const void *from, size_t n) { return memmove(to, from, n); }

void *memset(void *to, int value, size_t n) {
  volatile char *a = to;
  record((uint64_t)to), record(n);
  while (n--) a[n] = value;
  return to;
}

int main(int argc, char **argv) {
  if (argc != 2) return 1;
  run_case(atoi(argv[1]));
}
