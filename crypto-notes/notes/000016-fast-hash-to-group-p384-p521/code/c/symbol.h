/* The Legendre symbol modulo the primes of P-384 and P-521, in constant time.
 *
 * Numbers are little-endian 64-bit words, 6 for P-384 and 9 for P-521, with x < p. A symbol is returned
 * as a mask: all ones if x is a square modulo p (0 is one), zero if it is not. */
#ifndef SYMBOL_H
#define SYMBOL_H
#include <stdint.h>

uint64_t p384_is_square(const uint64_t *x);
uint64_t p521_is_square(const uint64_t *x);

/* Two symbols in one run. */
void p384_is_square2(uint64_t out[2], const uint64_t *x, const uint64_t *y);
void p521_is_square2(uint64_t out[2], const uint64_t *x, const uint64_t *y);

/* The symbol of x, and inv = 1/x in [0, p), or 0 for 0. inv may be x. */
uint64_t p384_invert_is_square(uint64_t *inv, const uint64_t *x);
uint64_t p521_invert_is_square(uint64_t *inv, const uint64_t *x);

#endif
