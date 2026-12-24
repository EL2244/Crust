/* The field routines under library.h, with the prefixes fastp384 and fastp521.  Each exists in C (_portable) and in assembly (_x86, _a64); on x86-64 the last
 * reductions and the zero test exist in C only.
 *
 * An element is 6 or 9 limbs of 64 bits, least significant first, a plain residue.
 *   P-384  limb i has weight 2^(64 i).  Tight: below p.  Loose: any six words.
 *   P-521  limb i has weight 2^(58 i).  Magnitude m <= 63: limb i is at most m (2^58 + 2^16), limb 8 at most
 *          m (2^57 + 2^16).  Tight: magnitude 1.  Loose: magnitude 8.
 * "Words" are the binary number in little-endian 64-bit words; on P-384 a tight element is its words.  A mask is 0 or all
 * ones.  A result overlaps no argument, but may be the very same array where the contract says "in place".
 * Nothing here clears registers or stack: that is the work of guard.c. */
#ifndef ROUTINES_H
#define ROUTINES_H
#include <stdint.h>
#define HIDDEN __attribute__((visibility("hidden")))

/* r = a b; a, b loose, r tight. */
HIDDEN void fastp384_fe_mul_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp384_fe_mul_x86(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp384_fe_mul_a64(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp521_fe_mul_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);
HIDDEN void fastp521_fe_mul_x86(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);
HIDDEN void fastp521_fe_mul_a64(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);

/* r = a^2; a loose, r tight. */
HIDDEN void fastp384_fe_sqr_portable(uint64_t r[6], const uint64_t a[6]);
HIDDEN void fastp384_fe_sqr_x86(uint64_t r[6], const uint64_t a[6]);
HIDDEN void fastp384_fe_sqr_a64(uint64_t r[6], const uint64_t a[6]);
HIDDEN void fastp521_fe_sqr_portable(uint64_t r[9], const uint64_t a[9]);
HIDDEN void fastp521_fe_sqr_x86(uint64_t r[9], const uint64_t a[9]);
HIDDEN void fastp521_fe_sqr_a64(uint64_t r[9], const uint64_t a[9]);

/* r = a + b.  P-384: all tight.  P-521: magnitudes add, to at most 63.  In place. */
HIDDEN void fastp384_fe_add_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp384_fe_add_x86(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp384_fe_add_a64(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp521_fe_add_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);
HIDDEN void fastp521_fe_add_x86(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);
HIDDEN void fastp521_fe_add_a64(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);

/* r = a - b.  P-384: all tight.  P-521: b tight, and r has the magnitude of a plus 2, at most 63.  In place. */
HIDDEN void fastp384_fe_sub_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp384_fe_sub_x86(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp384_fe_sub_a64(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]);
HIDDEN void fastp521_fe_sub_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);
HIDDEN void fastp521_fe_sub_x86(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);
HIDDEN void fastp521_fe_sub_a64(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]);

/* r = a; a loose, r tight.  In place. */
HIDDEN void fastp384_fe_tighten_portable(uint64_t r[6], const uint64_t a[6]);
HIDDEN void fastp384_fe_tighten_a64(uint64_t r[6], const uint64_t a[6]);
HIDDEN void fastp521_fe_tighten_portable(uint64_t r[9], const uint64_t a[9]);
HIDDEN void fastp521_fe_tighten_a64(uint64_t r[9], const uint64_t a[9]);

/* w = a mod p in words; a loose.  In place. */
HIDDEN void fastp521_fe_to_words_portable(uint64_t w[9], const uint64_t a[9]);
HIDDEN void fastp521_fe_to_words_a64(uint64_t w[9], const uint64_t a[9]);
#define fastp384_fe_to_words_portable fastp384_fe_tighten_portable
#define fastp384_fe_to_words_a64 fastp384_fe_tighten_a64

/* P-384: r = w.  P-521: r = w mod 2^521, tight.  In place. */
HIDDEN void fastp384_fe_from_words_portable(uint64_t r[6], const uint64_t w[6]);
HIDDEN void fastp384_fe_from_words_x86(uint64_t r[6], const uint64_t w[6]);
HIDDEN void fastp384_fe_from_words_a64(uint64_t r[6], const uint64_t w[6]);
HIDDEN void fastp521_fe_from_words_portable(uint64_t r[9], const uint64_t w[9]);
HIDDEN void fastp521_fe_from_words_x86(uint64_t r[9], const uint64_t w[9]);
HIDDEN void fastp521_fe_from_words_a64(uint64_t r[9], const uint64_t w[9]);

/* The mask of a = 0 mod p; a loose. */
HIDDEN uint64_t fastp384_fe_is_zero_portable(const uint64_t a[6]);
HIDDEN uint64_t fastp384_fe_is_zero_a64(const uint64_t a[6]);
HIDDEN uint64_t fastp521_fe_is_zero_portable(const uint64_t a[9]);
HIDDEN uint64_t fastp521_fe_is_zero_a64(const uint64_t a[9]);

/* w = the big-endian number b. */
HIDDEN void fastp384_words_from_bytes_portable(uint64_t w[6], const uint8_t b[48]);
HIDDEN void fastp384_words_from_bytes_x86(uint64_t w[6], const uint8_t b[48]);
HIDDEN void fastp384_words_from_bytes_a64(uint64_t w[6], const uint8_t b[48]);
HIDDEN void fastp521_words_from_bytes_portable(uint64_t w[9], const uint8_t b[66]);
HIDDEN void fastp521_words_from_bytes_x86(uint64_t w[9], const uint8_t b[66]);
HIDDEN void fastp521_words_from_bytes_a64(uint64_t w[9], const uint8_t b[66]);

/* b = w in big-endian bytes where the mask is set, else zeros; w fits the length of b. */
HIDDEN void fastp384_words_to_bytes_portable(uint8_t b[48], const uint64_t w[6], uint64_t mask);
HIDDEN void fastp384_words_to_bytes_x86(uint8_t b[48], const uint64_t w[6], uint64_t mask);
HIDDEN void fastp384_words_to_bytes_a64(uint8_t b[48], const uint64_t w[6], uint64_t mask);
HIDDEN void fastp521_words_to_bytes_portable(uint8_t b[66], const uint64_t w[9], uint64_t mask);
HIDDEN void fastp521_words_to_bytes_x86(uint8_t b[66], const uint64_t w[9], uint64_t mask);
HIDDEN void fastp521_words_to_bytes_a64(uint8_t b[66], const uint64_t w[9], uint64_t mask);
#endif
