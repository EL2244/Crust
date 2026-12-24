/* Hash to group for P-384 and P-521 from uniform bytes. */
#ifndef DERIVE_H
#define DERIVE_H
#include <stddef.h>
#include <stdint.h>

/* DERIVE: out is x and y, big-endian.  The input may be secret.  The call sets the processor's modes for secrets, restores
 * them, and clears the registers and the stack that it used, within the limits that note 000002 states for compiled code
 * (code/README.md, Clearing).  It needs 27 KiB of stack.  out may be in. */
void p384_derive(uint8_t out[96], const uint8_t in[96]);
void p521_derive(uint8_t out[132], const uint8_t in[132]);

/* Every map of the note, for tests and measurements.  A map takes 'count' inputs of 'bytes' bytes each and writes
 * their results one after the other:
 *   PROJECTIVE  X, Y, Z (X_ONLY: X, Z) as field elements (field/routines.h), loose; as secret as the input
 *   AFFINE      x and y as above, zeros for the identity */
enum form { PROJECTIVE, X_ONLY, AFFINE };
typedef void map_fn(void *out, const uint8_t *in);
struct map {
  const char *name;
  map_fn *run;
  enum form form;
  size_t bytes, count;
};
extern const struct map p384_maps[], p521_maps[]; /* up to a null name */

/* Runs a map as p384_derive runs DERIVE.  Called by itself, a map sets no mode and clears nothing. */
#define GUARD_DEPTH 12288 /* bytes of stack that a map may use */
#ifdef __x86_64__
#define GUARD_SIGNAL 12288 /* and room for the frame of a signal, as in note 000002 */
#else
#define GUARD_SIGNAL 5632
#endif
void guarded(map_fn *run, void *out, const uint8_t *in);
#endif
