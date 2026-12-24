#include <stddef.h>
#include <stdint.h>

void shake256(uint8_t *out, size_t out_len, const uint8_t *in, size_t len);

/* expand_message_xmd (RFC 9380, section 5.3.1) with SHA-384 (size 48) or SHA-512 (64).  The state after the block of
 * zeros is computed once.  len + tag_len <= 107 and tag_len <= 45, so that each call of the hash has one more block. */
struct xmd {
  size_t size;
  const uint64_t *iv;
  uint64_t padded[8];
};
void xmd_init(struct xmd *x, size_t size);
void xmd(const struct xmd *x, uint8_t *out, size_t out_len, const uint8_t *msg, size_t len, const uint8_t *tag, size_t tag_len);
