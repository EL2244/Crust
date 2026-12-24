/* PSTATE.DIT on AArch64, under which Arm lists instructions as independent of their data in time. */
#ifndef DIT_H
#define DIT_H
enum { ASKED = 1, HAS_DIT = 2, HAS_SB = 4 };

/* What the system reports: the bit, and the barrier sb. */
#if defined(__linux__)
#include <sys/auxv.h>
static inline unsigned dit_features(void) {
  unsigned long hw = getauxval(AT_HWCAP);
  return ASKED | (hw >> 24 & 1 ? HAS_DIT : 0) | (hw >> 29 & 1 ? HAS_SB : 0);
}
#elif defined(__APPLE__)
#include <stddef.h>
int sysctlbyname(const char *, void *, size_t *, void *, size_t);
static inline int reported(const char *name) {
  int v = 0;
  size_t n = sizeof v;
  return sysctlbyname(name, &v, &n, NULL, 0) == 0 && v == 1;
}
static inline unsigned dit_features(void) {
  return ASKED | (reported("hw.optional.arm.FEAT_DIT") ? HAS_DIT : 0) | (reported("hw.optional.arm.FEAT_SB") ? HAS_SB : 0);
}
#else
#error "Linux or macOS"
#endif

/* dit_on gives what dit_off takes: the bit as it was, or 2 without the feature.  The bit is written whatever its value,
 * and a barrier follows on every path, so that no later instruction runs ahead of the write, not even after a wrong
 * guess of a branch: sb if there is one, else dsb and isb. */
static inline unsigned dit_on(unsigned features) {
  unsigned long long v = 2 << 24;
  if (features & HAS_DIT) __asm__ volatile("mrs %0, s3_3_c4_c2_5\n\t.inst 0xd503415f" : "=r"(v) : : "memory"); /* msr dit, #1 */
  if (features & HAS_SB) __asm__ volatile(".inst 0xd50330ff" : : : "memory"); /* sb */
  else __asm__ volatile("dsb nsh\n\tisb" : : : "memory");
  return v >> 24 & 3;
}
static inline void dit_off(unsigned was) {
  if (was < 2) __asm__ volatile("msr s3_3_c4_c2_5, %0" : : "r"((unsigned long long)was << 24) : "memory");
}
#endif
