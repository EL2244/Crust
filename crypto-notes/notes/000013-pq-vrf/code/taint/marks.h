// Marks for the taint runs of the C prototypes: -DMEMCHECK for Valgrind, -fsanitize=memory for MemorySanitizer.
#pragma once
#ifdef MEMCHECK
#include <valgrind/memcheck.h>
#define SECRET(p, n) VALGRIND_MAKE_MEM_UNDEFINED(p, n)
#define PUBLIC(p, n) VALGRIND_MAKE_MEM_DEFINED(p, n)
#else
#include <sanitizer/msan_interface.h>
#define SECRET(p, n) __msan_poison(p, n)
#define PUBLIC(p, n) __msan_unpoison(p, n)
#endif
// The branch of a control.
static __attribute__((noinline, unused)) void leak(unsigned long bit) { if (bit) __asm__ volatile(""); }
