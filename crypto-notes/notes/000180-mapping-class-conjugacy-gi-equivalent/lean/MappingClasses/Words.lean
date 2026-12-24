import MappingClasses.Words.Reduction

/-!
# Compressed words

Cutting sequences are exponentially long, and the paper stores them as straight-line programs (Section 6.4). It quotes
from the literature that one can compute with these in polynomial time. This folder proves it: compressed words can be
compared, multiplied, cut, searched, freely reduced, and read by automata. No surfaces occur, and a reader who grants
these facts needs only `Defs` and `Cheap`. The notation for running times is explained in `Compute.Promise`.

There are two ideas. First, every word has a *canonical* program, which can be computed from any other. Replace each
maximal non-decreasing subword by a single letter; for one of two opposite orders of the alphabet this halves the
length, and we repeat. So a compressed word can be treated as a value like any other, and programs are not mentioned
again outside this folder. Second, to bound the codes in a loop, we count the products that it takes to build all its
words together, with subwords for free. This cost only adds up, and it bounds the length of the canonical program.

The files, in order:
* `Defs`: words and their operations.
* `Programs`: straight-line programs, and evaluating a homomorphism on one.
* `Runs`, `Rounds`, `Recompression`, `Code`: the canonical program (`ptime_canonical`), which is the code of a word.
* `Cheap`, `Size`: the cost of a set of words, and why cheap words have short codes (`Word.smallIf_cheap`).
* `Recursion`, `Transducers`: dividing and conquering along a program, and running automata.
* `Operations`, `Reduction`: subwords, longest common prefixes, powers, substitutions and free reduction.
-/
