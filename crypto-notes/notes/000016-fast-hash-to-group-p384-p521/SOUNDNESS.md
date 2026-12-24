# Soundness

Proofs on the text of the [specification](writeup/spec.md) establish, for both maps, totality, the equivalence of the forms, the counts of preimages, the distances from uniform, the inverses and indifferentiability with named simulators. The proofs include Hasse's bound and the case of Weil's bound that they use, and Lean's kernel accepts them from its three standard axioms. The games are in the random oracle model and assume no hard problem. They count classical queries and tries rather than running time.

The C text of every map is proved to compute its function if the field routines, the Legendre symbol and the runs of squarings inside the powers keep their contracts. The contracts are proved for the portable C, with the symbol as read for AArch64. For the assembly backends, and for the symbol and the inversion on x86-64, they are assumed and tested. That branches and addresses do not depend on the input is proved for the portable text of the symbol, enforced for the maps by the [reader](lean/README.md#how-the-c-is-read) that turns the C into Lean terms, and tested on binaries. The theorems say nothing about compiled code.

The limits of the design space are argued on paper.

## Claims

### Terms

| Word | Meaning |
| --- | --- |
| proved | A named theorem that Lean's kernel accepts from its three standard axioms. |
| checked | A trusted tool showed it for all inputs, with no theorem. |
| tested | Run on some inputs. |
| argued | Proved on paper, unless the row says sketched or heuristic. |
| assumed, trusted | A hypothesis (A1, A2, …), or a tool or model whose fault would void a claim (T1, T2, …). |

No proof rests on compiled evaluation, a further axiom or a bound on steps; compiled code only reads the C into the tables of functions that the statements name (T5). Every proved row rests on [T1 and T2](#trusted-base), and every row on fields, curves or bytes on T3, which the rows name only where a standard is the subject.

Names are those of [Challenge.lean](lean/Challenge.lean). Notation is that of the specification and of [proofs.md](writeup/proofs.md), which has the proofs on paper, some with smaller constants than Lean's; the tables give Lean's. A curve is *admissible* if $a=-3$, its order $N$ is odd and $p\equiv7\pmod8$; $\tau=p+1-N$. *On pairs* means on pairs of field elements, *on bytes* on byte strings, and a *triple* is a point in projective coordinates. A pair of figures gives P-384, then P-521.

### DERIVE

Rows without figures for the two curves hold for every admissible curve.

| Claim | Word | Rests on | Theorem or test |
| --- | --- | --- | --- |
| P-384 and P-521 are admissible, with the orders of the standard; $\tau^2\le4p$ | proved | T3 | `admissible`, `order`, `onCurve_iff`, `trace_le` |
| The constants exist and are unique, the cubic is irreducible, and the map of order 3 cycles its roots and pairs the abscissae as stated | proved | | `sqrt`, `no_root`, `cubic`, `eta_unique`, `tiling`, `cycle`, `tiles`, `not_abscissa` |
| Every input gives a valid triple of a finite point, and every finite point is reached | proved | | `total`, `total_onPairs`, `abscissa`, `onto` |
| Forms A, B, C, AC and C′ give the same point and form D its abscissa | proved | | `forms`, `form_AC` |
| The number of preimages of each point, its bounds off $O$ and $P_0$, which are attained on both curves, and the sizes of the four classes | proved | | `not_good`, `first_abscissa`, `count`, `count_bounds`, `count_identity`, `count_P0`, `count_neg_P0`, `count_attained`, `classes`, `character_sum` |
| From the count alone, the distance from uniform is at most $\lvert\tau\rvert/2p+8/p$ on pairs and $2^{-195}$, $2^{-263}$ on bytes | proved | A1 | `bias_onPairs`, `bias_onPairs_lt`, `bias_onBytes`, `bias_numbers` |
| The distance is $\lvert\tau\rvert/4p\pm25/p$ on pairs, and on bytes its logarithm lies within $0.001$ below $-196.176$, $-264.493$ | proved | A1 | `bias_onPairs_sharp`, `bias_onBytes_sharp`, `bias_halves`, `bias_numbers_sharp`, `exponents_384`, `exponents_521` |
| Each point but $O$ and $P_0$ has probability $(1\pm2^{-194.17})/N$, $(1\pm2^{-262.49})/N$ | proved | A1 | `pointwise`, `pointwise_384`, `pointwise_521`, `pointwise_decimal_384`, `pointwise_decimal_521` |
| The mixing step is a bijection; a line along which $s$ and $t$ both move meets a point at most twice ($P_0$ three times); on byte strings with one half fixed or equal halves, at most 4 times (6 for $P_0$) on P-384 and 384 times (512) on P-521 | proved | | `mixing`, `on_lines`, `on_line`, `on_lines_384`, `on_lines_521` |
| The degenerate inputs behave as section 4 of the specification says | proved | | `fixed_s`, `fixed_t`, `t_zero`, `neg_t`, `through_origin`, `zero_input`, `complement_384`, `complement_521` |
| Off $P_0$, accepted tries correspond one to one to preimages and succeed with probability $1/2\pm2^{-194}$, $1/2\pm2^{-262}$; at $P_0$ the correspondence needs a third value of the coin, which the inverse does not use | proved | | `try_sound`, `try_exact`, `try3_exact`, `success_near_half`, `success_384`, `success_521`, `success_P0` |
| Bytes that the inverse returns map to the point; for a uniform point they are within $2^{-195}+2^{-255}$, $2^{-263}+2^{-319}$ of uniform, failure counted; for each finite point but $P_0$ the halves are within $2^{-255}$, $2^{-319}$ of uniform among its preimages | proved | | `write_read`, `round_trip`, `invert_numbers`, `invert_fibre`, `invert_fibre_numbers` |

### The fourth-root map

Rows hold for admissible curves with $p\equiv15\pmod{16}$ unless they say otherwise.

| Claim | Word | Rests on | Theorem or test |
| --- | --- | --- | --- |
| For $s,q\ne0$ one power gives the two nested roots, which are unique with $qr$ a square | proved | | `FourthRoot.root`, `FourthRoot.root_unique` |
| The addition is complete on every admissible curve; both points are valid and the output is their sum | proved | | `FourthRoot.complete_addition`, `FourthRoot.total` |
| $\lvert\sum_P\chi(x(P)-c)\psi(P)\rvert\le2\sqrt p+1$ on every admissible curve | proved | | `FourthRoot.weil` |
| The distance is at most $\sqrt2/\sqrt p+2200/p$ on pairs and $2^{-191.49}$, $2^{-259.99}$ on bytes | proved | A1 | `FourthRoot.bias_onPairs`, `FourthRoot.bias_numbers` |
| Every point has $p\pm(520\sqrt p+479)$ preimages, and the map is onto for $p\ge2^{19}$ | proved | | `FourthRoot.count_bounds`, `FourthRoot.onto`, `FourthRoot.pointwise_384`, `FourthRoot.pointwise_521` |
| Accepted tries correspond one to one to the preimages with $v\ne0$; for a uniform point the bytes are within $2^{-191.49}$, $2^{-259.99}$ of uniform, and for each point the halves are within $2^{-255}$, $2^{-319}$ of uniform among its preimages | proved | | `FourthRoot.try_exact`, `FourthRoot.round_trip`, `FourthRoot.mean_success`, `FourthRoot.count_v_zero`, `FourthRoot.invert_numbers`, `FourthRoot.invert_fibre`, `FourthRoot.invert_fibre_numbers` |
| The related outputs of section 7 of the specification | proved | | `FourthRoot.v_zero`, `FourthRoot.neg` |
| For $a=-3$, odd order, every $p\equiv3\pmod4$ above 3 and any choice of roots, the variant in [Sums.lean](lean/Spec/Sums.lean) is total and its distance is at most $2.19/\sqrt p+O(1/p)$; with the power as its root it is the map itself for $p\equiv7\pmod8$ | proved | A1 | `AnyPrime.power`, `AnyPrime.exponents`, `AnyPrime.printed`, `AnyPrime.total`, `AnyPrime.bias_onPairs` |
| The same results for any $a\ne0$ | argued; tested | | [proofs.md](writeup/proofs.md#2-the-fourth-root-map-distance-from-uniform), [code/explore](code/explore/) |

### Games

$q$ is the number of queries and $\epsilon$ the error for one. The simulator asks the oracle once, runs the inverse for at most 256 or 320 tries, answers zeros if all fail, and remembers its answers.

| Claim | Word | Rests on | Theorem |
| --- | --- | --- | --- |
| DERIVE is indifferentiable with advantage $q(2^{-195}+2^{-255})$, $q(2^{-263}+2^{-319})$; with coins that are bits and the sharper distance, $q\cdot2^{-196.176}$, $q\cdot2^{-264.493}$ | proved | A2, T4 | `indifferentiable_384`, `indifferentiable_521`, `indifferentiable_bits`, `simulator_asks_once` |
| The fourth-root map is indifferentiable with advantage $q\cdot2^{-191.49}$, $q\cdot2^{-259.99}$, with field elements or bits as coins | proved | A2, T4 | `FourthRoot.indifferentiable`, `FourthRoot.indifferentiable_bits` |
| In a single-stage game the chance of winning moves by at most $q\epsilon$, where $q$ counts the queries of game and adversary; with this simulator the adversary's queries do not grow | proved | A2, T4 | `composition`, `composition_384`, `composition_521`, `composition_cost` |
| The same for affine output, and for triples in a game that treats all triples of a point alike | proved | A2, T4 | `composition_affine`, `composition_forms`, `composition_triple` |
| Two instances: a message lands in a given set $T$ with chance at most $(q+1)(\lvert T\rvert/N+\epsilon)$; naming the logarithm of an output to a generator gives the logarithm of any point, with loss $(q+1)\epsilon$ | proved | A2, T4 | `target`, `logarithm` |
| One oracle can serve other inputs too, and an independent oracle does not help; tags keep inputs apart exactly when none begins (or ends) another | proved | A2, T4 | `separation`, `independent`, `prefixes` |
| No simulator has an error below the distance from uniform; one without memory and with $c$ queries a step has error at least $(1-N/256^{2L})/(c+3)$, for inputs of $2L$ bytes | proved | T4 | `least_error`, `memory` |
| The retry loop makes at most $k$ tries, and for DERIVE off $P_0$ at most $2+2^{-191}$, $2+2^{-259}$ on average | proved | T4 | `retry_cost`, `retry_bytes`, `mean_tries` |
| A try takes at most three powers and a few inversions | argued, from the listings | | sections [5](writeup/spec.md#5-the-inverse) and [7](writeup/spec.md#7-the-fourth-root-map) of the specification |

### Other maps and limits

The maps are those of the [design space](writeup/design-space.md). Rows on `Sums` hold for $a=-3$, odd order and $p\equiv3\pmod4$ above 3.

| Claim | Word | Rests on | Theorem or test |
| --- | --- | --- | --- |
| The total branch is total, has at most two preimages a point, misses a quarter of the points and has character sums at most $2\sqrt p+3$ | proved | A1 | `Sums.oddOrder`, `Sums.total_branch`, `Sums.total_preimages`, `Sums.total_alone`, `Sums.total_characters` |
| The distance of the total branch plus any map, and its inverse for $p\equiv7\pmod8$ | proved | A1 | `Sums.bias_add`, `Sums.bias_add_of_preimages`, `Sums.inverse`, `Sums.inverse_mean` |
| The total branch twice: $1/\sqrt{2p}+O(1/p)$, and $2^{-192.49}$, $2^{-260.99}$ on bytes | proved | A1 | `Sums.bias_twice`, `Sums.twice_eq`, `Sums.twice_numbers` |
| For $p\equiv11\pmod{12}$ and $3\nmid N$, the sixth-root map is Icart's map plus the total branch, with distance at most $\sqrt{3/p}+O(1/p)$, and $2^{-191.20}$ on P-384 | proved | A1 | `Sums.icart`, `Sums.sixth_root`, `Sums.bias_sixth_root`, `Sums.sixth_root_numbers` |
| The total branch plus the simplified SWU map: $2^{-191.20}$, $2^{-259.70}$ on bytes | proved | A1, T3 | `Sums.swu_collisions`, `Sums.swu_numbers` |
| Theorems 1 to 4 on maps with one element, one root or one power; the other bounds in the table of maps | argued (Theorem 3 for the orders $e=2,3,4,6$ with $p\equiv-1\pmod e$, and sketched otherwise; heuristic where the page says so); tested where the page says so | | [design-space.md](writeup/design-space.md#proofs), [code/explore](code/explore/) |

### Code

*The text* is `code/c/maps.c` with its headers as [Lean reads it](lean/README.md#how-the-c-is-read): a *table* of functions from words to words, in which the routines that are only declared stay *open*. It is read for both curves, once for the [backend](code/c/README.md) `portable` and once for `ifma`; `adx` and `a64` share the text of `portable` up to names, which [linked.sh](lean/Gen/linked.sh) compares. *The step* is the division step on single words that `symbol.c` repeats, written in C and in assembly. Statements hold for all byte strings. Names lie under `Code` unless they concern the symbol.

| Claim | Word | Rests on | Theorem or test |
| --- | --- | --- | --- |
| The text of each form of DERIVE and of the fourth-root map computes the specified function; forms with the inversion inside the power compute the variants in [InPower.lean](lean/Spec/InPower.lean) and [Baselines.lean](lean/Spec/Baselines.lean) | proved | A3, T5 | `Code.derive`, `Code.fourth_root`, `Code.powers`, `Code.lengths`, `Code.entries` |
| The text of RFC 9380's maps computes hash_to_curve and encode_to_curve from the expanded bytes | proved | A3, T3, T5 | `Code.rfc9380_384`, `Code.rfc9380_521` |
| The text of the other maps computes their definitions (the sixth-root map on P-384; SwiftEC on P-521, for some valid constants), and the maps with two symbols, the two-symbol map and SwiftEC, give points of the curve | proved | A3, T5 | `Code.others`, `Code.swiftec`, `Code.sixth_root` |
| The routines that the maps leave open are those that have a contract; the text of `field/portable.c` and the portable text of `runs.c` and `symbol.c` keep the contracts, and the first two read and write as many words as their calls pass and take | proved | T5 | `Code.open_routines`, `Code.portable_linked`, `Code.linked` |
| The model of the symbol on words, and the portable text of `symbol.c`, say of every reduced element whether it is a square and return its inverse (0 for 0); calls end, without undefined behaviour, and write only their output | proved | T5 | `symbol_384`, `symbol_521`, `symbol_text_384`, `symbol_text_521` |
| The step in C is the step of the model, and the rest of the text gives the same results over any outside function that makes this step | proved | T5 | `symbol_text_step`, `symbol_frame_384`, `symbol_frame_521` |
| The instructions of the step in assembly make this step, on any distinct registers with the constant operands in place, without a jump or an access to memory | proved | T6 | `Symbol.Asm.x86_step`, `Symbol.Asm.lanes_step`, `Symbol.Asm.a64_step` |
| The steps in object code are these instructions, and all forms of the step agree with the model | tested | T8 | [symbol_model.sh](code/c/test/symbol_model.sh) |
| The counts of operations in [counts.txt](results/counts.txt) are those of the portable text | proved | T5 | `Code.counts`, `Code.quoted_counts` |
| The tables of the maps hold no branch merged into a selection, no look-up at an index from data and no count of leading or trailing zero bits, and no count of squarings depends on data; the reader refuses to write a table for a branch or an index on data | proved | T5 | `Code.no_branch`, `Code.counts`, `Code.public_counts` |
| In the portable text of the symbol, also around an outside step that writes only its argument, branches, addresses, shift counts and comparisons do not depend on memory | proved | T5 | `symbol_text_quiet`, `symbol_frame_quiet` |
| The object code of the maps holds no conditional jump, in builds by gcc and clang at `-O2` | checked | T8 | [listing.sh](code/listing.sh) |
| Compiled code returns what the reference returns on every backend, with gcc and clang and under gcc's sanitizers; under fuzzing on x86-64 the outputs lie on the curve and the forms agree; limbs stay within their bounds | tested | T7, T8 | [code/c/test](code/c/test/), [results](results/) |
| No secret reaches a branch, an address or floating point; the [guard](code/c/guard.c) around a call clears registers and stack; landing pads are in place | tested | T8 | [code/c/ct](code/c/ct/README.md) |
| Time does not follow the input, for the classes of inputs tried on the processors of timing.txt, within its detection limits and but for the [cells](code/c/ct/README.md#results) that [differences.txt](code/c/ct/differences.txt) explains | tested | T8 | [timing.txt](results/timing.txt) |
| The reference agrees with the definitions in Lean, with RFC 9380's vectors and with counts on small curves | tested | T8 | [code/reference](code/reference/) |
| The timings | measured | T8 | [RESULTS.md](bench/RESULTS.md) |

## Chain

| From | To | Word |
| --- | --- | --- |
| SP 800-186, SEC 1, RFC 8017 and RFC 9380 | their definitions in note 000014 | read and tested there (T3) |
| the specification | [lean/Spec](lean/Spec/) | read (T2); the kernel evaluates the vectors on the definitions |
| lean/Spec | counts, distances and games | proved, through functions on `ZMod p` that are proved equal and Mathlib's group of points |
| the game of lean/Spec | the experiments of VCVio | proved, within the limits under T4 |
| lean/Spec | the text of the maps over contracts | proved |
| contracts | portable text of field routines, runs and symbol | proved, as functions on values |
| contracts | assembly backends | assumed (A3), tested |
| C files | the tables and programs in Lean | trusted (T5); tested by running the flattened text and by planted faults |
| C text | binary | trusted (T7), tested |
| binary | processor | assumed (A4), tested |

## Assumptions

* **A1, uniform input.** Distances are for uniform pairs of field elements or uniform byte strings.
* **A2, random oracle.** $h$ is a random oracle to strings of 96 or 132 bytes, asked classically. In Lean it is part of the game and not an axiom. The hash function or XOF that stands in for it, expand_message included, is outside every statement.
* **A3, contracts.** The 17 routines that the text leaves open meet `Library`, `Symbols` and `Runs` in [Program.lean](lean/Spec/Program.lean); the tables name an open routine by the backend's suffix, whichever version is linked. For the portable text this is a theorem. It is assumed and tested for the routines in assembly and all of `runs.c` in `adx`, `ifma` and `a64`, and for `symbol.c`, which also makes every inversion, on x86-64 and, around its step in assembly, on `a64`.
* **A4, processors.** Code whose branches, addresses and operands of variable-time instructions do not depend on secrets takes a time that does not depend on them, in the modes that [guard.c](code/c/guard.c) sets (all flags of MXCSR, on [Intel's guidance](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/mxcsr-configuration-dependent-timing.html); Arm's DIT where the system reports it). This holds approximately, as [note 000002](../000002-fast-p521-p384/SOUNDNESS.md#a3-equal-traces-take-equal-time) describes. Disabling speculative store bypass is left to the process. Targets are 64-bit and little-endian.

## Trusted base

* **T1, the kernel.** Lean 4.34.1 with `propext`, `Classical.choice` and `Quot.sound`, and the definitions of Mathlib that the statements use, at the pinned commit. There is no `sorry` outside Challenge.lean and no `native_decide`, in this note or its imports from notes 000002, 000014 and 000015. The full check replays the modules in Lean's kernel, has two [independent kernels](../../tools/lean/README.md#other-kernels), con-leche and nanoda, recheck every declaration through Lean's exporter, with a few lines changed, and has Lean's Comparator match the theorems with Challenge.lean.
* **T2, the statements.** Challenge.lean and the 1,594 lines of [lean/Spec](lean/Spec/) must say what the text means, and that is judged by [reading](lean/README.md#what-to-read). The claims on code also use note 000002's `Implements`, `val`, `sub`, `word` and `Cls` (the bounds on limbs on P-521). [claims.lock](lean/claims.lock) holds a hash of each statement with the definitions under it. [basis.txt](lean/basis.txt) classes every recursion on a number under a statement as a length, a number of rounds or tries that the statement names, or a recursion proved to end. It also lists one opaque constant of Lean's library, which builds an error message.
* **T3, the standards.** Fields, curves, encodings and RFC 9380 are the transcriptions of [note 000014](../000014-standards/).
* **T4, the games.** Because [VCVio](writeup/references.md#vcvio) has no game for indifferentiability, [Game.lean](lean/Spec/Game.lean), [Composition.lean](lean/Spec/Composition.lean), [Separation.lean](lean/Spec/Separation.lean) and [Tries.lean](lean/Spec/Tries.lean) are written for this note. A single simulator is fixed before the distinguisher and its budget. [Note 000222](../000222-security-games-against-vcvio/Games/N000016/README.md) proves programs, runs, counts of queries, the random oracle, the advantage and the composition theorem equal to their counterparts over VCVio (counts, advantage and composition for programs with fair dice), and lists the definitions that lack one; it has its own check.
* **T5, the reading of C.** The C preprocessor, [flatten.py](lean/Gen/flatten.py), the reader of functions on words in [ReadC.lean](lean/TCB/ReadC.lean) (819 lines) for the maps, the runs and the field routines, and note 000002's [reader of whole files](../000002-fast-p521-p384/proofs/NistP/Edge/), with a separate preprocessor and its list of the library names that gcc, clang and LLVM know, for `symbol.c`; the tables that they write have the semantics of note 000015's [functions on words](../000015-processor-model/lean/Isa/IR.lean), and the programs that of note 000002. The readers run as compiled code while Lean elaborates. A few loops of the second reader stop at [fixed limits](../000002-fast-p521-p384/SOUNDNESS.md#t8-step-bounds-fuel), which `symbol.c` does not reach. The tables they write are named in the statements. The semantics has no bound on steps, memory or stack. The helpers of `words.h` and [helpers.h](code/c/field/helpers.h), assembly forms included, keep the meaning that the readers give them; the first reader fixes the text of `helpers.h` and `routines.h` by a 64-bit checksum, against oversight. The [scripts](lean/Gen/README.md) that copy counts and vectors into Lean also belong here.
* **T6, the processor model** of [note 000015](../000015-processor-model/SOUNDNESS.md) with its standard observer, for the 40 instructions of the three steps in assembly, which are copied by hand into [SymbolAsm.lean](lean/Spec/SymbolAsm.lean). That note [proves](../000015-processor-model/lean/sail/README.md#what-is-proved) that what its decoders read has the results and accesses of two Sail models, as patched and under its assumptions on the system. Time is outside that proof, and no theorem ties these steps to the decoders or to the bytes of a binary.
* **T7, compilers.** gcc or clang, the assembler and the linker. For `adx` and `ifma`, two patterns in the [Makefile](code/c/Makefile) also rewrite the compiler's assembly. One replaces a `mov` from a base register plus a constant with a rotation by 0 from memory, the other a pop with two moves through `xmm15` and an `lea`. Neither changes values or flags; gcc is told not to touch `xmm15`, and clang is trusted not to need it there. The tests of values, in the builds without checks of limb bounds, and the tests for leaks run on the rewritten code.
* **T8, tools for tests.** Python, objdump, the sanitizers, Valgrind, QEMU, the programs in [tools](../../tools/README.md) and the processors' clocks.

## Limitations

**Games.**

* Time is not modelled. Since the definition puts no cost on the simulator, with an unbounded one it says no more than the distance from uniform. Its force, like that of `logarithm`, comes from the named simulator, whose queries and tries Lean counts and whose try is read from the listing.
* Queries are classical, budgets hold on every branch, and each game has a single stage; [proofs.md](writeup/proofs.md#4-from-indifferentiability-to-games) sets out what `memory` and `target` do and do not show.
* The oracle returns points. Triples are covered only in games that do not tell the triples of a point apart; form D has no separate claim.
* `separation` applies to other inputs with answers of the same length; no theorem links it to `composition`.
* The mean number of tries is proved for DERIVE with field elements as coins.

**Mathematics.**

* Lean's error terms, which come from Stepanov's method, give no information for small $p$; the bound on preimages of the fourth-root map takes effect from roughly $p=270{,}000$.
* No lower bound on the distance of the fourth-root map is given.
* The forms with the inversion inside the power and the maps with two symbols have no proved distance. For the former, the count of inputs on which they differ from the maps is tested on small curves and, for the fourth-root map, [bounded on paper](writeup/design-space.md#choices-inside-the-fourth-root-map).

**Code.**

* *Not read:* the public entries, the copies of input and output, the table of maps, [guard.c](code/c/guard.c) with `dit.h`, the assembly in [field](code/c/field/) and the parts of `runs.c` for `adx`, `ifma` and `a64`. The inverses of the maps are not written in C.
* *One configuration of the symbol.* `symbol.c` is read under gcc 13's macros on AArch64, with the step in C. There the backend `portable` compiles this text, and `a64` does so with the step in assembly. On x86-64 the text around the step has inline assembly for loads and pointers (for `ifma`, two steps side by side) and is only tested. That an `asm` statement acts as a call of the step, and the premises on its registers, depend on the compiler.
* *The text read and the text compiled* can differ if a macro depends on the compiler's options or headers. `flatten.py` accepts conditions only on a short list of names. `linked.sh` compares the macros of `words.h`. `field/portable.c` is read without a preprocessor, while `helpers.h` chooses its forms per compiler. Everything else falls to tests on compiled code.
* *Calls in place.* Because routines are joined as functions on values, no theorem covers a call whose result lies on an operand, which is the case in the maps' additions, subtractions and reductions. The reader [checks such calls](lean/Proof/Field/InPlace.lean) on `field/portable.c` during the build; for assembly they are tested. The build also [compares the parameters](lean/Proof/Field/Heads.lean) of each open routine with those of its definition in that file or in `runs.c`.
* *Constant time.* The theorems cover branches, indices, counts and addresses in source text; those about instructions state that the model lists no leak for them, with or without DIT. They do not cover `field/portable.c` (the reader refuses branches and indices on data there), `runs.c` (`flatten.py` checks that conditions name only the count), the assembly of the backends, or the measures against the optimiser and against loads with data-dependent timing. Everything else relies on the tests, which run the IFMA squarings in the default order of instructions, the one for Granite Rapids; the [timings](bench/RESULTS.md) on Ice Lake use the order for that core. On AArch64, taint tracking follows the [classes of inputs](code/c/ct/README.md#classes-of-inputs) rather than all secrets, and among variable-time instructions reports only divisions and floating point.
* *Loads on x86-64.* The [rules on loads](../000002-fast-p521-p384/writeup/13-constant-time.md#avoiding-plain-loads), that no plain load reads a secret and no loaded word reaches an address or a jump, are tested for `adx` and `ifma` at `-O2`; the Makefile turns link-time optimisation off for every backend, since it would undo them and the order of the guard. Plain loads of secrets remain in the AVX2 kernel for two powers on P-521 and at SwiftEC's sign bit. The backend `portable` follows neither rule.
* *Outside the claims:* speculation, power and frequency, faults, sibling threads and data-dependent prefetchers.
* *Counts* price routines by name. Products by small integers and sums are counted apart from the quoted M, S and C. An inversion (I) runs the routine of an inversion with a symbol (G).

## Evidence that the statements have content

| Statement | Evidence | Word |
| --- | --- | --- |
| The hypotheses can hold | Both curves are admissible; small curves of either sign of trace, cyclic or not, meet the general claims ([Curves](lean/Witness/Curves.lean), [Instances](lean/Witness/Instances.lean), [Lines](lean/Witness/Lines.lean), [Fibre](lean/Witness/Fibre.lean), [Sums](lean/Witness/Sums.lean)); the contracts and the premises on memory and registers are met (`Code.linked`, [SymbolText](lean/Witness/SymbolText.lean), [SymbolAsm](lean/Witness/SymbolAsm.lean)) | proved |
| The hypotheses are needed | Even order, $p\equiv1\pmod4$, $p\equiv3\pmod8$, $p\equiv7\pmod{16}$ and another $a$ each break a statement, and the other root of 2 gives another map ([Hypotheses](lean/Witness/Hypotheses.lean), [Small](lean/Witness/Small.lean)) | proved |
| The counts are right and sharp | The kernel counts all $p^2$ inputs on five curves with $p$ from 7 to 127, without the counting theorems, and both ends occur on four ([Fibres](lean/Witness/Fibres.lean), on the functions over `ZMod p`; [Small](lean/Witness/Small.lean), on lean/Spec for $p=7$ and 23) | proved |
| The definitions compute the intended values | The kernel evaluates all [vectors](vectors/) on lean/Spec, RFC 9380's vectors for hash_to_curve too, and some of them on the tables read from C ([Vectors](lean/Witness/Vectors/)) | proved |
| The game refuses bad maps | A constant map and a map that misses half of the group lose; one query achieves the distance from uniform against every simulator, so the sharper bound for DERIVE is optimal to 0.001 bit; on finitely many messages the lazy oracle is a uniform function ([Game](lean/Witness/Game.lean), [Lower](lean/Proof/Game/Lower.lean), [Eager](lean/Proof/Game/Eager.lean)) | proved |
| The definitions that are not executable are pinned | Values of each on small cases ([Pins](lean/Witness/Pins.lean), [GameValues](lean/Witness/GameValues.lean)), routines that break a clause of a contract ([CodeContracts](lean/Witness/CodeContracts.lean), [CodeBroken](lean/Witness/CodeBroken.lean)), and instructions that load, store or jump ([SymbolAsm](lean/Witness/SymbolAsm.lean)) | proved |
| A changed definition or statement is noticed | All 2,176 small changes of the definitions have to alter a value that Lean computes, and samples of 1,500 changes of the statements and 251 of the models of code have to break a witness or a proof, but for the 281, 216 and 32 that Lean rejects as ill-formed ([results](results/)); the changes that do neither, or on which Lean meets a limit, [are explained](lean/survivors.txt). A broken proof shows only that it used the old text | tested |
| Faults in the C are refused by the reading or the proofs | 41 faults [planted](lean/Gen/planted.py) in the sources and 43 [forms](lean/Gen/linked.sh) that `flatten.py` has to refuse | tested |
| The reader of functions on words reads C as C | 120 small files, 23 with their values and 97 to be refused ([ReadC](lean/Witness/ReadC.lean)) | tested |
| The helpers in assembly keep their meanings | Their instructions for x86-64, copied by hand, run in the processor model, and the carry chains for gcc on AArch64 equal their single steps in sequence ([Helpers](lean/Witness/Helpers.lean)) | proved |
| The flattened text is the program | The text of the maps is compiled, linked in the place of `maps.c` and run on the cases of the reference (for `ifma`, where the processor has it), and compared with the text of each backend | tested |
| The tests notice small faults | Of 10,232 small changes of the reference, the C, the assembly and flatten.py, 281 do not compile or give the same object code, 9,424 fail a test or exceed 4 GB, 87 do not end in time ([results](results/)), and [the other 440 are explained](mutants-survivors.txt). For the field routines the changes are a sample: 30 a routine, and the removal of every addition or subtraction with carry | tested |
| The tests for leaks can fail | Taint tracking, the scan for secrets and the timing test have controls that they must report: a planted branch, calls without the guard, inserted delays | tested |

RFC 9380's vectors are the outside reference for the field code, the powers and the addition. The vectors of the two maps come from the reference code.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists what each command needs. Each prints one line per stage and ends with PASS, FAIL or INCOMPLETE.

| Command | What it does | Time and memory |
| --- | --- | --- |
| `./check.sh quick` | pages, tests of the reference and of the C on the backends that the processor runs, generated files, vectors, and whether the records in [results](results/) belong to the present files | 5 minutes on 4 cores, little memory |
| `./check.sh one` | builds the totality of DERIVE from source and prints its axioms | 2 minutes on 4 cores once Mathlib and note 000014 are built, 5 GB |
| `./check.sh full` | also sanitizers, fuzzing, taint tracking, the programs of code/explore, all proofs, their audit and the other kernels | about 2.5 hours on 12 cores, 9 GB for the largest process and about 25 GB in all |
| `./check.sh mutants` | small changes of the code, the definitions and the statements, and the planted faults; the sets for code of both architectures need a run on each (x86-64 with IFMA), with the outcomes copied into one folder `MUTANTS` | about 130 core-hours for the code and 40 for Lean |
| `./check.sh timing` | timing tests on this processor | about 4 hours on 4 cores with IFMA, half of that without |
