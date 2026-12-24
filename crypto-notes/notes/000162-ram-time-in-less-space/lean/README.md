# Random-access time *t* fits in space about *t*<sup>2/3</sup>, in Lean

Theorems 1.1, 1.2 and 7.1 of the paper are proved in full, with no assumptions. Their conclusions are about an actual multitape Turing machine with a read-only input, and space is the greatest distance of a work head from where it started. The proofs use Lean 4.34.1 and Mathlib.

## What to read

[Statements](RamSpace/Statements.lean) and [Definitions](RamSpace/Definitions.lean) run to a little over 200 lines. They use Mathlib and the definitions of Turing machines, `DSPACE`, the textbook word RAM and *n*<sup>o(1)</sup> in the [shared library](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared) (`Complexity/Definitions/TuringMachine`, `Classes`, `WordRAM`, `WordMachine` and `LinearAlgebra/Definitions/Growth`). Four more machines have a page each: [the word RAM of the introduction](RamSpace/AnyOperations/Statement.lean), whose programs may use any operation computable in space O(*w*), [the random-access Turing machine](RamSpace/IndexTapes/Statement.lean), [the RAM with logarithmic cost](RamSpace/LogarithmicCost/Statement.lean) and [the Turing machine with tapes of higher dimension](RamSpace/GridTapes/Statement.lean). Nothing else has to be trusted. [Examples](RamSpace/Examples.lean) and [AnyOperations/Example](RamSpace/AnyOperations/Example.lean) show that the hypotheses can be met, that Theorems 1.1 and 1.2 fail if their hypotheses on the word length are dropped, and that the machines of Theorem 7.1 use addresses that depend on the data. Random-access Turing machines do everything that the Turing machines of the shared library do, and in the same time (`exists_randomAccessTM_of_mem_DTIME`).

For the idea, read [Algorithm](RamSpace/Algorithm.lean), which is Figure 3 of the paper, and then [Correctness](RamSpace/Correctness.lean).

| Paper | Lean | Module |
|-|-|-|
| **Theorem 1.1**, the simulation | `simulation` | Languages |
| Its case *w* = O(log *t*) | `logarithmic_words` | Languages |
| Its time is at most exponential | `exponential_time` | Time |
| **Theorem 1.2**, the lower bound | `lower_bound` | LowerBound |
| Definitions 3.1 and 3.3 | `Machine`, `RAM` | Definitions |
| Theorem 3.2 | `oracle_simulation` | Table |
| The introduction's word RAM is a special case | `AnyOperations.is_ram` | AnyOperations |
| The theorems for that machine | `AnyOperations.simulation`, `AnyOperations.lower_bound` | AnyOperations |
| If *w* is space constructible, a function that it computes in *t* steps needs only O(*t*<sup>2/3</sup> log(*tw*)) words | `AnyOperations.function_simulation` | AnyOperations |
| The shared library's textbook word RAM is a special case | `programs_are_rams` | Programs |
| The theorems for such programs | `program_simulation`, `program_lower_bound` | Corollaries |
| Their case *w* = Θ(log *n*) and *t* ≥ *n* | `program_logarithmic_words` | Corollaries |
| Lemma 4.1 | `memoryTest_history`, `degree_memoryTest` | Polynomials |
| Lemma 4.3 | `weight_history` | Polynomials |
| Proposition 4.4 | `extend_history`, `degree_extend` | Polynomials |
| Lemma 5.1 | `sum_over_pads` | Correctness |
| Proposition 5.2, Lemmas 6.1 and 6.2 | `cell_returns`, `evaluate_adds`, `call_adds`, `state_returns` | Correctness |
| The count in Table 1 | `bookmarks_le`, `Context.Oracle.state_in_cube` | Space |
| Section 7.1, operations that take more than O(*w*) space | `costly_operations`, `polynomial_operations` | Languages |
| **Theorem 7.1**, its corollary and Remark 7.3, random-access Turing machines | `random_access_simulation`, `random_access_lower_bound` | IndexTapes |
| Lemma 7.2 | `RandomAccessTM.most_primes_separate`, `RandomAccessTM.nth_prime_le` | IndexTapes/Primes |
| For these machines most primes give the right run | `RandomAccessTM.most_faithful` | IndexTapes/Primes |
| **Theorem 7.1** and its corollary, RAMs with logarithmic cost | `LogarithmicCost.simulation`, `LogarithmicCost.lower_bound` | LogarithmicCost |
| Remark 7.4 | `grid_simulation` | GridTapes |

`Background` is a calculus for proving space bounds up to a constant factor. It has a compiler to Turing machines, a universal machine, and a theorem that recursive procedures need only the space of their registers and their stack.

## Where the statements differ from the paper

- The oracle of Theorem 3.2 is the table of the machine, placed on the read-only input tape.
- "Exponential time" is an upper bound. Lean does not prove that the simulator is slow.
- The introduction's comment on memory-hard functions is informal. Lean reads "suitably explicit" as computed by a word RAM, and proves that a Turing machine prints the whole output, however long, in the space of Theorem 1.1. It has no definition of memory-hardness or of a random oracle.
- The RAMs with logarithmic cost read the input symbols as 1 and 2 and its end as 0, and they give their answer by the sign of cell 0. It is not formalized that they include the machine of Cook and Reckhow, up to a constant factor in time.
- The earlier results that the introduction cites are not formalized, nor is its aside on P and PSPACE. The proofs assume none of them.

## Where the proofs differ

- The field has prime order, so a history is removed by subtracting it, and the sum in Lemma 5.1 is −*P*(*Y*). The algebra and the correctness of the procedures are proved for every finite field.
- Lemma 6.1 is proved for what a paused evaluation keeps. Between two calls an evaluation may use scratch space as large as a register without changing the total.
- Lemma 6.2 is proved as a bound on the stack's space, with one `bookmark` per epoch, rather than as a count of calls.
- The diagonal language reads a time bound from its input and gives the universal machine a budget, so the simulation never has to be cut off. The budget of *s* bits and 2<sup>*s*</sup> steps occurs only in this language and in the proofs. No budget gives a wrong answer (`Universal.eq_of_universal`), and every budget above a multiple of the space, the length of the output and log *n* gives the right one (`Universal.exists_budget`).
- The trial bounds on the time in Theorem 7.1 double from one trial to the next.
- For a random-access Turing machine the vote is among all primes below a power of two. An erased index tape moves to the cells beyond the current time. For Remark 7.3 a cell keeps the summary of its far side from the head, with 2 to the power of the length modulo *p* in place of the length.
- The RAM with logarithmic cost needs no primes in Lean. It is translated into a word RAM that keeps its addresses, and its numbers too, in a trie.
- In place of the space hierarchy theorem, the corollary of Theorem 7.1 uses the diagonal language of Theorem 1.2, which is shown to lie outside space *n*<sup>θ</sup> for every θ < 1 (`diagonal_notMem_DSPACE`).

To check these proofs, run `python3 check.py ram-time-in-less-space` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
