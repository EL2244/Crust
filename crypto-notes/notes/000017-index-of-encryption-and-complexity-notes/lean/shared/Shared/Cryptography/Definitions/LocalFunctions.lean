import Shared.Cryptography.Definitions.Attackers

/-!
# Goldreich's function and sparse LPN

The key has `n` bits. Each of `m` outputs applies a predicate to the key bits at `k` public positions. If `k` is
constant, then two random tuples are equal with noticeable probability, so the outputs cannot be pseudorandom with
negligible advantage. The decision problems are therefore assumed hard at a level `WithAdvantage ε`.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- `m` tuples of `k` positions below `n`. Under `unif (Tuples n m k)` a position may repeat within a tuple. -/
abbrev Tuples (n m k : ℕ) : Type := Fin m → Fin k → Fin n

/-- Independent uniform tuples of distinct positions. This needs `k ≤ n`; otherwise the tuples are just uniform. -/
def distinctTuples (n m k : ℕ) [NeZero n] : Law (Tuples n m k) :=
  ((unif (Fin k → Fin n)).cond Function.Injective).iid (Fin m)

variable {n m k : ℕ}

/-- Goldreich's function with the predicate `P` and the tuples `G`. -/
def localFunction (P : Str k → F2) (G : Tuples n m k) (x : Str n) : Str m := fun i => P fun j => x (G i j)

/-- Tuples drawn from `tuples` and independent outputs of the randomized predicate `P`, together with the uniform key. -/
def plantedLocal (tuples : Law (Tuples n m k)) (P : Str k → Law F2) : Law ((Tuples n m k × Str m) × Str n) :=
  tuples.bind fun G => (unif (Str n)).bind fun x => (Law.pi fun i => P fun j => x (G i j)).map fun y => ((G, y), x)

/-- The predicate of sparse LPN: the XOR of its arguments, flipped with probability `η`. For even `k`, a key and its complement
give the same samples. -/
def noisyXor (η : ℝ) (z : Str k) : Law F2 := (bernoulliBit η).map fun e => ∑ j, z j + e

end Cryptography
