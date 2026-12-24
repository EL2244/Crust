import EKEX.Definitions.Attackers
import EkexMemory.Definitions.Decoding

/-! # What the fingerprints buy

Eve's help lets a reduction find only those permutations that leave the marked coordinates in place. The assumption is about all
permutations. Here is the paper's example of the step from the one to the other, in round numbers. The main theorem takes the same step,
`climb` in Fingerprint/Chain.lean, with other numbers for each mask. -/

noncomputable section
namespace EkexMemory
open Complexity Shared.Quantum EKEX

open Classical in
/-- The probability that a solver with the oracle `H` finds a permutation from `X` to its copy under `π`. The assumption bounds its mean. -/
def solves {G : GateSet} {p N : ℕ} [Modulus p] (A : Solver G p N) (H : (LongInput → Bool) → Block) (X : Code p (Fin N))
    (π : Equiv.Perm (Fin N)) : ℝ :=
  letI := Fintype.ofFinite (Idx (Code p (Fin N) × Code p (Fin N)))
  A.prob (fun _ => xorOracle H) (wiresOf (X, X.restrict π)) fun output =>
    ∃ π' : Equiv.Perm (Fin N), output = wiresOf (⇑π') ∧ X.restrict π' = X.restrict π

/-- An inverter is a solver for the permutations that move only the first `c` coordinates. It need only work at the `good` codes. -/
structure IsInverter {G : GateSet} {p N : ℕ} [Modulus p] (A : Solver G p N) (k c : ℕ) (good : Code p (Fin N) → Prop) : Prop where
  most : (randomCode p (Fin N) k).pr (¬good ·) ≤ 1 / 100
  /-- A code stays good if the first `c` coordinates are permuted among themselves, and so are the others. -/
  symmetric : ∀ X (σ : Equiv.Perm (Fin N)), good X → (∀ i : Fin N, i.val < c → (σ i).val < c) → good (X.restrict σ)
  /-- At a good code it almost certainly succeeds, with every oracle. -/
  finds : ∀ H X (π : Equiv.Perm (Fin N)), good X → (∀ i : Fin N, c ≤ i.val → π i = i) → 1 - 1 / 2 ^ 21 ≤ solves A H X π

/-- **Finding where 221 of 9335 coordinates go costs a factor 2⁵⁷⁹.** An inverter of 2³⁴¹ gates for the permutations that leave them in
place gives a circuit of 2⁹²⁰ gates that solves code equivalence. Guessing would cost a factor 2¹⁴⁵⁵, even with Grover's search. -/
def FingerprintsWork : Prop :=
  ∀ G (A : Solver G 53 9335) good, IsInverter A 4618 (9335 - 221) good → A.gates ≤ 2 ^ 341 → ¬PCE G 53 9335 4618 920

end EkexMemory
