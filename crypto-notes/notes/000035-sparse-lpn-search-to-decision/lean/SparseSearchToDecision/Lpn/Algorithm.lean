import SparseSearchToDecision.Lpn.Reading
import SparseSearchToDecision.Lpn.Selection

/-!
# The algorithm (Section 6.3)

From the inside out: the distinguisher `D` is made to reject small covers (`rejectCovers`), and becomes a predictor
(`predictor`). A vote over many runs of the predictor on the same lists is a test (`test`), and a test reads a candidate
for the key (`readKey`). The solver does this for every value of the advice, always on the same samples, and selects the
best candidate (`selectFrom`).
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography

variable {α : Type} {n m k M m' : ℕ}

/-- The advice: the hybrid, the target, the written samples, the sensitive position, and the bits of `ξ` and of the key
on which the test depends. -/
abbrev Advice (n m k L : ℕ) : Type :=
  Fin m × Tuple n k × Table (Fin (m - 1)) (Sample n k) L × Fin n ×
    Table (Fin n) F2 (2 * k * L) × Table (Fin n) F2 (2 * k * L)

/-- The samples are divided into batches of `m K`. A batch gives each input of the predictor a list of `K` samples. -/
def batches (m K : ℕ) (Z : Fin M → α) (batch : Fin (M / (m * K))) : Fin (m - 1) → Fin K → α :=
  blocks (Nat.mul_le_mul_right K (Nat.sub_le m 1)) (blocks (Nat.div_mul_le_self M (m * K)) Z batch)

theorem iid_map_batches (μ : Law α) (m K : ℕ) :
    (μ.iid (Fin M)).map (batches m K) = (lists μ (Fin (m - 1)) (Fin K)).iid (Fin (M / (m * K))) := by
  rw [lists, ← iid_map_blocks μ (Nat.mul_le_mul_right K (Nat.sub_le m 1))]
  refine Eq.trans ?_ (Law.pi_map _ _).symm
  exact congrArg (·.map fun all batch => blocks (Nat.mul_le_mul_right K (Nat.sub_le m 1)) (all batch))
    (iid_map_blocks μ (Nat.div_mul_le_self M (m * K)))

/-- The candidate for the key that one value of the advice gives. -/
def candidate (b L : ℕ) (D : Samples n m k → Law F2) (advice : Advice n m k L) (Z : Fin M → Sample n k) :
    Law (Str n) :=
  let (j, a, written, u, ξ, known) := advice
  let T := test (voteSize m b L) a (predictor (unif F2) (rejectCovers k L D) j a) written.domain (written.get (a, 0))
  readKey T u ξ known (batches m (listLength b L) Z)

/-- The algorithm of Theorem 6.1. -/
def solver (b L : ℕ) (D : Samples n m k → Law F2) : Samples n m' k → Law (Str n) :=
  selectFrom (Nat.mul_div_le m' 2) fun Z => Law.pi fun advice => candidate b L D advice Z

end SparseSearchToDecision.Lpn
