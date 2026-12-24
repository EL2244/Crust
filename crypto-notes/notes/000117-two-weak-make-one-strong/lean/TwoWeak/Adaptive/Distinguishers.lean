import TwoWeak.Background.Mean
import TwoWeak.Definitions.Statistical
import Shared.LinearAlgebra.MatrixFunctions
import Shared.Quantum.Algorithms.Realization

/-! # Rules for unbounded distinguishers -/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {G X Y W H : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H]

/-- `Q` queries to `O` tell the two random elements apart with advantage at most `ε`. Security, in a finite or a compact group, is
the case in which the second is uniform. -/
def LooksLike (O : G → Op X) (Q : ℕ) (ε : ℝ) (E E' : Mean G) : Prop :=
  ∀ D : QueryAlgorithm X Bool, D.queries ≤ Q → |(E fun g => D.acceptance (O g)) - E' fun g => D.acceptance (O g)| ≤ ε

theorem acceptance_of_no_queries (D : QueryAlgorithm X Bool) (none : D.queries = 0) (O : Op X) :
    D.acceptance O = outcomeProb D.start fun z => D.output z = true := by
  rw [QueryAlgorithm.acceptance, QueryAlgorithm.prob, none, D.state_zero]

namespace LooksLike
variable {O : G → Op X} {Q : ℕ} {ε ε' : ℝ} {E E' : Mean G}

theorem mono (h : LooksLike O Q ε E E') (le : ε ≤ ε') : LooksLike O Q ε' E E' := fun D few => (h D few).trans le

/-- Security carries over to an oracle that can be simulated with `c` queries. -/
theorem of_implements [Nonempty X] (h : LooksLike O Q ε E E') {P : G → Op Y} {c Q' : ℕ} (simulates : QueryImplements O P c)
    (enough : c * Q' ≤ Q) : LooksLike P Q' ε E E' := fun D few => by
  obtain ⟨B, queries, same⟩ := D.exists_substitute simulates
  simpa only [QueryAlgorithm.acceptance, same] using h B (queries ▸ (Nat.mul_le_mul_left c few).trans enough)

/-- A distinguisher may make one query on any state, change the basis, and measure any effect. -/
theorem effect (h : LooksLike O 1 ε E E') {ψ : Ket (X × W)} (unit : IsState ψ) {φ : G → Ket H} [Nonempty H]
    (same : gram φ = gram fun g => O g ⊗ₖ (1 : Op W) *ᵥ ψ) {M : Op H} (hM : IsEffect M) :
    |(E fun g => (braket (φ g) (M *ᵥ φ g)).re) - E' fun g => (braket (φ g) (M *ᵥ φ g)).re| ≤ ε := by
  have : Nonempty X := unit.nonempty.map Prod.fst
  obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hM.posSemidef
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hM.le_one
  have split (a b a' b' : Ket H) : braket (Sum.elim a b) (Sum.elim a' b') = braket a a' + braket b b' := Fintype.sum_sum_type _
  have made : Converts O 1 (fun _ => ψ) fun g => Sum.elim (A *ᵥ φ g) (B *ᵥ φ g) :=
    (((QueryImplements.oracle O).kronecker_one W).converts fun _ => ψ).congr (fun _ _ => rfl) fun g g' => by
      rw [split, braket_mulVec_left A, braket_mulVec_left B, mulVec_mulVec _ Aᴴ, mulVec_mulVec _ Bᴴ, ← hA, ← hB,
        ← braket_add_right, ← add_mulVec, add_sub_cancel, one_mulVec]
      exact congrFun (congrFun same g) g'
  obtain ⟨D, one, prob⟩ := made.exists_algorithm unit Sum.isLeft
  have accepts (g : G) : D.acceptance (O g) = (braket (φ g) (M *ᵥ φ g)).re := by
    rw [QueryAlgorithm.acceptance, prob, hA, ← mulVec_mulVec, ← braket_mulVec_left, ← normSq_eq_re, outcomeProb_eq]
    simp [Fintype.sum_sum_type, normSq]
  simpa only [accepts] using h D one.le

/-- The bound of Theorem 4.2 implies that of Theorem 1.1. -/
theorem nine_mul_sqrt (h : LooksLike O Q ((2 * Q + 1) * (√(2 * ε) + √(2 * ε))) E E')
    (const : ∀ c : ℝ, (E fun _ => c) = E' fun _ => c) : LooksLike O Q (9 * Q * √ε) E E' := by
  obtain rfl | pos := Nat.eq_zero_or_pos Q
  · intro D none
    simp [acceptance_of_no_queries D (Nat.le_zero.1 none), const]
  · have one : (1 : ℝ) ≤ Q := by exact_mod_cast pos
    have root : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
    refine h.mono ?_
    calc (2 * Q + 1) * (√(2 * ε) + √(2 * ε)) = (2 * Q + 1) * (2 * √2) * √ε := by rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ (2 * Q + Q) * (2 * (3 / 2)) * √ε := by gcongr
      _ = 9 * Q * √ε := by ring

end LooksLike

end TwoWeak
