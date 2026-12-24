import QuantumIdealCipher.Hybrid.Leaks
import QuantumIdealCipher.Hybrid.Experiments
import Shared.LinearAlgebra.Projections

/-! # The hybrid argument

Two experiments on the same memory give nearly the same results if a unitary on the memory nearly turns each call of
the one into the call of the other. Nothing in this folder is about ciphers or test circuits.

| File | What it shows |
|-|-|
| `Families` | Lengths and distances, for states that measurements have split into parts. |
| `Leaks` | The errors of `q` queries add up to `O(q ε + q^(3/2) η)`: `le_of_leaks`. |
| `Calls` | What has to be checked for one call: `Mirrors`. |
| `Experiments` | A distinguisher who may measure, against an oracle with a memory. | -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {Q B M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

/-- The means of comparing two experiments, with an error `ε` and a leak `η` in each query. -/
structure Comparison (D : QueryAlgorithm Q Bool) (label : Q → B) (real ideal : Experiment Q B M) (ε η : ℝ) where
  /-- Turns the memory of the real world into that of the ideal world. -/
  Ψ : Op M
  /-- The projector on the part of the real state that we understand, after the listed queries. -/
  good : List B → Op M
  /-- The states that the memory of the real world can be in. -/
  states : Set (Ket M)
  real_valid : real.IsValid
  ideal_valid : ideal.IsValid
  unitary : IsUnitary Ψ
  projection : ∀ l, IsStarProjection (good l)
  starts_good : good [] *ᵥ real.start = real.start
  starts_close : ‖ideal.start - Ψ *ᵥ real.start‖₂ ≤ ε
  inside : ∀ l a, (fun m => real.state D label l (a, m)) ∈ states
  mirrors : ∀ b l, l.length < D.queries →
    Mirrors (fun q => onlyIf (label q = b) states) Ψ (good l) (good (b :: l)) ε η (real.call l) (ideal.call l)

namespace Comparison
variable [Fintype B] {D : QueryAlgorithm Q Bool} {label : Q → B} {real ideal : Experiment Q B M} {ε η : ℝ}
  (X : Comparison D label real ideal ε η)

/-- The length of the bad part of the real state after `i` queries. -/
def bad (i : ℕ) : ℝ := normAt i fun l => real.state D label l - onMemory (X.good l) (real.state D label l)

/-- The distance from the ideal state to the image of the good part of the real state. -/
def distance (i : ℕ) : ℝ :=
  normAt i fun l => ideal.state D label l - onMemory X.Ψ (onMemory (X.good l) (real.state D label l))

theorem bad_zero : X.bad 0 = 0 := by
  rw [bad, normAt_zero, Experiment.state, ← onMemory_eq, kronecker_mulVec_tensor, one_mulVec, X.starts_good, sub_self,
    norm₂_zero]

theorem distance_zero : X.distance 0 ≤ ε := by
  refine le_of_eq_of_le ?_ X.starts_close
  simp only [distance, normAt_zero, Experiment.state, ← onMemory_eq, kronecker_mulVec_tensor, one_mulVec, X.starts_good]
  rw [← tensor_sub_right, norm₂_eq_sqrt, norm₂_eq_sqrt, normSq_tensor, D.start_isState.normSq_eq, one_mul]

/-- One query. The distinguisher's measurement before it and her unitary after it change neither `bad` nor `distance`,
because they commute with all operators on the memory. -/
theorem leaks (hε : 0 ≤ ε) (hη : 0 ≤ η) {i : ℕ} (hi : i < D.queries) :
    Leaks ε η (X.bad i) (X.distance i) (X.bad (i + 1)) (X.distance (i + 1)) := by
  let measured (E : Experiment Q B M) (j : B × (Fin i → B)) := labelled label j.1 (E.state D label (List.ofFn j.2))
  have unit : familyNorm (measured real) = 1 := (familyNorm_labelled ..).trans (X.real_valid.normAt_state D label i)
  have mirrors (j : B × (Fin i → B)) := X.mirrors j.1 (List.ofFn j.2) (List.length_ofFn.trans_lt hi)
  have inside (j : B × (Fin i → B)) (a : Q × D.Work) := labelled_mem label j.1 (X.inside (List.ofFn j.2) a)
  have square := familyNorm_le_mul hε fun j => (mirrors j).square.outer (measured real j) (inside j)
  have leak := familyNorm_le_mul hη fun j => (mirrors j).leak.outer (measured real j) (inside j)
  rw [unit, mul_one] at square leak
  simp only [onMemory_one, onMemory_mul] at square leak
  simp only [← onMemory_eq] at square leak
  have query := leaks_of_square (measured ideal) ((isUnitary_one (ι := Q × D.Work)).kronecker X.unitary)
    (fun _ => .kronecker (.one _) (X.projection _)) (fun _ => (X.real_valid.call _).onOuter)
    (fun _ => (X.ideal_valid.call _).onOuter) square leak
  have step := (D.step_isUnitary i).kronecker (isUnitary_one (ι := M))
  simp only [onMemory_eq, measured] at query
  convert query using 1
  · simp only [bad, ← familyNorm_labelled label, labelled_sub, onMemory_labelled]
  · simp only [distance, ← familyNorm_labelled label, labelled_sub, onMemory_labelled]
  · exact normAt_succ step fun j => by simp only [Experiment.state, List.length_ofFn, mulVec_sub, onMemory_comm]
  · exact normAt_succ step fun j => by simp only [Experiment.state, List.length_ofFn, mulVec_sub, onMemory_comm]

/-- The distinguisher cannot see `Ψ`, so her advantage is at most the distance from the ideal state to the image of the
whole real state. -/
theorem advantage_le :
    |real.acceptance D label - ideal.acceptance D label| ≤ X.distance D.queries + X.bad D.queries := by
  have length (f : List B → Ket ((Q × D.Work) × M)) :
      normAt D.queries (fun l => onMemory X.Ψ (f l)) = normAt D.queries f := by
    simp only [normAt, ← onMemory_eq]
    exact familyNorm_mulVec (fun _ => (isUnitary_one (ι := Q × D.Work)).kronecker X.unitary) _
  have ideal_unit := X.ideal_valid.normAt_state D label D.queries
  have real_unit := (length _).trans (X.real_valid.normAt_state D label D.queries)
  rw [normAt] at ideal_unit real_unit
  have close := abs_sum_outcomeProb_sub_le ideal_unit real_unit fun z => D.output z.1 = true
  simp only [outcomeProb_onMemory X.unitary _ fun a => D.output a = true] at close
  rw [abs_sub_comm, bad, ← length, distance, normAt, normAt]
  refine close.trans (le_of_eq_of_le (congrArg familyNorm (funext fun labels => ?_)) (familyNorm_sub_le le_rfl le_rfl))
  simp only [← onMemory_eq, mulVec_sub]
  abel

include X in
/-- **Experiments that track each other cannot be told apart.** -/
theorem close (hη : 0 < η) :
    |real.acceptance D label - ideal.acceptance D label| ≤ (D.queries + 1) * (ε + 2 * √(D.queries + 1) * η) := by
  have hε : 0 ≤ ε := (norm₂_nonneg _).trans X.starts_close
  have total := le_of_leaks (bad := X.bad) hη (fun _ => normAt_nonneg ..) X.bad_zero fun _ => X.leaks hε hη.le
  linarith [X.advantage_le, X.distance_zero]

end Comparison
end QuantumIdealCipher
