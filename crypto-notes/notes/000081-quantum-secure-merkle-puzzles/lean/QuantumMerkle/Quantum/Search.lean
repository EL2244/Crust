import QuantumMerkle.Quantum.Commutators
import QuantumMerkle.Quantum.JointState

/-! # From an operator to a bound on searching

This is the scoring argument of Section 2.4, for an algorithm that has to find something. The hidden value `ω` is held in
superposition beside the algorithm, and we follow the expectation of an operator `W` on it. The expectation starts near
`1`, a query lowers it by at most `η`, and it is near `0` once the algorithm has a correct output. -/

noncomputable section
namespace QuantumMerkle
open Matrix Cryptography Shared.Quantum
open scoped ComplexOrder
variable {Ω X Out : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X] {b : ℕ}
  {W : Op Ω} {H : Ω → X → Str b} {α η ε : ℝ}

/-- A diagonal unitary lowers an expectation by at most the norm of the commutator. -/
theorem meanIn_sub_le_meanIn_diagonal {u : Ω → ℂ} (unit : ∀ ω, ‖u ω‖ = 1) (moves : ⁅W, diagonal u⁆.opNorm ≤ η)
    (v : Ket Ω) : meanIn v W - η * normSq v ≤ meanIn (diagonal u *ᵥ v) W := by
  have unitary := isUnitary_diagonal unit
  have small : |(braket (diagonal u *ᵥ v) (⁅W, diagonal u⁆ *ᵥ v)).re| ≤ η * normSq v := by
    refine (Complex.abs_re_le_norm _).trans ((norm_star_dotProduct_mulVec_le _ _ _).trans ?_)
    rw [unitary.norm₂_mulVec, mul_assoc, ← sq, norm₂_sq]
    exact mul_le_mul_of_nonneg_right moves (normSq_nonneg v)
  rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, braket_sub_right, unitary.braket_mulVec,
    Complex.sub_re] at small
  exact sub_le_comm.1 (abs_sub_le_iff.1 small).2

/-- An operator that nearly vanishes on an event has a small expectation wherever that event is likely. -/
theorem meanIn_add_outcomeProb_le (effect : IsEffect W) {E : Ω → Prop} (vanishes : (W * proj E).opNorm ≤ ε) (v : Ket Ω) :
    meanIn v W + outcomeProb v E ≤ (1 + 2 * ε) * normSq v := by
  have small (u : Ket Ω) (short : ‖u‖₂ ≤ ‖v‖₂) : (braket u (W *ᵥ proj E *ᵥ v)).re ≤ ε * normSq v :=
    calc _ ≤ ‖v‖₂ * (ε * ‖v‖₂) := (re_braket_le _ _).trans <| mul_le_mul short
          (mulVec_mulVec v W _ ▸ l2Norm_mulVec_le_of_opNorm_le vanishes v) (norm₂_nonneg _) (norm₂_nonneg _)
      _ = _ := by rw [← norm₂_sq]; ring
  have total := outcomeProb_add_not v E
  have split := proj_mulVec_add_not E v
  have mixed := small _ (norm₂_proj_mulVec_le (fun ω => ¬E ω) v)
  rw [outcomeProb_eq_normSq v fun ω => ¬E ω] at total
  generalize (proj fun ω => ¬E ω) *ᵥ v = outside at total split mixed
  have parts : meanIn v W =
      (braket v (W *ᵥ proj E *ᵥ v)).re + (braket outside (W *ᵥ proj E *ᵥ v)).re + meanIn outside W := by
    generalize proj E *ᵥ v = inside at split
    rw [re_braket_comm outside, braket_mulVec_left, effect.posSemidef.isHermitian.eq]
    simp only [meanIn, ← split, mulVec_add, braket_add_left, braket_add_right, Complex.add_re]
    ring
  linarith [small v le_rfl, meanIn_le_normSq outside effect]

/-- If `W` starts at `1 - α`, moves by `η` in a query, and is at most `ε` wherever a given output is correct, then an
algorithm with `T` queries is correct with probability at most `α + η T + 2 ε`. -/
theorem ex_prob_correct_le {μ : Law Ω} {Correct : Out → Ω → Prop} (effect : IsEffect W)
    (start : 1 - α ≤ meanIn (lawKet μ) W) (moves : ∀ x, MovesAtMost (H · x) W η)
    (vanishes : ∀ out, (W * proj (Correct out)).opNorm ≤ ε) (A : QueryAlgorithm (X × Str b) Out) :
    (μ.ex fun ω => A.prob (standardOracle (H ω)) (Correct · ω)) ≤ α + η * A.queries + 2 * ε := by
  classical
  have query (x y v) : meanIn (signs (y ⬝ᵥ H · x) *ᵥ v) (1 - W) ≤ 1 * meanIn v (1 - W) + η * normSq v := by
    have unit (c : Str b) : ‖(bitSign (y ⬝ᵥ c) : ℂ)‖ = 1 := by simp
    simp only [meanIn_sub, meanIn_one, signs, (isUnitary_diagonal fun ω => unit (H ω x)).normSq_mulVec]
    have small := moves x (fun c => bitSign (y ⬝ᵥ c)) fun c => (unit c).le
    linarith [meanIn_sub_le_meanIn_diagonal (fun ω => unit (H ω x)) small v]
  have progress (t : ℕ) : jointMean (1 - W) (jointState μ H A t) ≤ α + η * t := by
    induction t with
    | zero =>
      rw [jointMean_start, meanIn_sub, meanIn_one, (isState_lawKet μ).normSq_eq, Nat.cast_zero]
      linarith
    | succ t ih =>
      push_cast
      linarith [jointMean_succ_le μ H A query t]
  let Ψ := jointState μ H A A.queries
  calc _ = ∑ r, outcomeProb (Ψ · r) (Correct (A.output r)) := by
        simp only [Law.ex_eq_sum_mass, ← norm_lawKet_sq, QueryAlgorithm.prob, ← outcomeProb_smul]
        exact Finset.sum_comm
    _ ≤ ∑ r, (meanIn (Ψ · r) (1 - W) + 2 * ε * normSq (Ψ · r)) := Finset.sum_le_sum fun r _ => by
        rw [meanIn_sub, meanIn_one]
        linarith [meanIn_add_outcomeProb_le effect (vanishes (A.output r)) (Ψ · r)]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_normSq_jointState, mul_one]
        exact add_le_add (progress A.queries) le_rfl

end QuantumMerkle
