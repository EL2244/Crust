import AdviceCollisions.Reduction.Blanks
import Shared.LinearAlgebra.Loewner
import Shared.LinearAlgebra.SingularValues
import Shared.Probability.Concentration.Jensen
import Shared.Quantum.Mixed.Laws

/-!
# From the advice to a trace (Section 3.3, and Step 1 of Section 5.2)

Let `E` be the mean over the salt of the operator that one run applies to the advice. The best advice is an eigenvector of `E`,
and it succeeds with probability `‖E‖`. We need not find that eigenvector, because `‖E‖ ^ k ≤ tr (E ^ k)`. After this step the
advice is gone.
-/

noncomputable section
namespace AdviceCollisions
open Matrix Shared.Quantum
open scoped ComplexOrder

theorem expectation_pow_le_trace {ι : Type} [Fintype ι] [DecidableEq ι] {E ρ : Op ι} (positive : E.PosSemidef)
    (state : IsDensity ρ) {k : ℕ} (hk : k ≠ 0) : expectation E ρ ^ k ≤ (E ^ k).trace.re := by
  have le_norm : expectation ρ E ≤ E.opNorm * ρ.trace.re :=
    state.posSemidef.re_trace_mul_le_of_le_smul_one positive.isHermitian.le_opNorm_smul_one
  rw [expectation_comm, state.re_trace, mul_one] at le_norm
  exact (pow_le_pow_left₀ (expectation_nonneg positive state.posSemidef) le_norm k).trans (positive.opNorm_pow_le_re_trace hk)

namespace Adversary
variable {V Block : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] {S T k : ℕ}
  (A : Adversary V Block S T)

section OneTable
variable (table : V × Block → Option V) (filler : V × Block → V) (tag : Block → Bool)

/-- The operator `E`: the mean of a run over the salt. -/
def meanRun : Op (Fin S → Bool) := averageState (unif V) (A.run table filler tag)

theorem posSemidef_meanRun : (A.meanRun table filler tag).PosSemidef := by
  classical
  rw [meanRun, averageState_eq_sum]
  exact posSemidef_sum _ fun salt _ => ((isEffect_proj _).posSemidef.conjTranspose_mul_mul_same _).smul (Law.mass_nonneg _ salt)

theorem expectation_meanRun (ρ : Op (Fin S → Bool)) :
    expectation (A.meanRun table filler tag) ρ = (unif V).ex fun salt => expectation (A.run table filler tag salt) ρ := by
  simp only [meanRun, expectation_comm _ ρ, expectation_averageState]

end OneTable

/-- The trace of `E ^ k`. -/
def moment (k : ℕ) (table : V × Block → Option V) (filler : V × Block → V) (tag : Block → Bool) : ℝ :=
  (A.meanRun table filler tag ^ k).trace.re

theorem moment_nonneg (k : ℕ) (table : V × Block → Option V) (filler : V × Block → V) (tag : Block → Bool) :
    0 ≤ A.moment k table filler tag :=
  re_trace_nonneg ((A.posSemidef_meanRun table filler tag).pow k)

/-- **Step 1.** Whatever the advice is, the `k`-th power of the probability of success is at most the mean of `tr (E ^ k)`. -/
theorem shownSuccess_pow_le (q : ℝ) (hk : k ≠ 0) : A.shownSuccess q ^ k ≤ meanOverTables q (A.moment k) := by
  let μ := (unif (Block → Bool)).prod ((unif (V × Block → V)).prod ((blankWith V q).iid (V × Block)))
  simp only [shownSuccess, ← expectation_meanRun]
  calc _ ≤ μ.ex fun (tag, filler, table) => expectation (A.meanRun table filler tag) (A.advice (fill table filler)) ^ k :=
        Law.jensen_pow (μ := μ)
          (X := fun (tag, filler, table) => expectation (A.meanRun table filler tag) (A.advice (fill table filler)))
          (fun _ _ => expectation_nonneg (A.posSemidef_meanRun _ _ _) (A.advice_isDensity _).posSemidef) k
    _ ≤ μ.ex fun (tag, filler, table) => A.moment k table filler tag :=
        μ.ex_mono fun _ => expectation_pow_le_trace (A.posSemidef_meanRun _ _ _) (A.advice_isDensity _) hk

end Adversary
end AdviceCollisions
