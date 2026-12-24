import Shared.Quantum.Entropy.DataProcessing
import Shared.Quantum.Mixed.Dilation
import Shared.Quantum.Mixed.TraceDistance
import Shared.Probability.Divergence.Pinsker

/-! # Pinsker's inequality for states

Measure both states in the way that attains their trace distance, and apply the classical inequality. The factors `log 2` convert
bits to natural units. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder Kronecker
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] {ρ σ : Op ι}

/-- The divergence of the outcomes of a measurement is at most the relative entropy of the states. -/
theorem IsPOVM.klAtMost {M : α → Op ι} (hM : IsPOVM M) (hρ : IsDensity ρ) (hσ : IsDensity σ) (h : SupportedOn ρ σ) {μ ν : Law α}
    (hμ : ∀ a, μ.mass a = expectation (M a) ρ) (hν : ∀ a, ν.mass a = expectation (M a) σ) :
    KLAtMost μ ν (Real.log 2 * relativeEntropy ρ σ) := by
  classical
  have le := hM.isChannel.relativeEntropy_le hρ.posSemidef hσ.posSemidef h
  have supported := hM.isChannel.supportedOn hσ.posSemidef h
  simp only [← ofReal_expectation (hM.posSemidef _).1 hρ.isHermitian, ← ofReal_expectation (hM.posSemidef _).1 hσ.isHermitian,
    ← hμ, ← hν] at le supported
  have zero (a : α) (e : ν.mass a = 0) : μ.mass a = 0 := by
    have := supported (ket a) (funext fun b => by rw [mulVec_diagonal]; by_cases hb : b = a <;> simp [ket_apply, hb, e])
    simpa using congrFun this a
  refine ⟨fun a ha => Law.mem_support.2 (mt (zero a) (Law.mem_support.1 ha)),
    Eq.trans_le ?_ (mul_le_mul_of_nonneg_left le (Real.log_nonneg one_le_two))⟩
  rw [klDiv_eq_sum, relativeEntropy_diagonal, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases e : μ.mass a = 0
  · simp [e]
  · rw [Real.log_div e (mt (zero a) e), ← Real.logb_mul_log (x := μ.mass a) one_lt_two,
      ← Real.logb_mul_log (x := ν.mass a) one_lt_two]
    ring

/-- Pinsker's inequality. -/
theorem two_mul_traceDist_sq_le (hρ : IsDensity ρ) (hσ : IsDensity σ) (h : SupportedOn ρ σ) :
    2 * traceDist ρ σ ^ 2 ≤ Real.log 2 * relativeEntropy ρ σ := by
  obtain ⟨P, hP, e⟩ := exists_projection_eq_traceDist hρ hσ
  have effect := isEffect_of_isProjection hP
  have hM : IsPOVM fun b : Bool => cond b P (1 - P) := ⟨Bool.rec effect.le_one effect.posSemidef, by simp⟩
  have outcomes {τ : Op ι} (hτ : IsDensity τ) : ∃ μ : Law Bool, ∀ b, μ.mass b = expectation (cond b P (1 - P)) τ :=
    ⟨.ofFinset univ _ (fun b _ => expectation_nonneg (hM.posSemidef b) hτ.posSemidef) ((hM.sum_expectation τ).trans hτ.re_trace),
      fun b => (Law.mass_ofFinset ..).trans (ite_eq_left (mem_univ b))⟩
  obtain ⟨μ, hμ⟩ := outcomes hρ
  obtain ⟨ν, hν⟩ := outcomes hσ
  obtain ⟨supported, le⟩ := hM.klAtMost hρ hσ h hμ hν
  have : 2 * (μ.mass true - ν.mass true) ^ 2 ≤ _ := (two_mul_sq_pr_sub_le_klDiv supported (· = true)).trans le
  rwa [hμ, hν, Bool.cond_true, e] at this

theorem traceDist_le_sqrt_relativeEntropy (hρ : IsDensity ρ) (hσ : IsDensity σ) (h : SupportedOn ρ σ) :
    traceDist ρ σ ≤ √(Real.log 2 * relativeEntropy ρ σ / 2) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (by linarith [two_mul_traceDist_sq_le hρ hσ h]))

/-- The case of equality in Klein's inequality. -/
theorem relativeEntropy_eq_zero_iff (hρ : IsDensity ρ) (hσ : IsDensity σ) (h : SupportedOn ρ σ) : relativeEntropy ρ σ = 0 ↔ ρ = σ :=
  ⟨fun e => traceDist_eq_zero.1 (le_antisymm (by simpa [e] using traceDist_le_sqrt_relativeEntropy hρ hσ h) (traceDist_nonneg ρ σ)),
    fun e => e ▸ relativeEntropy_self ρ⟩

/-- A state with little mutual information is close to the product of its marginals. -/
theorem traceDist_le_sqrt_mutualInformation {ρ : Op (ι × κ)} (h : IsDensity ρ) :
    traceDist ρ (traceRight ρ ⊗ₖ traceLeft ρ) ≤ √(Real.log 2 * mutualInformation ρ / 2) := by
  rw [mutualInformation_eq_relativeEntropy h.posSemidef]
  exact traceDist_le_sqrt_relativeEntropy h (h.traceRight.kronecker h.traceLeft) (supportedOn_kronecker h.posSemidef)

end Shared.Quantum
