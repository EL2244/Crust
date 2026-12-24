import Shared.Quantum.Mixed.Channels
import Shared.Probability.Basic

/-!
# A measurement as a classical random process

A classical machine with unlimited time can keep a description of a quantum state, and imitate a measurement by drawing
the outcome and computing the state that is left. Any linear function of the result has the right mean.
-/

noncomputable section
namespace OneQuantumParty.NormalForm
open Matrix Shared.Quantum
open scoped ComplexOrder
variable {A α : Type} [Fintype A] {F : Op A → ℝ}

theorem _root_.IsLinearMap.sum [Fintype α] {V : Type} [AddCommMonoid V] [Module ℝ V] {F : α → V → ℝ}
    (h : ∀ a, IsLinearMap ℝ (F a)) : IsLinearMap ℝ fun v => ∑ a, F a v := by
  simpa [Finset.sum_fn] using (∑ a, (h a).mk').isLinear

/-- A linear function of the state after a quantum operation is a linear function of the state before it. -/
theorem _root_.IsLinearMap.comp_kraus (h : IsLinearMap ℝ F) {Φ : Op A → Op A} (hΦ : HasKraus Φ) :
    IsLinearMap ℝ fun σ => F (Φ σ) :=
  ⟨by simp [hΦ.map_add, h.map_add], by simp [hΦ.map_real_smul, h.map_smul]⟩

theorem isLinear_mul_trace (c : ℝ) : IsLinearMap ℝ fun σ : Op A => c * σ.trace.re :=
  (c • Complex.reLm ∘ₗ traceLinearMap A ℝ ℂ).isLinear

/-- The states of the register `A`. -/
abbrev State (A : Type) [Fintype A] := {σ : Op A // IsDensity σ}

variable [DecidableEq A] [Fintype α] {Φ : α → Op A → Op A} (valid : IsInstrument Φ) (σ : State A)

/-- The normalized state after the outcome `a`. It does not matter what this is if the outcome is impossible. -/
def stateAfter (a : α) : State A :=
  if h : (Φ a σ).trace.re = 0 then σ else ⟨_, isDensity_normalize ((valid.hasKraus a).posSemidef σ.2.posSemidef) h⟩

theorem trace_smul_stateAfter (a : α) : (Φ a σ).trace.re • (stateAfter valid σ a).1 = Φ a σ := by
  by_cases h : (Φ a σ).trace.re = 0
  · rw [h, zero_smul, eq_zero_of_re_trace ((valid.hasKraus a).posSemidef σ.2.posSemidef) h]
  · simp only [stateAfter, dite_eq_right h, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The law of the outcome of a measurement, together with the state that it leaves. -/
def measure : Law (α × State A) :=
  (Law.ofMass (fun a => (Φ a σ).trace.re) (fun a => re_trace_nonneg ((valid.hasKraus a).posSemidef σ.2.posSemidef))
    (by rw [← Complex.re_sum, valid.sum_trace, σ.2.re_trace])).map fun a => (a, stateAfter valid σ a)

theorem ex_measure {φ : α × State A → ℝ} {F : α → Op A → ℝ} (linear : ∀ a, IsLinearMap ℝ (F a))
    (eq : ∀ a τ, φ (a, τ) = F a τ) : (measure valid σ).ex φ = ∑ a, F a (Φ a σ) := by
  simp only [measure, Law.ex_map, Law.ex_ofMass, eq]
  exact Finset.sum_congr rfl fun a _ => by rw [← smul_eq_mul, ← (linear a).map_smul, trace_smul_stateAfter]

theorem ex_measure_outcome (φ : α → ℝ) : ((measure valid σ).ex fun z => φ z.1) = ∑ a, φ a * (Φ a σ).trace.re :=
  ex_measure valid σ (fun a => isLinear_mul_trace (φ a)) fun a τ => by rw [τ.2.re_trace, mul_one]

end OneQuantumParty.NormalForm
