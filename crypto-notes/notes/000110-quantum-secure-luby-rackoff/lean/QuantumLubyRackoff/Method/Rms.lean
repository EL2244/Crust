import Shared.Quantum.Queries.Basic
import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen

/-! # The root-mean-square norm

The errors in all three proofs are small only on average over a key. So they are measured in the norm
‖ψ‖_rms = (E ‖ψ‖²)^(1/2) of a vector that depends on the key. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum
variable {K H ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {keys : Law K} {c : ℝ}

def rms (keys : Law K) (ψ : K → Ket ι) : ℝ := √(keys.ex fun k => normSq (ψ k))

theorem rms_nonneg (keys : Law K) (ψ : K → Ket ι) : 0 ≤ rms keys ψ := Real.sqrt_nonneg _

theorem rms_sq (keys : Law K) (ψ : K → Ket ι) : rms keys ψ ^ 2 = keys.ex fun k => normSq (ψ k) :=
  Real.sq_sqrt (keys.ex_nonneg _ fun _ => normSq_nonneg _)

@[simp] theorem rms_const (ψ : Ket ι) : (rms keys fun _ => ψ) = ‖ψ‖₂ := by rw [rms, Law.ex_const, norm₂_eq_sqrt]

theorem rms_le_sqrt_mul {φ : K → Ket ι} {ψ : Ket κ} (h : (keys.ex fun k => normSq (φ k)) ≤ c * normSq ψ) :
    rms keys φ ≤ √c * ‖ψ‖₂ :=
  (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul' _ (normSq_nonneg ψ), norm₂_eq_sqrt])

theorem rms_mono {φ : K → Ket ι} {ψ : K → Ket κ} (h : ∀ k, ‖φ k‖₂ ≤ ‖ψ k‖₂) : rms keys φ ≤ rms keys ψ :=
  Real.sqrt_le_sqrt (keys.ex_mono fun k => norm₂_le_norm₂.1 (h k))

theorem rms_congr {φ : K → Ket ι} {ψ : K → Ket κ} (h : ∀ k, ‖φ k‖₂ = ‖ψ k‖₂) : rms keys φ = rms keys ψ :=
  le_antisymm (rms_mono fun k => (h k).le) (rms_mono fun k => (h k).ge)

theorem rms_le_of_forall {ψ : K → Ket ι} (h : ∀ k, ‖ψ k‖₂ ≤ c) : rms keys ψ ≤ c := by
  obtain ⟨k⟩ := keys.nonempty
  refine Real.sqrt_le_iff.2 ⟨(norm₂_nonneg _).trans (h k), keys.ex_le_const fun k => ?_⟩
  rw [← norm₂_sq]
  exact pow_le_pow_left₀ (norm₂_nonneg _) (h k) 2

/-- Minkowski's inequality. -/
theorem rms_le_add {χ : K → Ket ι} {φ : K → Ket κ} {ψ : K → Ket ν} (h : ∀ k, ‖χ k‖₂ ≤ ‖φ k‖₂ + ‖ψ k‖₂) :
    rms keys χ ≤ rms keys φ + rms keys ψ := by
  have minkowski := keys.minkowski (fun k => ‖φ k‖₂) (fun k => ‖ψ k‖₂) one_le_two
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs, norm₂_sq] at minkowski
  refine (Real.sqrt_le_sqrt (keys.ex_mono fun k => ?_)).trans minkowski
  rw [← norm₂_sq]
  exact pow_le_pow_left₀ (norm₂_nonneg _) (h k) 2

theorem rms_add_le (φ ψ : K → Ket ι) : (rms keys fun k => φ k + ψ k) ≤ rms keys φ + rms keys ψ :=
  rms_le_add fun _ => norm₂_add_le _ _

theorem rms_triangle {φ ψ : K → Ket ι} (χ : K → Ket ι) :
    (rms keys fun k => φ k - ψ k) ≤ (rms keys fun k => φ k - χ k) + rms keys fun k => χ k - ψ k :=
  rms_le_add fun _ => norm₂_triangle _ _ _

theorem abs_rms_sub_le (φ ψ : K → Ket ι) : |rms keys φ - rms keys ψ| ≤ rms keys fun k => φ k - ψ k := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add]
  constructor <;> refine rms_le_add fun k => ?_ <;> linarith [abs_le.1 (abs_norm₂_sub_le (φ k) (ψ k))]

/-- Squared norms add over the values of a control register, so a controlled operator can be bounded one value at a time. -/
theorem rms_controlled_le [Fintype H] [DecidableEq H] {T : K → H → Matrix κ ι ℂ} {ζ : Ket (H × ι)} (hc : 0 ≤ c)
    (h : ∀ w, (rms keys fun k => T k w *ᵥ fun i => ζ (w, i)) ≤ c * ‖fun i => ζ (w, i)‖₂) :
    (rms keys fun k => controlled (T k) *ᵥ ζ) ≤ c * ‖ζ‖₂ := by
  refine (rms_le_sqrt_mul (c := c ^ 2) (ψ := ζ) ?_).trans_eq (by rw [Real.sqrt_sq hc])
  simp only [normSq_eq_sum_fst, controlled_mulVec, Law.ex_sum, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← rms_sq, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ (rms_nonneg _ _) (h w) 2

/-- The Cauchy–Schwarz inequality for a sum of amplitudes. -/
theorem norm_sum_sq_le {α : Type} (s : Finset α) (f : α → ℂ) : ‖∑ a ∈ s, f a‖ ^ 2 ≤ #s * ∑ a ∈ s, ‖f a‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

end QuantumLubyRackoff
