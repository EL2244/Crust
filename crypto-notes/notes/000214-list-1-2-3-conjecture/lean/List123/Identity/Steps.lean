import List123.Background.Saturation
import List123.Identity.Parameters

/-!
# Lowering and raising an exponent (Section 5.2)

To lower an exponent we must first differentiate. To raise one we must divide by `λ(X) + u(X)` for some flats `X`.

The paper raises an exponent in an exterior algebra. Here its differential forms are evaluated on vectors, which takes care
of the signs.
-/

noncomputable section

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ]

/-- `λ(X) + k`. -/
def factor [Arrangement K σ E] (X : Finset E) (k : ℤ) : ParamOp E σ K := ∑ e ∈ X, param e + (k : ParamOp E σ K)

variable [Fintype E] [DecidableEq E] [Arrangement K σ E] {𝒟 : Submonoid (ParamOp E σ K)} {B X Y : Finset E}

/-- **Lemma 5.1 (Lowering).** -/
theorem lower (u : E → ℤ) (a : E) (h𝒟 : ∀ v ≠ 0, const (ξ v) ∈ 𝒟) :
    generated (u + ε a) ≤ saturation 𝒟 (generated u) := by
  refine generated_le fun B hB => ?_
  -- The fraction `f_a / f_B` is a combination of the fractions `1 / f_{B - x}`.
  rw [frac_add_ε, form_mul_frac u hB.independent (hB.mem_flat a), map_sum]
  refine sum_mem fun x hx => const_smul_mem fun _ => mem_saturation.2 ⟨_, h𝒟 (dual B x) fun h => ?_, ?_⟩
  · simpa [h] using hB.independent.apply_dual hx hx
  -- Equation (5.1) gives each of them a full denominator again.
  have hv := hB.independent.vanishes_dual hx
  rw [nabla_frac u hv, θ, sum_mul]
  refine sum_mem fun e _ => ?_
  rw [mul_assoc, ← map_mul, dlog_mul_frac u hv, add_mul, ← param_smul, ← intCast_smul, ← add_smul]
  exact Submodule.smul_mem _ _ (const_smul_mem fun he => (hB.exchange hx he).frac_mem u)

/-- Euler's identity, which in the paper reads `λ(X) ω_B = ∑ ± θ_X ∧ ω_{B - x}`. -/
theorem euler (u : E → ℤ) (hB : Independent B) (g : ParamFun E σ K) :
    factor (flat B) (∑ e ∈ flat B, u e) • (g * const (frac u B)) =
      ∑ x ∈ B, g * θ u (flat B) (dual B x) * const (frac u (B.erase x)) := by
  simp only [factor, Int.cast_sum, ← sum_add_distrib, sum_smul, θ, mul_sum, sum_mul, sum_comm (s := B)]
  refine sum_congr rfl fun e he => ?_
  rw [add_smul, param_smul, intCast_smul, ← add_mul, ← partial_fractions u hB he, map_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => by rw [map_mul]; ring

/-- The consequence `θ_X ∧ θ_Y = -∑_{e ∈ X \ Y} λ_e θ_X ∧ ω_e` of `θ_X ∧ θ_X = 0`. -/
theorem θ_wedge_θ (u : E → ℤ) (hY : Y ⊆ X) {v : σ → K} (hv : Vanishes Y v) (v' : σ → K) :
    θ u X v * θ u Y v' = ∑ e ∈ X \ Y,
      (param e + (u e : ParamFun E σ K)) * const (form e)⁻¹ * θ u X ((f e ⬝ᵥ v) • v' - (f e ⬝ᵥ v') • v) := by
  have split (v) : θ u X v = θ u (X \ Y) v + θ u Y v := (sum_sdiff hY).symm
  have vanish : θ u Y v = 0 := sum_eq_zero fun e he => by simp [dlog, hv e he]
  have lin (a b : K) :
      θ u X (a • v' - b • v) = const (algebraMap K _ a) * θ u X v' - const (algebraMap K _ b) * θ u X v := by
    simp only [θ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp [dlog, div_eq_mul_inv]; ring
  calc θ u X v * θ u Y v' = θ u (X \ Y) v * θ u X v' - θ u (X \ Y) v' * θ u X v := by rw [split v, split v', vanish]; ring
    _ = _ := by
      rw [θ.eq_1 u (X \ Y), θ.eq_1 u (X \ Y), sum_mul, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by simp only [lin, dlog, div_eq_mul_inv, map_mul]; ring

/-- The claim in the proof of Lemma 5.2. If we may divide by `λ(X) + u(X)` for the flats that contain `a`, then for a basis
`B` of such a flat, `ω_B` is a combination of the `θ_X ∧ ω_C` for which `C + a` is a basis of the flat. We say this by asking
that every module `W` that contains the latter contain the former, after multiplying them all by any `g`. -/
theorem raise_claim (u : E → ℤ) (a : E) {W : Submodule (ParamOp E σ K) (ParamFun E σ K)}
    (divide : ∀ B, a ∈ flat B → ∀ g, factor (flat B) (∑ e ∈ flat B, u e) • g ∈ W → g ∈ W)
    (hB : Independent B) (ha : a ∈ flat B) (g : ParamFun E σ K)
    (h : ∀ C, a ∉ C → IsBasisOf (flat B) (insert a C) → ∀ v, Vanishes C v → g * θ u (flat B) v * const (frac u C) ∈ W) :
    g * const (frac u B) ∈ W := by
  induction B using Finset.strongInduction generalizing g with | H B ih
  apply divide B ha
  rw [euler u hB]
  refine sum_mem fun x hx => ?_
  have hv := hB.vanishes_dual hx
  obtain haY | haY := em' (a ∈ flat (B.erase x))
  -- If `a` is outside the flat `Y` spanned by `B - x`, then `B - x + a` is a basis and we are done.
  · exact h _ (mt (subset_flat ·) haY) (.complete ⟨hB.erase x, rfl⟩ hx ha haY) _ hv
  -- Otherwise use induction for `Y`, and then complete each of its bases `C + a` by the forms `e` outside `Y`.
  refine ih _ (erase_ssubset hx) (hB.erase x) haY _ fun C haC hC v' hv' => ?_
  have hCY : insert a C ⊆ flat (B.erase x) := hC.flat_eq ▸ subset_flat
  have hYX : flat (B.erase x) ⊆ flat B := fun e he => mem_flat.2 fun v hv => mem_flat.1 he v (hv.subset (erase_subset _ _))
  rw [mul_assoc g, θ_wedge_θ u hYX (vanishes_flat.2 hv), mul_sum, sum_mul]
  refine sum_mem fun e he => ?_
  obtain ⟨heX, heY⟩ := mem_sdiff.1 he
  obtain ⟨hea, heC⟩ : e ≠ a ∧ e ∉ C := by simpa using mt (hCY ·) heY
  have := h (insert e C) (by simp [haC, hea.symm]) (insert_comm e a C ▸ hC.complete hx heX heY) _
    (((vanishes_flat.2 hv).subset ((subset_insert a C).trans hCY)).eliminate hv' e)
  convert W.smul_mem (param e + (u e : ParamOp E σ K)) this using 1
  rw [add_smul, param_smul, intCast_smul, (eq_inv_mul_iff_mul_eq₀ (form_ne_zero e)).2 (frac_eq_insert u heC).symm, map_mul]
  ring

/-- **Lemma 5.2 (Raising).** -/
theorem raise (u : E → ℤ) (a : E) (h𝒟 : ∀ B, a ∈ flat B → factor (flat B) (∑ e ∈ flat B, u e) ∈ 𝒟) :
    generated u ≤ saturation 𝒟 (generated (u + ε a)) := by
  refine generated_le fun B hB => ?_
  rw [← one_mul (const _)]
  refine raise_claim u a (fun B ha _ => mem_saturation_of_smul (h𝒟 B ha)) hB.independent (hB.mem_flat a) 1 ?_
  -- If `C + a` is a basis, then `θ_E ∧ ω_C` is a derivative of `f_a / f_{C + a}`.
  rw [hB.flat_eq]
  intro C haC (hC : IsBasis _) v hv
  rw [one_mul, ← nabla_frac u hv, frac_eq_insert u haC, ← frac_add_ε]
  exact le_saturation (Submodule.smul_mem _ _ (hC.frac_mem _))

end List123
