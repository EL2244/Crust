import MaskedHiding.JuntaInfluence
open Finset Classical
open scoped InnerProductSpace
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Pt Val : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype Pt] [Fintype Val]
  [Nonempty Val] [FiniteDimensional ℂ W]

theorem sum_swap_upd (x : Pt) (G : (Pt → Val) → (Pt → Val) → ℂ) :
    ∑ h, ∑ y, G h (Function.update h x y) = ∑ h, ∑ y, G (Function.update h x y) h := by
  have i : Function.Involutive fun p : (Pt → Val) × Val => (Function.update p.1 x p.2, p.1 x) :=
    fun p => by simp
  have := Equiv.sum_comp i.toPerm fun p => G p.1 (Function.update p.1 x p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  simpa using this.symm

def avg (x : Pt) : ((Pt → Val) → W) →ₗ[ℂ] ((Pt → Val) → W) :=
  (Fintype.card Val : ℂ)⁻¹ • ∑ y, LinearMap.funLeft ℂ W fun h => Function.update h x y
theorem avg_apply (x : Pt) (Φ : (Pt → Val) → W) :
    avg x Φ = (Fintype.card Val : ℂ)⁻¹ • ∑ y, fun h => Φ (Function.update h x y) := by
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply]; rfl
def lap : ((Pt → Val) → W) →ₗ[ℂ] ((Pt → Val) → W) := ∑ x, (LinearMap.id - avg x)

theorem lap_deg (c : ℕ) : ∀ Φ ∈ Deg (W := W) (Pt := Pt) (Val := Val) (c + 1),
    lap Φ - (c : ℂ) • Φ ∈ Deg c := by
  refine Deg.lin (lap (W := W) (Pt := Pt) (Val := Val) - (c : ℂ) • LinearMap.id) fun S Φ hS hJ => ?_
  have n : (Fintype.card Val : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have out : ∀ x, x ∉ S → Φ - avg x Φ = 0 := fun x hx => by
    have : ∀ y, (fun h => Φ (Function.update h x y)) = Φ := fun y => funext fun h =>
      hJ _ _ fun z hz => Function.update_of_ne (by rintro rfl; exact hx hz) _ _
    simp only [avg_apply, this, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ n, one_smul, sub_self]
  have e : (lap (W := W) (Pt := Pt) (Val := Val) - (c : ℂ) • LinearMap.id : _ →ₗ[ℂ] _) Φ
      = ((S.card : ℂ) - c) • Φ - ∑ x ∈ S, avg x Φ := by
    simp only [lap, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← sum_subset (subset_univ S) fun x _ hx => out x hx, sum_sub_distrib, sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, sub_smul]
    abel
  rw [e]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun x hx => ?_)
  · by_cases k : S.card = c
    · simp [k]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, by omega, hJ⟩)
  · rw [avg_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => Submodule.subset_span
      ⟨S.erase x, ?_, hJ.upd x y⟩)
    have := card_erase_lt_of_mem hx; omega

theorem lap_inner (u v : (Pt → Val) → W) : ∑ h, ⟪u h, lap v h⟫_ℂ = ∑ x, (∑ h, ⟪u h, v h⟫_ℂ
    - (Fintype.card Val : ℂ)⁻¹ * ∑ h, ∑ y, ⟪u h, v (Function.update h x y)⟫_ℂ) := by
  simp only [lap, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply, Finset.sum_apply,
    Pi.sub_apply, avg_apply, Pi.smul_apply, inner_sum, inner_sub_right, inner_smul_right]
  rw [sum_comm]; simp only [sum_sub_distrib, ← mul_sum]

theorem infl_sum (c : ℕ) (Φ : (Pt → Val) → W) (hΦ : Φ ∈ Deg (c + 1)) :
    ∑ x, infl x Φ ≤ 2 * c * nn Φ := by
  let e := WithLp.linearEquiv 2 ℂ ((Pt → Val) → W)
  have ip : ∀ u v : PiLp 2 fun _ : Pt → Val => W,
      ⟪u, (e.symm.toLinearMap ∘ₗ lap ∘ₗ e.toLinearMap) v⟫_ℂ = ∑ h, ⟪e u h, lap (e v) h⟫_ℂ :=
    fun u v => by rw [PiLp.inner_apply]; rfl
  have key := filt_le (V := PiLp 2 fun _ : Pt → Val => W) (e.symm.toLinearMap ∘ₗ lap ∘ₗ e.toLinearMap)
    (fun u v => by
      rw [← inner_conj_symm, ip, ip, lap_inner, lap_inner]
      simp only [map_sum, map_sub, map_mul, inner_conj_symm, map_inv₀, map_natCast]
      exact sum_congr rfl fun x _ => by rw [sum_swap_upd x fun t t' => ⟪e u t, e v t'⟫_ℂ])
    (fun c => (Deg c).comap e.toLinearMap)
    (fun v hv => by
      have : e v ∈ Deg 0 := hv
      simp only [Deg, Nat.not_lt_zero, false_and, exists_false, Set.setOf_false,
        Submodule.span_empty, Submodule.mem_bot] at this
      exact e.map_eq_zero_iff.mp this)
    (fun c v hv => Deg.mono (Nat.le_succ c) hv) (fun c v hv => lap_deg c _ hv) (c + 1) (e.symm Φ) hΦ
  rw [ip, lap_inner, PiLp.norm_sq_eq_of_L2] at key
  have nsq : ∀ y : W, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  have ei : ∀ x, infl x Φ = 2 * (∑ h, ⟪Φ h, Φ h⟫_ℂ - (Fintype.card Val : ℂ)⁻¹ *
      ∑ h, ∑ y, ⟪Φ h, Φ (Function.update h x y)⟫_ℂ).re / Fintype.card (Pt → Val) := by
    intro x
    have a := swap_upd x fun _ t => ‖Φ t‖ ^ 2
    simp only [infl, norm_sub_sq (𝕜 := ℂ), E_add, E_sub, a, E_const, E_mul]
    rw [show ((Fintype.card Val : ℂ))⁻¹ = ((Fintype.card Val : ℝ)⁻¹ : ℝ) by simp, Complex.sub_re,
      Complex.re_ofReal_mul]
    simp only [E_unif, Complex.re_sum, nsq, RCLike.re_to_complex, ← sum_div]
    ring
  simp only [ei, ← sum_div, ← mul_sum, nn, E_unif, ← Complex.re_sum]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [LinearEquiv.apply_symm_apply] at key
  push_cast at key
  have : ∀ h, ‖(e.symm Φ) h‖ = ‖Φ h‖ := fun _ => rfl
  simp only [this] at key
  linarith
end MaskedHiding
