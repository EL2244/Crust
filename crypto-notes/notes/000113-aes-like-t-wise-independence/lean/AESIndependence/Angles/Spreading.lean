import AESIndependence.Angles.Families
import AESIndependence.Angles.Orbits

/-!
# Spreading by two groups

If `X₁` and `X₂` both spread `Z` out, and are at a wide angle to each other, then the group that they generate spreads
`Z` out. This is Step 3 of Lemma 12.3. Lemma 8.4(b) would say so for a vector that `X₁` and `X₂` fix. Any vector `f`
gives such a fixed vector in a larger space, namely its whole orbit `y ↦ y f`.
-/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The functions from `G` to `E`. One copy of `G` acts on the values and the other on the argument. -/
def OrthRep.tensorRegular [Fintype G] (ρ : OrthRep G E) : OrthRep (G × G) (PiLp 2 fun _ : G => E) where
  act.toFun g := ⟨⟨fun v => .toLp 2 fun k => ρ g.1 (v (g.2⁻¹ * k)), fun _ _ => PiLp.ext fun _ => map_add _ _ _⟩,
    fun _ _ => PiLp.ext fun _ => map_smul _ _ _⟩
  act.map_one' := by ext; simp
  act.map_mul' g h := by ext; simp [mul_assoc]
  inner_map_map g v w := Fintype.sum_equiv (Equiv.mulLeft g.2⁻¹) _ _ fun _ => ρ.inner_map_map _ _ _
  finite := have := ρ.finite; inferInstance

/-- A cosine between `Z` acting on the values and `Y` acting on both sides shows that `Y` spreads `Z` out. -/
private theorem spreads_of_cosLE [Finite G] {Z Y : Subgroup G} {c : ℝ}
    (h : CosLE (Z.map (.inl G G) ⊔ Y.map (.prod (.id G) (.id G))) (Z.map (.inl G G))
      (Y.map (.prod (.id G) (.id G))) c) :
    Spreads Z Y (c ^ 2) := by
  classical
  intro E _ _ ρ f h0
  let _ := Fintype.ofFinite G
  -- Extend a function on `Y` by zero.
  let on (v : G → E) : PiLp 2 fun _ : G => E := .toLp 2 fun k => if k ∈ Y then v k else 0
  have inner_on (v : G → E) (w : PiLp 2 fun _ : G => E) : ⟪on v, w⟫ = ∑ y : Y, ⟪v y, w y⟫ := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ Y)) (by simp) fun y => ⟪v y, w y⟫, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ Y <;> simp [on, hk]
  have on_apply (v : G → E) (y : Y) : on v y = v y := ite_eq_left y.2
  have orbit : ρ.tensorRegular.Fixed (Y.map (.prod (.id G) (.id G))) (on fun y => ρ y f) := by
    rintro _ ⟨y, hy, rfl⟩
    refine PiLp.ext fun k => show ρ y (if y⁻¹ * k ∈ Y then _ else 0) = if k ∈ Y then _ else 0 from ?_
    by_cases hk : k ∈ Y <;> simp [Y.mul_mem_cancel_left (Y.inv_mem hy), hk, ρ.mul_apply]
  have averaged : ρ.tensorRegular.Fixed (Z.map (.inl G G)) (on fun y => ρ.avg Z (ρ y f)) := by
    rintro _ ⟨z, hz, rfl⟩
    refine PiLp.ext fun k => show ρ z (if 1⁻¹ * k ∈ Y then _ else 0) = if k ∈ Y then _ else 0 from ?_
    by_cases hk : k ∈ Y <;> simp [hk, ρ.fixed_avg Z _ z hz]
  -- The values of a function that both groups fix are fixed by all the conjugates of `Z`.
  have zero : ρ.tensorRegular.avg (Z.map (.inl G G) ⊔ Y.map (.prod (.id G) (.id G))) (on fun y => ρ y f) = 0 := by
    refine (OrthRep.avg_eq_zero_iff _).2 fun w hw => (inner_on _ w).trans (Finset.sum_eq_zero fun y _ => ?_)
    refine ρ.avg_eq_zero_iff.1 (by rw [ρ.avg_map_comm (le_normalizer_conjugates (X := Z) y.2), h0, map_zero]) _ ?_
    refine OrthRep.fixed_iff_le.2 (conjugates_le.2 fun z hz x hx => ?_)
    have hx : (x, x) ∈ Z.map (.inl G G) ⊔ Y.map (.prod (.id G) (.id G)) := Subgroup.mem_sup_right ⟨x, hx, rfl⟩
    have value : ρ (x⁻¹ * z * x) (w ((x⁻¹ * 1 * x)⁻¹ * y)) = w y := congrArg (fun w : PiLp 2 fun _ : G => E => w y)
      (hw ((x, x)⁻¹ * (z, 1) * (x, x)) (mul_mem (mul_mem (inv_mem hx) (Subgroup.mem_sup_left ⟨z, hz, rfl⟩)) hx))
    rwa [mul_one, inv_mul_cancel, inv_one, one_mul] at value
  have angle := h.symm.inner_le _ orbit averaged zero
  have overlap : ⟪on fun y => ρ y f, on fun y => ρ.avg Z (ρ y f)⟫ = ‖on fun y => ρ.avg Z (ρ y f)‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_on, on_apply, (ρ.fixed_avg Z _).inner_avg]
  rw [overlap, ← mul_assoc] at angle
  have short := pow_le_pow_left₀ (norm_nonneg _) (le_of_sq_le_mul (mul_nonneg h.nonneg (norm_nonneg _)) angle) 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_on, inner_on] at short
  simp only [on_apply, real_inner_self_eq_norm_sq, ρ.norm_map, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at short
  rw [ex_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  linarith

/-- Lemma 8.4(b) for spreading. -/
theorem Spreads.sup [Finite G] {Z X₁ X₂ : Subgroup G} {p₁ p₂ e : ℝ} (h₁ : Spreads Z X₁ p₁) (h₂ : Spreads Z X₂ p₂)
    (h : CosLE (X₁ ⊔ X₂) X₁ X₂ e) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (he : e < 1) :
    Spreads Z (X₁ ⊔ X₂) ((p₁ + p₂ + 2 * √p₁ * √p₂ * e) / (1 - e ^ 2)) := by
  let diagonal : G →* G × G := .prod (.id G) (.id G)
  have same (x y : G) : diagonal y * MonoidHom.inl G G x * (diagonal y)⁻¹ = MonoidHom.inl G G (y * x * y⁻¹) :=
    Prod.ext rfl (show y * 1 * y⁻¹ = 1 by simp)
  have angle := (h₁.cosLE_map _ _ same).sup (h₂.cosLE_map _ _ same)
    (Subgroup.map_sup X₁ X₂ diagonal ▸ h.map diagonal) he
  rw [← Subgroup.map_sup, Real.sq_sqrt hp₁, Real.sq_sqrt hp₂] at angle
  have e0 := h.nonneg
  have gap : 0 < 1 - e ^ 2 := by nlinarith
  exact (spreads_of_cosLE angle).mono (Real.sq_sqrt (by positivity)).le

end AESIndependence
