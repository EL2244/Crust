import AESIndependence.Angles.Cosine
import AESIndependence.Angles.Functions

/-!
# First rules for cosines

A bound on a cosine says that the average over `Y` shortens every `X`-fixed vector, apart from the part that `U` fixes.
It survives enlarging `X` and `Y` and passing along a homomorphism. If it is below one, then `X` and `Y` generate `U`.
-/

noncomputable section
namespace AESIndependence
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {G H E : Type} [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U X Y X' Y' : Subgroup G} {c c' : ℝ} {f g : E}

theorem le_of_sq_le_mul {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y * x) : x ≤ y := by
  by_contra! lt
  nlinarith

theorem le_normalizer_of_commute (h : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) : Y ≤ normalizer X := fun y hy =>
  Subgroup.centralizer_le_normalizer _ fun x hx => h x hx y hy

variable [Finite G] [Finite H]

/-- A subgroup is determined by the vectors that it fixes. -/
theorem le_of_fixed (h : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (f : E),
    ρ.Fixed X f → ρ.Fixed U f) : U ≤ X := fun u hu => by
  classical
  let _ := Fintype.ofFinite G
  have fixed := h (.onFunctions G G) (.toLp 2 fun g => if g ∈ X then 1 else 0) fun x hx => PiLp.ext fun g =>
    if_congr (X.mul_mem_cancel_left (X.inv_mem hx)) rfl rfl
  have value : (if u⁻¹ * u ∈ X then 1 else 0 : ℝ) = if u ∈ X then 1 else 0 :=
    congrArg (fun f : EuclideanSpace ℝ G => f u) (fixed u hu)
  by_contra out
  simp [out] at value

theorem OrthRep.avg_sub_avg (ρ : OrthRep G E) (U : Subgroup G) (f : E) : ρ.avg U (f - ρ.avg U f) = 0 := by
  rw [map_sub, ρ.avg_idem, sub_self]

theorem OrthRep.Fixed.sub_avg {ρ : OrthRep G E} (hf : ρ.Fixed X f) (h : X ≤ U) : ρ.Fixed X (f - ρ.avg U f) :=
  hf.sub ((ρ.fixed_avg U f).mono h)

theorem OrthRep.inner_eq_avg_add (ρ : OrthRep G E) (U : Subgroup G) (f g : E) :
    ⟪f, g⟫ = ⟪ρ.avg U f, ρ.avg U g⟫ + ⟪f - ρ.avg U f, g - ρ.avg U g⟫ := by
  rw [inner_sub_left, (ρ.isProjection U).inner_sub, inner_sub_right, (ρ.fixed_avg U g).inner_avg]
  ring

namespace CosLE

/-- It is enough to look at two vectors that `U` averages to zero. -/
theorem of_inner_le (left : X ≤ U) (right : Y ≤ U) (hc : 0 ≤ c)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (f g : E),
      ρ.Fixed X f → ρ.Fixed Y g → ρ.avg U f = 0 → ρ.avg U g = 0 → ⟪f, g⟫ ≤ c * (‖f‖ * ‖g‖)) : CosLE U X Y c := by
  refine ⟨left, right, hc, fun ρ f g hf hg h0 => ?_⟩
  have bound := h ρ f _ hf (hg.sub_avg right) h0 (ρ.avg_sub_avg U g)
  have shorter : ‖g - ρ.avg U g‖ ≤ ‖g‖ := (ρ.isProjection U).compl.norm_le g
  rw [inner_sub_right, ρ.avg_eq_zero_iff.1 h0 _ (ρ.fixed_avg U g), sub_zero] at bound
  exact bound.trans (by gcongr)

theorem of_sq_norm_avg_le (left : X ≤ U) (right : Y ≤ U) (hc : 0 ≤ c)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (f : E),
      ρ.Fixed X f → ρ.avg U f = 0 → ‖ρ.avg Y f‖ ^ 2 ≤ c ^ 2 * ‖f‖ ^ 2) : CosLE U X Y c := by
  refine ⟨left, right, hc, fun ρ f g hf hg h0 => ?_⟩
  have short : ‖ρ.avg Y f‖ ≤ c * ‖f‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow]; exact h ρ f hf h0)
  rw [← hg.inner_avg, ← mul_assoc]
  exact (real_inner_le_norm _ _).trans (by gcongr)

theorem of_one_le (left : X ≤ U) (right : Y ≤ U) (hc : 1 ≤ c) : CosLE U X Y c :=
  ⟨left, right, by linarith, fun _ f g _ _ _ =>
    (real_inner_le_norm f g).trans (le_mul_of_one_le_left (by positivity) hc)⟩

theorem symm (h : CosLE U X Y c) : CosLE U Y X c :=
  of_inner_le h.right_le h.left_le h.nonneg fun ρ f g hf hg _ h0 => by
    rw [real_inner_comm, mul_comm ‖f‖]
    exact h.inner_le ρ hg hf h0

theorem swap (h : CosLE (X ⊔ Y) X Y c) : CosLE (Y ⊔ X) Y X c := sup_comm X Y ▸ h.symm

theorem mono (h : CosLE U X Y c) (hc : c ≤ c') : CosLE U X Y c' :=
  ⟨h.left_le, h.right_le, h.nonneg.trans hc, fun ρ _ _ hf hg h0 => (h.inner_le ρ hf hg h0).trans (by gcongr)⟩

/-- A cosine does not increase when the two groups are enlarged. -/
theorem enlarge (h : CosLE U X Y c) (hX : X ≤ X') (hY : Y ≤ Y') (left : X' ≤ U) (right : Y' ≤ U) : CosLE U X' Y' c :=
  ⟨left, right, h.nonneg, fun ρ _ _ hf hg => h.inner_le ρ (hf.mono hX) (hg.mono hY)⟩

theorem abs_inner_le (h : CosLE U X Y c) (ρ : OrthRep G E) (hf : ρ.Fixed X f) (hg : ρ.Fixed Y g) (h0 : ρ.avg U f = 0) :
    |⟪f, g⟫| ≤ c * (‖f‖ * ‖g‖) := by
  have opposite := h.inner_le ρ hf (hg.smul (-1)) h0
  rw [neg_one_smul, inner_neg_right, norm_neg] at opposite
  exact abs_le.2 ⟨by linarith, h.inner_le ρ hf hg h0⟩

theorem inner_le_add (h : CosLE U X Y c) (ρ : OrthRep G E) (hf : ρ.Fixed X f) (hg : ρ.Fixed Y g) :
    ⟪f, g⟫ ≤ ⟪ρ.avg U f, ρ.avg U g⟫ + c * (‖f - ρ.avg U f‖ * ‖g - ρ.avg U g‖) := by
  linarith [ρ.inner_eq_avg_add U f g, h.inner_le ρ (hf.sub_avg h.left_le) (hg.sub_avg h.right_le) (ρ.avg_sub_avg U f)]

theorem norm_avg_le (h : CosLE U X Y c) (ρ : OrthRep G E) (hf : ρ.Fixed X f) (h0 : ρ.avg U f = 0) :
    ‖ρ.avg Y f‖ ≤ c * ‖f‖ := by
  refine le_of_sq_le_mul (mul_nonneg h.nonneg (norm_nonneg f)) ?_
  rw [← (ρ.isProjection Y).inner_self, mul_assoc]
  exact h.inner_le ρ hf (ρ.fixed_avg Y f) h0

theorem map (h : CosLE U X Y c) (φ : G →* H) : CosLE (U.map φ) (X.map φ) (Y.map φ) c :=
  ⟨Subgroup.map_mono h.left_le, Subgroup.map_mono h.right_le, h.nonneg, fun ρ _ _ hf hg h0 =>
    h.inner_le (ρ.comp φ) (OrthRep.fixed_comp.2 hf) (OrthRep.fixed_comp.2 hg) (by rwa [ρ.avg_comp])⟩

/-- With `φ = MulAut.conj g`, this conjugates all three groups. -/
theorem comap (h : CosLE U X Y c) (φ : H ≃* G) :
    CosLE (U.comap φ.toMonoidHom) (X.comap φ.toMonoidHom) (Y.comap φ.toMonoidHom) c := by
  simpa only [Subgroup.comap_equiv_eq_map_symm'] using h.map φ.symm.toMonoidHom

theorem of_normalizes (h : Y ≤ normalizer X) : CosLE (X ⊔ Y) X Y 0 :=
  symm <| of_sq_norm_avg_le le_sup_right le_sup_left le_rfl fun ρ f hf h0 => by
    rw [ρ.avg_sup h, hf.avg_eq] at h0
    simp [h0]

/-- Groups that commute are at a right angle. -/
theorem of_commute (h : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) : CosLE (X ⊔ Y) X Y 0 :=
  of_normalizes (le_normalizer_of_commute h)

theorem fixed (h : CosLE U X Y c) (hc : c < 1) {ρ : OrthRep G E} (hX : ρ.Fixed X f) (hY : ρ.Fixed Y f) :
    ρ.Fixed U f := by
  have short := h.norm_avg_le ρ (hX.sub_avg h.left_le) (ρ.avg_sub_avg U f)
  rw [(hY.sub_avg h.right_le).avg_eq] at short
  have zero : ‖f - ρ.avg U f‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact ρ.avg_eq_self_iff.1 (sub_eq_zero.1 (norm_eq_zero.1 zero)).symm

/-- Two groups whose cosine in `U` is below one generate `U`. -/
theorem sup_eq (h : CosLE U X Y c) (hc : c < 1) : X ⊔ Y = U :=
  le_antisymm (sup_le h.left_le h.right_le) <|
    le_of_fixed fun _ _ hf => h.fixed hc (OrthRep.fixed_sup.1 hf).1 (OrthRep.fixed_sup.1 hf).2

end CosLE
end AESIndependence
