import AESIndependence.InversionColumn.Notation
import AESIndependence.Rounds.Layers

/-!
# Reduction to one word and one torus

Inversion shrinks by a factor `θ` whatever the scalings do not fix. So the second layer of S-boxes shrinks everything
but the vectors that the torus fixes, and the first layer shrinks everything but the slow part of any one of its words.
What is left is the angle between these two. The paper turns the slow part into a projection on a larger space. We have
no need to, since `Damps.at_angle` allows any contraction.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {F E : Type} [Field F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a t : ℕ} {θ : ℝ}

/-! ## The slow part of inversion -/

section
variable (ρ : OrthRep (Perm F) E)

theorem slowPart_apply (f : E) : slowPart ρ f = ρ.keyed [inversion F] (ρ.avg (scalings F) f) := rfl

theorem avg_scalings_keyed (f : E) : ρ.avg (scalings F) (ρ.keyed [inversion F] f) = slowPart ρ f := by
  simp only [slowPart_apply, ρ.keyed_single, ← ρ.avg_comm scalings_normalize, ρ.avg_map_comm inversion_normalizes]

theorem norm_slowPart_le (f : E) : ‖slowPart ρ f‖ ≤ ‖f‖ :=
  (ρ.norm_keyed_le [inversion F] _).trans ((ρ.isProjection (scalings F)).norm_le f)

theorem inner_slowPart (f g : E) : ⟪slowPart ρ f, g⟫ = ⟪f, slowPart ρ g⟫ := by
  rw [slowPart_apply, ρ.inner_keyed, inversion_inv, (ρ.isProjection _).isSymmetric, avg_scalings_keyed]

theorem damps_slowPart (h : Damps (ρ.keyed [inversion F]) (ρ.avg (scalings F)) θ) :
    Damps (ρ.keyed [inversion F]) (slowPart ρ) θ := fun f => by
  have fast := h.sq_norm_le (f := f - ρ.avg (scalings F) f) (by rw [map_sub, ρ.avg_idem, sub_self])
  have slow := pow_le_pow_left₀ (norm_nonneg _) (ρ.norm_keyed_le [inversion F] (ρ.avg (scalings F) f)) 2
  rw [(ρ.isProjection _).sq_norm_sub] at fast
  rw [(ρ.isProjection _).sq_norm_map (P := ρ.avg (scalings F)) (avg_scalings_keyed ρ) f, slowPart_apply]
  linarith [mul_le_mul_of_nonneg_left slow (sq_nonneg θ)]

end

theorem tuples_onWord (o : Fin a) (ℓ : F ≃+ F) : ((tuples (Fin a → F) t).comp (onWord o ℓ)).EmbedsIn (tuples F t) := by
  refine .trans ⟨Unit, inferInstance, fun _ => tuples _ t (onPart o (ℓ.toEquiv : Perm F)⁻¹), fun _ π f => ?_,
    fun f => by simp⟩ (tuples_onPart o)
  have eq : onWord o ℓ π = onPart o ((ℓ.toEquiv : Perm F) * π * (ℓ.toEquiv : Perm F)⁻¹) := rfl
  simp only [OrthRep.comp_apply, ← OrthRep.mul_apply, eq, ← map_mul, mul_assoc, inv_mul_cancel_left]

/-! ## The two layers of S-boxes -/

/-- The keys around the first layer, run backwards, shrink a vector at least as much as those around one of its
S-boxes. -/
theorem norm_first_layer_le (ρ : OrthRep (Perm (Fin a → F)) E) {S : Fin a → Perm F} {o : Fin a} {ℓ : F ≃+ F} {c : F}
    (hS : ∀ x, S o x = ℓ x⁻¹ + c) {f : E} (hf : ρ.Fixed (translations _) f) :
    ‖ρ.keyed [(layer S)⁻¹] f‖ ≤ ‖(ρ.comp (onWord o ℓ)).keyed [inversion F] f‖ := by
  have word : (ρ.comp (onWord o ℓ)).Fixed (translations F) f := by
    rintro _ ⟨u, rfl⟩
    refine hf _ ⟨Pi.single o (ℓ u), Equiv.ext fun x => funext fun j => ?_⟩
    by_cases hj : j = o <;> simp [onWord_apply, hj]
  let g : Perm (Fin a → F) := addKey (fun _ => -c) * layer S
  have le : (after (inversion F) (translations F)).map (onWord o ℓ) ≤ after g⁻¹ (translations _) := by
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨u, hu⟩ := mem_after.1 hπ
    have value (x : F) : π x⁻¹ = (x + u)⁻¹ := inv_eq_iff_eq_inv.1 (congrArg (fun p : Perm F => p x) hu).symm
    refine mem_after.2 ⟨Pi.single o u, ?_⟩
    rw [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
    ext x j
    by_cases hj : j = o <;> simp [g, onWord_apply, hj, hS, value]
  have absorb : ρ (layer S)⁻¹ f = ρ g⁻¹ f := by rw [mul_inv_rev, ρ.mul_apply, hf _ (inv_mem (addKey_mem _))]
  rw [OrthRep.keyed_single, OrthRep.keyed_single, hf.avg_eq, word.avg_eq, absorb, ← OrthRep.map_avg_after,
    ← OrthRep.map_avg_after, OrthRep.norm_map, OrthRep.norm_map, OrthRep.avg_comp]
  exact ρ.norm_avg_anti le f

/-- An affine map after the inversion makes no difference to the key that follows it. -/
theorem mixes_of_inversionThenAffine {S : Perm F} (hS : IsInversionThenAffine S)
    (word : Mixes [inversion F] t (scalings F) θ) : Mixes [S] t (scalings F) θ := fun f => by
  obtain ⟨ℓ, c, h⟩ := hS
  rw [show S = addKey c * (ℓ.toEquiv : Perm F) * inversion F from Equiv.ext h,
    OrthRep.keyed_mul_left _ (mul_mem (Subgroup.le_normalizer (addKey_mem c)) (linear_normalizes ℓ)), OrthRep.norm_map]
  exact word f

omit [Fintype F] in
theorem torus_normalizes (M : (Fin a → F) ≃+ (Fin a → F)) :
    torus M ≤ normalizer (translations (Fin a → F)) := fun g hg => by
  obtain ⟨d, hd, eq⟩ := mem_each.1 (mem_after.1 hg)
  have diagonal : layer d ∈ normalizer (translations (Fin a → F)) :=
    linear_normalizes ⟨layer d, fun x y => funext fun i => by
      obtain ⟨c, hc⟩ := hd i
      show d i (x i + y i) = d i (x i) + d i (y i)
      simp only [← hc, scale_apply, mul_add]⟩
  rwa [eq, Subgroup.mul_mem_cancel_right _ (inv_mem (linear_normalizes M)),
    Subgroup.mul_mem_cancel_left _ (linear_normalizes M)] at diagonal

/-- **Lemma 12.1.** Three keys mix a column with the factor `Λ` that Lemma 8.2(e) gives for `θ` and `μ₂`. -/
theorem TorusBound.mixes [DecidableEq F] {μ Λ : ℝ} (h : TorusBound F a t μ) (ha : 0 < a)
    {M : (Fin a → F) ≃+ (Fin a → F)} (linear : IsFieldLinear M) (mds : IsMDS M) {S S' : Fin a → Perm F}
    (hS : ∀ i, IsInversionThenAffine (S i)) (hS' : ∀ i, IsInversionThenAffine (S' i))
    (word : Mixes [inversion F] t (scalings F) θ) (hθ : θ ^ 2 ≤ 1) (hμ : 0 < μ) (hΛ : 0 < Λ)
    (root : θ ^ 2 + (1 - θ ^ 2) * μ * Λ ≤ Λ ^ 2) : Mixes (superBox S M S') t (alternatingGroup (Fin a → F)) Λ := by
  obtain ⟨o⟩ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  obtain ⟨ℓ, c, hℓ⟩ := hS o
  let ρ := tuples (Fin a → F) t
  let Y := slowPart (ρ.comp (onWord o ℓ))
  have first : Damps (ρ.keyed [(layer S)⁻¹]) (Y ∘ₗ ρ.avg (translations _)) θ := fun f => by
    rw [← ρ.keyed_avg]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_first_layer_le ρ hℓ (ρ.fixed_avg _ f)) 2).trans ?_
    refine (damps_slowPart _ (word.embedded (tuples_onWord o ℓ)) _).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left ((ρ.isProjection _).sq_norm_le f) (sq_nonneg θ)) le_rfl
  have second : Damps (ρ.keyed [layer S'] ∘ₗ ρ M.toEquiv) (ρ.avg (torus M)) θ := fun f => by
    have bound := Mixes.layer [S'] (fun i => mixes_of_inversionThenAffine (hS' i) word) hθ (tuples _ t M.toEquiv f)
    rwa [← OrthRep.map_avg_after, OrthRep.norm_map, OrthRep.norm_map] at bound
  refine .of_kernel_alternating fun f hf => ?_
  rw [superBox, OrthRep.keyed_pair, OrthRep.keyed_mul_left _ (linear_normalizes M)]
  refine first.at_angle second (ρ.inner_keyed (layer S)) (ρ.isProjection _)
    (fun w => (norm_slowPart_le _ _).trans ((ρ.isProjection _).norm_le w)) hθ hμ hΛ root ?_
  have keys := ρ.avg_comm (torus_normalizes M) (ρ.keyed [layer S] f)
  rw [(ρ.fixed_keyed [layer S] f).avg_eq] at keys
  rw [LinearMap.comp_apply, keys]
  refine h M linear mds o ℓ _ (ρ.avg_eq_self_iff.1 keys) (ρ.fixed_avg _ _) ?_
  rw [ρ.avg_comm fun g _ => normalizes_alternating g, ρ.avg_alternating_keyed, hf, map_zero, map_zero]

end AESIndependence.InversionColumn
