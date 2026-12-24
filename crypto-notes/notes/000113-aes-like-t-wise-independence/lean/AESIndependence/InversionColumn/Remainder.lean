import AESIndependence.Angles.TwoProjections
import AESIndependence.InversionColumn.OneEquation
import AESIndependence.InversionColumn.Reduction
import AESIndependence.InversionColumn.Torus
import AESIndependence.InversionColumn.ZeroEntry

/-!
# The torus shrinks what the quadratic additions do not fix

Take the slow part of an inversion, and subtract from it the part that the quadratic additions fix. The scalings of the
word fix what remains, and by the count of zeros random linear additions remove much of it. So it is not close to its
image under an element of the torus with a zero entry. With three or more words, these elements average as well as the
whole torus. With two words there are few of them, and we use a single one.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Finset
open scoped RealInnerProductSpace

variable {F E : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a t : ℕ} {M : (Fin a → F) ≃+ (Fin a → F)} {ρ : OrthRep (Perm (Fin a → F)) E} {o : Fin a} {ℓ : F ≃+ F} {f : E}
  {p L : ℝ}

local notation "q" => (Fintype.card F : ℝ)

omit [DecidableEq F] [CharP F 2] in
theorem OtherKeysFix.slowPart (keys : OtherKeysFix ρ o f) : OtherKeysFix ρ o (slowPart (ρ.comp (onWord o ℓ)) f) := by
  intro v hv
  have commutes : (ρ.comp (onWord o ℓ)).Intertwines (ρ.comp (onWord o ℓ)) (ρ (addKey v)) := .mk fun π w => by
    rw [OrthRep.comp_apply, ← ρ.mul_apply, ← ρ.mul_apply,
      show onWord o ℓ π * addKey v = addKey v * onWord o ℓ π from Equiv.ext fun x => onWord_add o ℓ π x hv]
  rw [slowPart_apply, commutes.keyed, commutes.avg, keys v hv]

/-- On `t`-tuples, a weighted sum has a term only for the `t` values of the word. -/
theorem hasShortSums_tuples (ζ : F ≃+ F) (v : Fin a → F) : HasShortSums (tuples (Fin a → F) t) (along o ℓ ζ v) t := by
  intro χ f occurs
  obtain ⟨x, hx⟩ : ∃ x, (tuples _ t).component (along o ℓ ζ v) χ f x ≠ 0 := not_forall.1 fun h => occurs (PiLp.ext h)
  refine ⟨univ.image fun i => ℓ.symm (x i o), card_image_le.trans (by simp), fun h zero => bitSign_injective ?_⟩
  have still (i : Fin t) : along o ℓ ζ v h (x i) = x i := funext fun j => by
    simp [along_eq, additions_apply, zero _ (mem_image_of_mem _ (mem_univ i))]
  have sign := congrArg (fun w : TupleSpace _ t => w x) ((tuples _ t).map_component (along o ℓ ζ v) χ h f)
  simp only [tuples_apply, Involutions.inv_eq, still, PiLp.smul_apply, smul_eq_mul] at sign
  exact mul_right_cancel₀ hx (by rw [← sign, bitSign_zero, one_mul])

variable (ρ o ℓ) in
/-- What we know of the paper's vector `f = (1 - P_Z) Y f*`, when `f*` has length `L`. -/
structure IsRemainder (p L : ℝ) (f : E) : Prop where
  short : ‖f‖ ≤ L
  keys : OtherKeysFix ρ o f
  scaled : (ρ.comp (onWord o ℓ)).Fixed (scalings F) f
  curved : ρ.avg (quadraticAdditions F o) f = 0
  removed : ∀ ζ v, ‖ρ.avg ((along o ℓ ζ v).span (lines F)) f‖ ^ 2 ≤ p * L ^ 2 + ‖ρ.avg (quadraticAlong o v) f‖ ^ 2

/-- **Lemma 12.5.** -/
theorem isRemainder (hq : 16 ≤ Fintype.card F) (hp : zeroChance q t ≤ p) (pos : 0 ≤ p) {f w : TupleSpace (Fin a → F) t}
    (keys : OtherKeysFix (tuples _ t) o f) (hw : slowPart ((tuples _ t).comp (onWord o ℓ)) f = w) :
    IsRemainder (tuples _ t) o ℓ p ‖f‖ (w - (tuples _ t).avg (quadraticAdditions F o) w) where
  short := ((OrthRep.isProjection _ _).compl.norm_le w).trans (hw ▸ norm_slowPart_le _ f)
  keys v hv := by
    have mem : addKey v ∈ quadraticAdditions F o := by
      rw [show addKey v = additions o fun _ => (1 : F) • v from Equiv.ext fun x => by rw [additions_smul hv]; simp]
      exact Involutions.mem_span _ (mem_quadratic.2 (.const _))
    rw [map_sub, OrthRep.fixed_avg _ _ w _ mem, ← hw, keys.slowPart v hv]
  scaled := by
    have fixed : ((tuples _ t).comp (onWord o ℓ)).Fixed (scalings F) w := by
      rw [← hw, ← avg_scalings_keyed]; exact OrthRep.fixed_avg _ _ _
    refine fixed.sub ?_
    rintro _ ⟨c, rfl⟩
    refine map_avg_span (tuples (Fin a → F) t) (additions_mul_onWord (o := o) ℓ (scale c))
      (fun h hh => mem_quadratic.2 ?_) (f := w) (fixed _ (scale_mem c))
    exact ((mem_quadratic.1 hh).comp (.mk' (fun z => ℓ (c * ℓ.symm z)) fun _ _ => by simp [mul_add]) 0).congr fun z =>
      congrArg h (add_zero _)
  curved := OrthRep.avg_sub_avg _ _ w
  removed ζ v := by
    have bound := sq_norm_avg_lines_keyed_le (ω := onWord o ℓ) along_mul_onWord (hasShortSums_tuples ζ v) hq hp pos
      (((tuples _ t).comp (onWord o ℓ)).avg (scalings F) f)
    rw [← slowPart_apply, hw, along_span_quadratic] at bound
    rw [OrthRep.sq_norm_avg_sub_avg _ quadraticAlong_le, OrthRep.sq_norm_avg_sub_avg _
      ((span_mono lines_subset_quadratic).trans (along_span_quadratic.trans_le quadraticAlong_le))]
    linarith [mul_le_mul_of_nonneg_left ((((tuples _ t).comp (onWord o ℓ)).isProjection (scalings F)).sq_norm_le f) pos]

variable (linear : IsFieldLinear M) (mds : IsMDS M)

include linear mds in
/-- A character of `Z` is trivial in the directions of a proper subspace, which a column of the torus rarely hits. -/
private theorem ex_sq_norm_avg_along_le (ha : 3 ≤ a) (hq : 2 < q) (curved : ρ.avg (quadraticAdditions F o) f = 0) :
    ((zeroEntry (diagonalWeight M o)).ex fun c => ‖ρ.avg (quadraticAlong o (torusElement M c (Pi.single o 1))) f‖ ^ 2) ≤
      1 / (q - 2) * ‖f‖ ^ 2 := by
  refine ex_sq_norm_avg_span_le _ _ fun χ occurs => ?_
  let blind := blindDirections χ (quadratic F F) fun c h hh => (mem_quadratic.1 hh).map (.mulLeft c)
  obtain ⟨j, hj⟩ : ∃ j, Pi.single j 1 ∉ blind := by
    obtain ⟨h, hh, ne⟩ := exists_ne_zero_of_avg_eq_zero curved occurs
    refine not_forall.1 fun all => ne ?_
    rw [show h = ∑ j, fun z => h z j • (Pi.single j 1 : Fin a → F) from funext fun z => by
      rw [Finset.sum_apply, ← pi_eq_sum_univ'], map_sum]
    exact sum_eq_zero fun j _ => all j _ ((mem_quadratic.1 hh).map (Pi.evalAddMonoidHom _ j))
  have hjo : o ≠ j := by
    rintro rfl
    refine hj fun h _ => by_contra fun ne => occurs (ρ.component_eq_zero _ ?_ ne)
    rw [show additions o (fun z => h z • (Pi.single o 1 : Fin a → F)) = 1 from
      Equiv.ext fun x => funext fun i => by simp +contextual [additions_apply], ρ.one_apply]
  let column : (Fin a → F) →ₗ[F] Fin a → F := ⟨⟨fun c => M.symm (c * M (Pi.single o 1)), fun _ _ => by
    rw [add_mul, map_add]⟩, fun z c => by simp only [smul_mul_assoc, symm_smul linear, RingHom.id_apply]⟩
  have hit : column (fun i => M (Pi.single j 1) i / M (Pi.single o 1) i) = Pi.single j 1 :=
    M.symm_apply_eq.2 (funext fun i => div_mul_cancel₀ _ (entry_ne_zero mds i o))
  refine le_trans (Law.pr_mono _ fun c h g hg => h _ ⟨g, hg, rfl⟩) (pr_mem_subspace_le (diagonalWeight_ne_zero mds o)
    (by simpa using ha) hq (blind.comap column) (v := fun i => M (Pi.single j 1) i / M (Pi.single o 1) i) ?_ ?_)
  · exact (diagonal_entry linear _ o).symm.trans ((congrFun hit o).trans (by simp [hjo]))
  · rwa [Submodule.mem_comap, hit]

namespace IsRemainder

variable (h : IsRemainder ρ o ℓ p L f)
include h

theorem sq_norm_le : ‖f‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg f) h.short 2

include linear

/-- Lemma 12.6 for an element of the torus. -/
theorem sq_inner_map_le {c : Fin a → Fˣ} (zero : ∑ j, diagonalWeight M o j * (c j : F) = 0)
    (nonzero : ∑ j, diagonalWeight M o j * (c j : F)⁻¹ ≠ 0) : ⟪f, ρ (torusElement M c) f⟫ ^ 2 ≤
      ((p + 2 / (q - 1)) * L ^ 2 + ‖ρ.avg (quadraticAlong o (torusElement M c (Pi.single o 1))) f‖ ^ 2) * ‖f‖ ^ 2 := by
  have pos : 0 < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
  have bound := sq_norm_avg_scalings_le h.keys h.scaled (torusElement_linear linear c)
    ((diagonal_entry linear _ o).trans zero)
    (by rw [← map_inv, torusElement_apply, diagonal_entry linear]; simpa using nonzero) fun ζ => h.removed ζ _
  rw [ρ.inner_map_right, ← h.scaled.inner_avg]
  refine (sq_inner_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_left h.sq_norm_le (by positivity : 0 ≤ 2 / (q - 1))]

include mds

/-- The first case of Lemma 12.7: three or more words. -/
theorem sq_norm_avg_le (ha : 3 ≤ a) (hq : 2 < q) (hp : 0 ≤ p) {r : ℝ} (hr : 0 ≤ r) (root : p + 6 / (q - 2) ≤ r ^ 2) :
    ‖ρ.avg (torus M) f‖ ^ 2 ≤ (gaussError q a + r) * (‖f‖ * L) := by
  have hm := diagonalWeight_ne_zero mds o
  have ha' : 3 ≤ Fintype.card (Fin a) := by simpa using ha
  have h₁ : 0 < q - 1 := by linarith
  have h₂ : 0 < q - 2 := by linarith
  have hL := (norm_nonneg f).trans h.short
  let μ := zeroEntry (diagonalWeight M o)
  have squares : (μ.ex fun c => ⟪f, ρ (torusElement M c) f⟫ ^ 2) ≤ (r * (‖f‖ * L)) ^ 2 := calc
    _ ≤ μ.ex fun c => ((p + 2 / (q - 1)) * L ^ 2 + ‖ρ.avg (quadraticAlong o (torusElement M c (Pi.single o 1))) f‖ ^ 2 +
          (if ∑ j, diagonalWeight M o j * (c j : F)⁻¹ = 0 then 1 else 0) * ‖f‖ ^ 2) * ‖f‖ ^ 2 := by
        refine μ.ex_mono_support fun c hc => ?_
        split_ifs with bad
        · refine (sq_inner_le _ _).trans ?_
          rw [ρ.norm_map, one_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
        · rw [zero_mul, add_zero]
          exact h.sq_inner_map_le linear (sum_eq_zero_of_mem_support hm ha' hq hc) bad
    _ ≤ ((p + 2 / (q - 2)) * L ^ 2 + 1 / (q - 2) * L ^ 2 + 3 / (q - 2) * L ^ 2) * ‖f‖ ^ 2 := by
        rw [Law.ex_mul_const, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_mul_const, ← Law.pr_eq]
        refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add (by gcongr; norm_num) ?_) ?_) (sq_nonneg _)
        · exact (ex_sq_norm_avg_along_le linear mds ha hq h.curved).trans
            (mul_le_mul_of_nonneg_left h.sq_norm_le (by positivity))
        · exact mul_le_mul (pr_inverse_zeroEntry_le hm ha' hq) h.sq_norm_le (sq_nonneg _) (by positivity)
    _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_right root (sq_nonneg (‖f‖ * L))
  have mean := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((μ.ex_sq_le _).trans squares)
  have gauss := sq_norm_avg_le_ex_zeroEntry hm ha' hq (ρ.comp (torusElement M)) f
  simp only [ρ.avg_comp, ← MonoidHom.range_eq_map, ← torus_eq_range, Fintype.card_fin, OrthRep.comp_apply] at gauss
  linarith [mul_le_mul_of_nonneg_left h.short (by unfold gaussError; positivity : 0 ≤ gaussError q a * ‖f‖)]

/-- The second case of Lemma 12.7: two words. -/
theorem sq_norm_avg_le_of_two (ha : a = 2) {r : ℝ} (hr : 0 ≤ r) (root : p + 2 / (q - 1) ≤ r ^ 2) :
    ‖ρ.avg (torus M) f‖ ^ 2 ≤ (1 + r) / 2 * (‖f‖ * L) := by
  subst ha
  have hm := diagonalWeight_ne_zero mds o
  have hL := (norm_nonneg f).trans h.short
  let c : Fin 2 → Fˣ := fun j => (Units.mk0 _ (hm j))⁻¹
  have zero : ∑ j, diagonalWeight M o j * (c j : F) = 0 := by simp [c, hm, CharTwo.two_eq_zero]
  have nonzero : ∑ j, diagonalWeight M o j * (c j : F)⁻¹ ≠ 0 := by
    have one : diagonalWeight M o 0 + diagonalWeight M o 1 = 1 := by
      simpa [Fin.sum_univ_two] using (diagonal_entry linear 1 o).symm
    simp [c, Fin.sum_univ_two, ← sq, ← CharTwo.add_sq, one]
  -- There is only one direction in which to add.
  have all : quadraticAdditions F o ≤ quadraticAlong o (torusElement M c (Pi.single o 1)) := by
    have other : ∀ o j : Fin 2, j ≠ o → j = o + 1 := by decide +revert
    have ne : torusElement M c (Pi.single o 1) (o + 1) ≠ 0 := fun eq => by
      have null : torusElement M c (Pi.single o 1) = 0 := funext fun j => by
        by_cases hj : j = o
        exacts [hj ▸ (diagonal_entry linear _ o).trans zero, other o j hj ▸ eq]
      simpa [torusElement_apply, entry_ne_zero mds] using congrFun (congrArg M null) o
    refine (Involutions.span_le _).2 fun g hg => ?_
    generalize torusElement M c (Pi.single o 1) = v at ne
    let ratio : (Fin 2 → F) →+ F := .mk' (· (o + 1) / v (o + 1)) fun _ _ => add_div _ _ _
    have same : additions o g = additions o fun z => ratio (g z) • v := Equiv.ext fun x => funext fun j => by
      simp only [additions_apply]
      split_ifs with hj
      exacts [rfl, by simp [ratio, other o j hj, ne]]
    rw [same]
    exact (additions o).mem_span
      (Set.mem_image_of_mem (fun (g : F → F) z => g z • v) (mem_quadratic.2 ((mem_quadratic.1 hg).map ratio)))
  have bound := h.sq_inner_map_le linear zero nonzero
  rw [le_antisymm quadraticAlong_le all, h.curved, norm_zero] at bound
  have small : ⟪f, ρ (torusElement M c) f⟫ ≤ r * (‖f‖ * L) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right root (sq_nonneg (‖f‖ * L))])
  have half := (ρ.isProjection (torus M)).sq_norm_le (f + ρ (torusElement M c) f)
  rw [map_add, ρ.avg_map (torusElement_mem c), norm_add_sq_real, norm_add_sq_real, real_inner_self_eq_norm_sq,
    ρ.norm_map] at half
  linarith [mul_le_mul_of_nonneg_left h.short (norm_nonneg f)]

end IsRemainder
end AESIndependence.InversionColumn
