import AESIndependence.InversionColumn.Additions
import AESIndependence.InversionColumn.OneEquation
import AESIndependence.InversionColumn.Randomising

/-!
# The matrix turns scalings into additions

Let `g` be a linear map whose diagonal entry at word `o` is zero. Undo `g`, scale word `o`, and apply `g` again. Because
of the zero, word `o` ends up unchanged. The other words are mixed among themselves and pick up a linear function of
word `o`. Scaling word `o` at the start makes that function random and does not affect the mixing. So a vector that the
scalings fix, and that random additions nearly remove, is nearly orthogonal to its image.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Finset
open scoped RealInnerProductSpace

variable {F E : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : ℕ} {ρ : OrthRep (Perm (Fin a → F)) E} {o : Fin a} {ℓ : F ≃+ F} {v : Fin a → F} {f : E} {B : ℝ}

local notation "q" => (Fintype.card F : ℝ)

variable (ρ o) in
/-- The keys of all the words but `o` fix `f`. -/
def OtherKeysFix (f : E) : Prop := ∀ v : Fin a → F, v o = 0 → ρ (addKey v) f = f

omit [DecidableEq F] in
private theorem avg_lines (keys : OtherKeysFix ρ o f) (hv : v o = 0) (ζ : F ≃+ F) :
    ρ.avg ((along o ℓ ζ v).span (lines F)) f = q⁻¹ • ∑ u : F, ρ (along o ℓ ζ v (u * ·)) f := by
  refine ρ.avg_eq_mean _ (fun u => Involutions.mem_span _ ⟨u, 0, by simp⟩) (fixed_span.2 ?_)
  rintro _ ⟨w, d, rfl⟩
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft w) _ _ fun u => ?_
  have const : along o ℓ ζ v (fun _ => d) = addKey (ζ d • v) := Equiv.ext (along_apply hv _)
  have sum : (fun y => w * y + d) + (u * ·) = ((w + u) * ·) + fun _ => d := funext fun y => by
    simp only [Pi.add_apply]; ring
  rw [← ρ.mul_apply, ← Involutions.map_add, sum, Involutions.map_add, ρ.mul_apply, const, keys _ (by simp [hv])]
  rfl

/-- The map `k` below is a scaling of word `o`, seen through a map with a zero entry. -/
private theorem inner_map_le (keys : OtherKeysFix ρ o f) (scaled : (ρ.comp (onWord o ℓ)).Fixed (scalings F) f)
    (hv : v o = 0) (small : ∀ ζ, ‖ρ.avg ((along o ℓ ζ v).span (lines F)) f‖ ^ 2 ≤ B) {k : Perm (Fin a → F)}
    (φ : (Fin a → F) →ₗ[F] F) (φv : φ v = 1) (φo : φ (Pi.single o 1) ≠ 0) (α δ : F ≃+ F) (hα : ∀ z, α z = z + δ z)
    (hk : ∀ x, k x = x + δ (φ x) • v) : (q - 1) * ⟪f, ρ k f⟫ ≤ (q - 1) * B + ‖f‖ ^ 2 := by
  let ζ : F ≃+ F := (ℓ.trans ⟨Equiv.mulLeft₀ _ φo, mul_add _⟩).trans δ
  have hζ (y : F) : ζ y = δ (φ (Pi.single o 1) * ℓ y) := rfl
  let X := (along o ℓ ζ v).span (lines F)
  let n (u : F) := along o ℓ ζ v (u * ·)
  -- Scaling word `o` before and after `k` changes `k` by an addition, and gives all the additions but one.
  have sweep (u : F) (hu : u ≠ -1) : ⟪ρ (n u) f, ρ k f⟫ = ⟪f, ρ k f⟫ := by
    let s := onWord o ℓ (scale (Units.mk0 (u + 1) (mt eq_neg_of_add_eq_zero_left hu)))
    have hs (x) : s x = x + ℓ (u * ℓ.symm (x o)) • (Pi.single o 1 : Fin a → F) := funext fun j => by
      by_cases hj : j = o <;> simp [s, onWord_apply, hj, add_mul, add_comm]
    have slide : k * s = s * (n u * k) := Equiv.ext fun x => by
      simp only [Perm.mul_apply, n, along_apply hv, hk, hs, hζ, map_add φ, map_add δ, map_smul φ, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hv, mul_zero, add_zero, add_smul, mul_comm (φ (Pi.single o 1))]
      abel
    have fixed : ρ s f = f := scaled _ (scale_mem _)
    rw [ρ.inner_map_left, Involutions.inv_eq, ← ρ.mul_apply, ← ρ.inner_map_map s, ← ρ.mul_apply, ← slide, ρ.mul_apply,
      fixed]
  have total : q * ⟪ρ.avg X f, ρ k f⟫ = ⟪ρ (n (-1)) f, ρ k f⟫ + (q - 1) * ⟪f, ρ k f⟫ := by
    rw [avg_lines keys hv, real_inner_smul_left, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      sum_inner, ← add_sum_erase _ _ (mem_univ (-1)), sum_congr rfl fun u hu => sweep u (ne_of_mem_erase hu), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]
  have missing : ⟪ρ.avg X f, ρ k f⟫ - ⟪ρ (n (-1)) f, ρ k f⟫ ≤ ‖f‖ ^ 2 := by
    rw [← ρ.fixed_avg X f (n (-1)) (Involutions.mem_span _ ⟨-1, 0, by simp⟩), ← inner_sub_left, ← map_sub, sq]
    refine (real_inner_le_norm _ _).trans ?_
    rw [ρ.norm_map, ρ.norm_map, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ((ρ.isProjection X).compl.norm_le f) (norm_nonneg f)
  -- The map `k` takes these additions to others of the same kind.
  have image : ‖ρ.avg X (ρ k f)‖ ^ 2 ≤ B := by
    rw [avg_span_map ρ (along o ℓ (ζ.trans α.symm) v) id fun h => Equiv.ext fun x => ?_, Set.image_id, ρ.norm_map]
    · exact small _
    · have undo (z : F) : k (x + α.symm z • v) = k x + z • v := by
        conv_rhs => rw [← α.apply_symm_apply z, hα]
        simp only [hk, map_add, map_smul, φv, smul_eq_mul, mul_one, add_smul]
        abel
      simp only [Perm.mul_apply, along_apply hv, AddEquiv.trans_apply, undo, id, show k x o = x o by simp [hk, hv]]
  have main : ⟪ρ.avg X f, ρ k f⟫ ≤ B := by
    rw [← ρ.avg_idem, (ρ.isProjection X).isSymmetric]
    linarith [norm_sub_sq_real (ρ.avg X f) (ρ.avg X (ρ k f)), sq_nonneg ‖ρ.avg X f - ρ.avg X (ρ k f)‖, small ζ]
  linarith [mul_le_mul_of_nonneg_left main (sub_nonneg.2 (Nat.one_le_cast.2 (Fintype.card_pos (α := F))))]

/-- **Lemma 12.6.** Let `g` have a zero diagonal entry at word `o`, and let its inverse not. If the additions in the
direction of column `o` of `g` nearly remove `f`, then the scalings of word `o` nearly remove `g⁻¹ f`. -/
theorem sq_norm_avg_scalings_le (keys : OtherKeysFix ρ o f) (scaled : (ρ.comp (onWord o ℓ)).Fixed (scalings F) f)
    {g : Perm (Fin a → F)} (linear : g ∈ fieldLinearGroup F a) (zero : g (Pi.single o 1) o = 0)
    (nonzero : g⁻¹ (Pi.single o 1) o ≠ 0)
    (small : ∀ ζ, ‖ρ.avg ((along o ℓ ζ (g (Pi.single o 1))).span (lines F)) f‖ ^ 2 ≤ B) :
    ‖(ρ.comp (onWord o ℓ)).avg (scalings F) (ρ g⁻¹ f)‖ ^ 2 ≤ B + 2 / (q - 1) * ‖f‖ ^ 2 := by
  have pos : 0 < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
  have term (c : Fˣ) : ⟪ρ g⁻¹ f, ρ.comp (onWord o ℓ) (scale c) (ρ g⁻¹ f)⟫ ≤
      B + ‖f‖ ^ 2 / (q - 1) + if c = 1 then ‖f‖ ^ 2 else 0 := by
    split_ifs with hc
    · rw [hc, map_one, OrthRep.one_apply, real_inner_self_eq_norm_sq, ρ.norm_map]
      exact le_add_of_nonneg_left (add_nonneg ((sq_nonneg _).trans (small ℓ)) (by positivity))
    obtain ⟨L, rfl⟩ := linear
    let α (u : F) (hu : u ≠ 0) : F ≃+ F := (ℓ.symm.trans ⟨Equiv.mulLeft₀ u hu, mul_add u⟩).trans ℓ
    have hα (u hu z) : α u hu z = ℓ (u * ℓ.symm z) := rfl
    have hc' : (c - 1 : F) ≠ 0 := sub_ne_zero.2 fun h => hc (Units.ext h)
    have hs (x) : onWord o ℓ (scale c) x = x + α _ hc' (x o) • (Pi.single o 1 : Fin a → F) := funext fun j => by
      by_cases hj : j = o <;> simp [onWord_apply, hα, hj, sub_mul]
    rw [ρ.inner_map_left, inv_inv, OrthRep.comp_apply, ← ρ.mul_apply, ← ρ.mul_apply, add_zero, add_div' _ _ _ pos.ne',
      le_div_iff₀' pos, mul_comm B]
    let φ : (Fin a → F) →ₗ[F] F := LinearMap.proj (φ := fun _ => F) o ∘ₗ L.symm.toLinearMap
    refine inner_map_le keys scaled zero small φ ?_ nonzero (α c c.ne_zero) (α _ hc') (fun z => by simp [hα, sub_mul])
      fun x => ?_
    · show L.symm (L (Pi.single o 1)) o = 1
      simp
    · show L (onWord o ℓ (scale c) (L.symm x)) = x + α _ hc' (L.symm x o) • L (Pi.single o 1)
      rw [hs, map_add, map_smul, L.apply_symm_apply]
  rw [← (OrthRep.isProjection _ _).inner_self, scalings, OrthRep.avg_range, real_inner_smul_right, inner_sum,
    card_units_real, inv_mul_le_iff₀ pos]
  refine (sum_le_sum fun c _ => term c).trans_eq ?_
  rw [sum_add_distrib, sum_const, sum_ite_eq' univ (1 : Fˣ), ite_eq_left (mem_univ _), card_univ, nsmul_eq_mul,
    card_units_real]
  field_simp
  ring

end AESIndependence.InversionColumn
