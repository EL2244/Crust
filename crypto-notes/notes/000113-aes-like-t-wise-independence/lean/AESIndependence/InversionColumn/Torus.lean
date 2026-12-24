import AESIndependence.InversionColumn.Additions

/-!
# The elements of the torus, and the entries of an MDS matrix

Of the MDS property we use only that the entries of the matrix and of its inverse are not zero, and that a column has
fewer words than a word has values.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Finset

variable {F : Type} [Field F] {a : ℕ} {M : (Fin a → F) ≃+ (Fin a → F)}

/-- The element `M⁻¹ diag(c) M` of the torus. -/
def torusElement (M : (Fin a → F) ≃+ (Fin a → F)) : (Fin a → Fˣ) →* Perm (Fin a → F) :=
  .mk' (fun c => (M.toEquiv : Perm _)⁻¹ * layer (fun j => scale (c j)) * (M.toEquiv : Perm _)) fun c d => by
    simp only [Pi.mul_apply, map_mul, ← layer_mul, mul_assoc, mul_inv_cancel_left]

theorem torusElement_apply (c : Fin a → Fˣ) (x : Fin a → F) : torusElement M c x = M.symm fun j => c j * M x j := rfl

theorem torus_eq_range (M : (Fin a → F) ≃+ (Fin a → F)) : torus M = (torusElement M).range := by
  have value (c) :
      torusElement M c = (M.toEquiv : Perm _)⁻¹ * layer (fun j => scale (c j)) * (M.toEquiv : Perm _) := rfl
  refine le_antisymm (fun g hg => ?_) ?_
  · obtain ⟨d, hd, eq⟩ := mem_each.1 (mem_after.1 hg)
    choose c hc using hd
    exact ⟨c, by simp only [value, hc, eq, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]⟩
  · rintro _ ⟨c, rfl⟩
    simpa only [torus, mem_after, value, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
      layer_mem_each fun j => scale_mem (c j)

theorem torusElement_mem (c : Fin a → Fˣ) : torusElement M c ∈ torus M := torus_eq_range M ▸ ⟨c, rfl⟩

section
variable (linear : IsFieldLinear M)
include linear

theorem symm_smul (z : F) (x : Fin a → F) : M.symm (z • x) = z • M.symm x := M.injective (by simp [linear z])

theorem torusElement_linear (c : Fin a → Fˣ) : torusElement M c ∈ fieldLinearGroup F a := by
  have matrix : (M.toEquiv : Perm _) ∈ fieldLinearGroup F a := mem_fieldLinearGroup.2 ⟨map_add M, linear⟩
  have diagonal : layer (fun j => scale (c j)) ∈ fieldLinearGroup F a := mem_fieldLinearGroup.2
    ⟨fun x y => funext fun j => mul_add (c j : F) (x j) (y j),
      fun z x => funext fun j => mul_left_comm (c j : F) z (x j)⟩
  exact mul_mem (mul_mem (inv_mem matrix) diagonal) matrix

theorem symm_apply_eq_sum (x : Fin a → F) (o : Fin a) : M.symm x o = ∑ j, M.symm (Pi.single j 1) o * x j := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, symm_smul linear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end

/-- The paper's `m_j`: the weight of `c j` in the diagonal entry of `M⁻¹ diag(c) M` at word `o`. -/
def diagonalWeight (M : (Fin a → F) ≃+ (Fin a → F)) (o j : Fin a) : F := M.symm (Pi.single j 1) o * M (Pi.single o 1) j

theorem diagonal_entry (linear : IsFieldLinear M) (c : Fin a → F) (o : Fin a) :
    M.symm (fun j => c j * M (Pi.single o 1) j) o = ∑ j, diagonalWeight M o j * c j :=
  (symm_apply_eq_sum linear _ o).trans (sum_congr rfl fun j _ => by rw [diagonalWeight]; ring)

variable (mds : IsMDS M)
include mds

theorem entry_ne_zero (i j : Fin a) : M (Pi.single j 1) i ≠ 0 := fun h => by
  simpa using congrFun (mds {i} {j} rfl (Pi.single j 1) (by simp +contextual) (by simpa using h)) j

theorem symm_entry_ne_zero (i j : Fin a) : M.symm (Pi.single j 1) i ≠ 0 := fun h => by
  have zero := mds {j}ᶜ {i}ᶜ (by simp [card_compl]) (M.symm (Pi.single j 1)) (by simpa using h) (by simp +contextual)
  simpa using congrFun (congrArg M zero) j

theorem diagonalWeight_ne_zero (o j : Fin a) : diagonalWeight M o j ≠ 0 :=
  mul_ne_zero (symm_entry_ne_zero mds o j) (entry_ne_zero mds j o)

/-- The quotients of two rows of an MDS matrix are distinct, so there are fewer than `q` of them. -/
theorem lt_card_of_mds [Fintype F] (linear : IsFieldLinear M) (ha : 2 ≤ a) : a < Fintype.card F := by
  obtain ⟨r, s, hrs⟩ : ∃ r s : Fin a, r ≠ s := ⟨⟨0, by omega⟩, ⟨1, ha⟩, by simp⟩
  refine (Fintype.card_fin a).symm.trans_lt (Fintype.card_lt_of_injective_not_surjective
    (fun j => M (Pi.single j 1) r / M (Pi.single j 1) s) (fun i j eq => by_contra fun hij => ?_) fun onto => ?_)
  · have cross := (div_eq_div_iff (entry_ne_zero mds s i) (entry_ne_zero mds s j)).1 eq
    have zero := mds {r, s} {i, j} (by rw [card_pair hrs, card_pair hij])
      (M (Pi.single j 1) s • Pi.single i 1 - M (Pi.single i 1) s • Pi.single j 1) (by simp +contextual) (by
        simp only [map_sub, linear _, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_insert, mem_singleton,
          forall_eq_or_imp, forall_eq]
        exact ⟨by linear_combination cross, by ring⟩)
    exact entry_ne_zero mds s j (by simpa [hij] using congrFun zero i)
  · obtain ⟨j, hj⟩ := onto 0
    exact div_ne_zero (entry_ne_zero mds r j) (entry_ne_zero mds s j) hj

end AESIndependence.InversionColumn
