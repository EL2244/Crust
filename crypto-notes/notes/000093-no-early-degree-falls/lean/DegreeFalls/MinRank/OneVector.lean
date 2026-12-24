import DegreeFalls.Falls
import DegreeFalls.Guessing.Equations
import DegreeFalls.Regularity.Rename

/-!
# One kernel vector and no guess (Section 8)

With one kernel vector, the Kipnis–Shamir system is a bilinear system like any other.
-/

namespace DegreeFalls.MinRank
open Finset Λ

variable {M K r D : ℕ}

/-- If the bilinear parts are regular up to the total degree `D`, then the system for one vector has no fall there. -/
theorem not_hasDegreeFall_one_vector (h : r ≤ M) (T₀ : Matrix (Fin M) (Fin M) 𝔽₂)
    {T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂} (reg : ∀ a b, a + b = D → (bilinearParts h T).RegularUpTo a b) :
    ¬ HasDegreeFall (kipnisShamir r 1 T₀ T 0) D := by
  let e : Fin K ⊕ Fin r ≃ Unknown K r 1 := .sumCongr (.refl _) (Equiv.uniqueProd (Fin r) (Fin 1)).symm
  have same (f : Bilinears M K r) (i : Fin M) : rename e (f.form i) = copies 1 f (0, i) := by
    simp only [Bilinears.form, copies, onCopy, map_sum, map_smul, map_mul, rename_var]
    rfl
  refine ((Bilinears.regular_total reg).rename_equiv e fun _ => rfl).not_hasDegreeFall
    (fun i => rename_mem_piece (fun _ => rfl) (Bilinears.form_quadratic _ i)) fun i => ?_
  rw [same, BoolPoly.hasDegreeLE_iff]
  refine BoolPoly.supported_mono ?_ ((hasTopForms_kipnisShamir h T₀ T).rest (0, i))
  exact fun _ ht => ht.2.1

end DegreeFalls.MinRank
