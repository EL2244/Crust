import RealLDC.Background.Matrices

/-!
# Lengths after shrinking: equation (7.1)

At one edge, each set `I` of queries has a positive semidefinite matrix `S I`, which is large in the directions that `I`
shrinks a lot. The paper leaves out the empty set. Here Lemma 7.1 gives it `S ∅ = 0`, so that its component is zero.
-/

noncomputable section

namespace RealLDC

open Finset Matrix
open scoped ComplexOrder MatrixOrder

variable {𝔽 : Type} [RCLike 𝔽] {k q : ℕ} {S S' : Finset (Fin q) → Mat 𝔽 k} {I K : Finset (Fin q)}

/-- `x* (B S I)⁻¹ x` is the squared length of `x` after the directions of the sets above `I` have been shrunk. -/
def B (S : Finset (Fin q) → Mat 𝔽 k) (I : Finset (Fin q)) : Mat 𝔽 k := 1 + ∑ L with I ⊂ L, S L

/-- `x* (T S I)⁻¹ x` is its squared length after the directions of `I` have been shrunk as well. -/
def T (S : Finset (Fin q) → Mat 𝔽 k) (I : Finset (Fin q)) : Mat 𝔽 k := B S I + S I

/-- The difference `x* (Y S I) x` measures how much of `x` lies in the component of `I`. -/
def Y (S : Finset (Fin q) → Mat 𝔽 k) (I : Finset (Fin q)) : Mat 𝔽 k := (B S I)⁻¹ - (T S I)⁻¹

theorem T_eq (S : Finset (Fin q) → Mat 𝔽 k) (I : Finset (Fin q)) : T S I = 1 + ∑ L with I ⊆ L, S L := by
  have : ({L | I ⊆ L} : Finset (Finset (Fin q))) = insert I ({L | I ⊂ L} : Finset _) := by
    ext L; by_cases h : I = L <;> simp [Finset.ssubset_iff_subset_ne, h, eq_comm (a := L)]
  rw [this, sum_insert (by simp [Finset.ssubset_iff_subset_ne]), T, B, add_assoc, add_comm (S I)]

/-! The matrices of `I` depend only on the sets that contain `I`. -/

theorem T_congr (h : ∀ L, I ⊆ L → S L = S' L) : T S I = T S' I := by
  rw [T_eq, T_eq, sum_congr rfl fun L hL => h L (mem_filter.1 hL).2]

theorem Y_congr (h : ∀ L, I ⊆ L → S L = S' L) : Y S I = Y S' I := by
  rw [Y, Y, T_congr h, B, B, sum_congr rfl fun L hL => h L (mem_filter.1 hL).2.1]

section
variable (hS : ∀ I, (S I).PosSemidef)
include hS

theorem one_le_B (I) : 1 ≤ B S I := le_add_of_nonneg_right (posSemidef_sum _ fun L _ => hS L).nonneg

theorem posDef_B (I) : (B S I).PosDef := PosDef.one.of_le (one_le_B hS I)

theorem posDef_T (I) : (T S I).PosDef := (posDef_B hS I).add_posSemidef (hS I)

theorem posSemidef_Y (I) : (Y S I).PosSemidef := (posDef_B hS I).inv_le_inv (le_add_of_nonneg_right (hS I).nonneg)

theorem T_le_B (h : I ⊂ K) : T S K ≤ B S I := by
  rw [T_eq]
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (fun L hL => ?_) fun L _ _ => (hS L).nonneg)
  exact mem_filter.2 ⟨mem_univ L, Finset.ssubset_of_ssubset_of_subset h (mem_filter.1 hL).2⟩

theorem Y_le_inv_T (h : I ⊂ K) : Y S I ≤ (T S K)⁻¹ :=
  (sub_le_self _ (posDef_T hS I).inv.posSemidef.nonneg).trans ((posDef_T hS K).inv_le_inv (T_le_B hS h))

/-- Equation (7.2). The trace of this matrix counts the directions of `I`. -/
theorem B_mul_Y (I) : B S I * Y S I = S I * (T S I)⁻¹ := by
  rw [Y, mul_sub, mul_nonsing_inv _ (posDef_B hS I).isUnit_det, sub_eq_iff_eq_add', ← add_mul, ← T,
    mul_nonsing_inv _ (posDef_T hS I).isUnit_det]

theorem tr_B_mul_Y_le_rank (I) : tr (B S I * Y S I) ≤ (S I).rank := by
  rw [B_mul_Y hS]
  refine (tr_mul_le_tr_mul (hS I) ?_).trans (tr_mul_inv_one_add_le_rank (hS I))
  exact (PosDef.one.add_posSemidef (hS I)).inv_le_inv (add_le_add (one_le_B hS I) le_rfl)

end

end RealLDC
