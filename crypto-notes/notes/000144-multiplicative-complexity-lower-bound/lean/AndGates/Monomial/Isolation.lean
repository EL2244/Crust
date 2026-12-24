import AndGates.Monomial.Conjugates
import AndGates.Monomial.Moore
import Shared.LinearAlgebra.CauchyBinet

/-!
# One surviving window makes the form nonzero (Lemma 3.8)

The form `M_(r,β)` is a sum of `n` determinants, one for each window. This sum makes sense for all sequences, and it is
multilinear. So to show that it is not zero on `V`, we may evaluate it at vectors of `extension V`.
-/

noncomputable section

namespace AndGates.Monomial

open Finset

variable {n r : ℕ} {L : BinaryField n}

/-- The values of `r` sequences on the window `W_j`. -/
def window (w : Fin r → ℤ → L) (j : ℤ) : Matrix (Fin r) (Fin r) L := .of fun l i => w i (j + l.val)

/-- The right side of equation (3.1). -/
def windowSum (β : L) (w : Fin r → ℤ → L) : L := ∑ j ∈ range n, β ^ 2 ^ j * (window w j).det

/-- Equation (3.1): the trace is the sum of the conjugates, and conjugation rotates the window. -/
theorem windowSum_conjugates (β : L) (a : Fin r → L) :
    windowSum β (fun i => conjugates (a i)) = algebraMap 𝔽₂ L (mooreForm β a) := by
  rw [mooreForm, FiniteField.algebraMap_trace_eq_sum_pow, L.finrank_eq, Nat.card_zmod]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← σ_pow_apply j (moore a).det]
  refine congrArg _ (Eq.trans (congrArg _ (Matrix.ext fun l i => ?_)) ((σ ^ j : L ≃ₐ[𝔽₂] L).toAlgHom.map_det _).symm)
  rw [window, Matrix.of_apply, conjugates_add, conjugates, zpow_natCast, zpow_natCast, σ_pow_apply l]
  rfl

/-- A multilinear form that is zero on `V` is zero on its extension. -/
theorem windowSum_eq_zero {β : L} {V : Submodule 𝔽₂ L} (zero : ∀ a : Fin r → L, (∀ i, a i ∈ V) → mooreForm β a = 0)
    {w : Fin r → ℤ → L} (mem : ∀ i, w i ∈ extension V) : windowSum β w = 0 := by
  have := Fintype.ofFinite V
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun L).1 (mem i)
  have expand (j : ℤ) :
      (window w j).det = ∑ a : Fin r → V, (window (fun i => conjugates (a i).val) j).det * ∏ i, c i (a i) := by
    refine Eq.trans (congrArg _ (Matrix.ext fun l i => ?_))
      (Matrix.det_mul_eq_sum_fun (.of fun (l : Fin r) (v : V) => conjugates v.val (j + l.val)) (.of fun v i => c i v))
    simp [window, ← hc i, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  calc windowSum β w = ∑ a : Fin r → V, windowSum β (fun i => conjugates (a i).val) * ∏ i, c i (a i) := by
        simp only [windowSum, expand, mul_sum, sum_mul, mul_assoc]
        exact sum_comm
    _ = 0 := by simp [windowSum_conjugates, zero]

/-- **Lemma 3.8.** If one window can be isolated, then `M_(r,β)` is not identically zero on `V`. -/
theorem Isolable.exists_mooreForm_ne_zero {V : Submodule 𝔽₂ L} (h : Isolable n r (extension V)) {β : L} (hβ : β ≠ 0) :
    ∃ a : Fin r → L, (∀ i, a i ∈ V) ∧ mooreForm β a ≠ 0 := by
  obtain ⟨w, mem, independent, kills⟩ := h
  have survives : (window w 0).det ≠ 0 := by
    rw [← Matrix.isUnit_iff_det_ne_zero, ← Matrix.linearIndependent_cols_iff_isUnit]
    simp only [window, zero_add]
    exact independent
  have killed (j : ℕ) (lt : j ∈ range n) (pos : j ≠ 0) : β ^ 2 ^ j * (window w j).det = 0 := by
    obtain ⟨i, zeros⟩ := kills j (by omega) (by simpa using lt)
    rw [Matrix.det_eq_zero_of_column_eq_zero i fun l => zeros (j + l.val) (by omega) (by omega), mul_zero]
  by_contra! zero
  have := windowSum_eq_zero zero mem
  rw [windowSum, sum_eq_single_of_mem 0 (mem_range.2 L.pos) killed] at this
  simp [hβ, survives] at this

end AndGates.Monomial
