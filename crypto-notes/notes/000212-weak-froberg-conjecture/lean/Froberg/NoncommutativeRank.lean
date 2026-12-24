import Froberg.NoncommutativeRank.Corners
import Froberg.NoncommutativeRank.Telescoping
/-!
# Noncommutative rank (Theorem 8.1)

Suppose that a space of linear maps shrinks no subspace by more than b dimensions. Then some ρ × ρ matrix with entries
in that space has a kernel of dimension at most ρ (b + ε). This is the transpose of the formula of Fortin and
Reutenauer, up to an arbitrarily small error ε, which disappears in the infima.

The error allows a more elementary proof than that of the appendix, and one that works over every infinite field. It
compares the least kernel dimensions of rectangular matrices of adjacent sizes.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

section
variable {σ : Type} [Fintype σ] (L : σ → M →ₗ[F] M') (T : Submodule F M)

/-- The number k(p, q): the least dimension of the kernel, on copies of `T`, of a matrix with `p` columns and `q` rows
whose entries are combinations of the maps `L i`. -/
noncomputable def leastKernel (p q : ℕ) : ℕ := ⨅ c, finrank F (cornerKernel L T c p q)

theorem leastKernel_le (p q : ℕ) (c : ℕ → ℕ → σ → F) : leastKernel L T p q ≤ dim (cornerKernel L T c p q) :=
  Nat.cast_le.2 (ciInf_le' _ c)

theorem leastKernel_attained (p q : ℕ) : ∃ c, dim (cornerKernel L T c p q) = leastKernel L T p q :=
  (ciInf_mem fun c => finrank F (cornerKernel L T c p q)).imp fun _ => congrArg Nat.cast

variable [FiniteDimensional F T]

theorem leastKernel_no_columns (q : ℕ) : (leastKernel L T 0 q : ℝ) ≤ 0 :=
  (leastKernel_le L T 0 q 0).trans <| (dim_mono (jointKernel_le _ _)).trans <| by simp [dim_supportedOn]

/-- Another row cannot increase k. -/
theorem leastKernel_add_row_le (p q : ℕ) : (leastKernel L T p (q + 1) : ℝ) ≤ leastKernel L T p q := by
  obtain ⟨c, best⟩ := leastKernel_attained L T p q
  rw [← best]
  exact (leastKernel_le L T p (q + 1) c).trans (dim_mono ((cornerKernel_add_row L T c p q).trans_le inf_le_left))

/-- Another column cannot decrease k. -/
theorem le_leastKernel_add_column (p q : ℕ) : (leastKernel L T p q : ℝ) ≤ leastKernel L T (p + 1) q := by
  obtain ⟨c, best⟩ := leastKernel_attained L T (p + 1) q
  rw [← best]
  exact (leastKernel_le L T p q c).trans (dim_mono (cornerKernel_le_add_column L T c p q))

/-- Another column increases k by at most dim T. -/
theorem leastKernel_add_column_le (p q : ℕ) : (leastKernel L T (p + 1) q : ℝ) ≤ leastKernel L T p q + dim T := by
  obtain ⟨c, best⟩ := leastKernel_attained L T p q
  rw [← best]
  exact (leastKernel_le L T (p + 1) q c).trans <| dim_le_add _ _ T (LinearMap.proj p)
    (fun φ hφ last => (cornerKernel_remove_column L T c p q).le ⟨hφ, last⟩) fun φ hφ => (mem_cornerKernel.1 hφ).1 p

/-- If no subspace shrinks by more than `b`, then a column and a row together increase k by at most `b`, except where
the mixed second difference of k is nonzero. There that difference is at least 1, because it is an integer. -/
theorem leastKernel_add_both_le [Infinite F] {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ P : Submodule F M, P ≤ T → dim P ≤ dim (lowerOnce L P) + b) (p q : ℕ) :
    let k (p q : ℕ) : ℝ := leastKernel L T p q
    k (p + 1) (q + 1) ≤ k p q + b + dim T * (k (p + 1) q + k p (q + 1) - k p q - k (p + 1) (q + 1)) := by
  intro k
  obtain ⟨c₁, best₁⟩ := leastKernel_attained L T (p + 1) q
  obtain ⟨c₂, best₂⟩ := leastKernel_attained L T p (q + 1)
  obtain ⟨c, column, row⟩ := exists_best_for_two_corners L T c₁ c₂ (p + 1) q p (q + 1)
  obtain ⟨nonneg, of_zero⟩ := corner_differences L T h c p q (k₀ := k p q) (k₁ := k (p + 1) q) (k₂ := k p (q + 1))
    (k₃ := k (p + 1) (q + 1)) (leastKernel_le L T p q c) (column.trans_eq best₁) (row.trans_eq best₂)
    (leastKernel_le L T _ _)
  obtain zero | pos := nonneg.eq_or_lt
  · linarith [of_zero zero.ge, mul_le_mul_of_nonneg_left nonneg (dim_nonneg T)]
  · have one_le : k p q + k (p + 1) (q + 1) + 1 ≤ k (p + 1) q + k p (q + 1) := by
      simp only [k] at pos ⊢
      exact_mod_cast pos
    have crude : k (p + 1) (q + 1) ≤ k p q + dim T :=
      (leastKernel_add_row_le L T _ q).trans (leastKernel_add_column_le L T p q)
    linarith [mul_le_mul_of_nonneg_left one_le (dim_nonneg T)]
end

/-- **Theorem 8.1.** Here `lowerOnce L P` is the sum of the images of `P` under the maps `L i`, and `matrixOf c L`
is the matrix ∑ᵢ cᵢ ⊗ Lᵢ. The second differences of k telescope, so the exceptions above are rare. -/
theorem noncommutative_rank [Infinite F] {σ : Type} [Fintype σ] (L : σ → M →ₗ[F] M') {T : Submodule F M}
    [FiniteDimensional F T] {b : ℝ} (h : ∀ P : Submodule F M, P ≤ T → dim P ≤ dim (lowerOnce L P) + b) {ε : ℝ}
    (hε : 0 < ε) : ∃ (ρ : ℕ) (c : σ → Matrix (Fin ρ) (Fin ρ) F), 0 < ρ ∧
      dim (vectors (Fin ρ) T ⊓ LinearMap.ker (matrixOf c L)) ≤ ρ * (b + ε) := by
  have hb : 0 ≤ b := by simpa only [lowerOnce_bot, dim_bot, zero_add] using h ⊥ bot_le
  obtain ⟨ρ, hρ, small⟩ := square_bound_of_differences (fun p q => (leastKernel L T p q : ℝ)) (dim_nonneg T) hb hε
    (leastKernel_no_columns L T) (leastKernel_add_row_le L T) (le_leastKernel_add_column L T)
    (leastKernel_add_column_le L T) (leastKernel_add_both_le L T hb h)
  obtain ⟨c, best⟩ := leastKernel_attained L T ρ ρ
  exact ⟨ρ, fun i a b => c a.1 b.1 i, hρ, (dim_ker_le_cornerKernel L T c ρ).trans (best.trans_le small)⟩

end Froberg.Dual
