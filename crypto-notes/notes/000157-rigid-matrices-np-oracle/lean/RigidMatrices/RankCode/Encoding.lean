import RigidMatrices.RankCode.Code

/-!
# Encoding a product

Any matrix of order `N` is a block of a codeword, since `N` values can be interpolated on each diagonal. If the rest of
its block row is zero, then a product of two matrices is a block of the product of their codewords.
-/

noncomputable section

namespace RigidMatrices.RankCode.Code

open Finset

variable {G : Grid} {N : ℕ} {L : Type} [Field L] (c : Code G N L)

/-- Interpolation on a diagonal: some polynomial with the exponents `m, …, m + N - 1` is 1 in the row `u` of the block
row `a`, and 0 in its other rows. -/
theorem exists_indicator (m a : ℕ) (u : Fin N) : ∃ f : ℕ → L, ∀ u' : Fin N,
    ∑ i ∈ range N, f i * c.ω ^ ((a * N + u') * (m + i)) = if u = u' then 1 else 0 := by
  have le : 1 * N ≤ G.rows * N := Nat.mul_le_mul_right N (by have := G.band_ge; have := G.band_le; omega)
  have ne := c.laws.ne_zero
  obtain ⟨w, hw⟩ := exists_weights (range N) _ (c.laws.powers.injOn Nat.one_pos le) u
  simp only [card_range, one_mul] at hw
  refine ⟨fun i => w i / (c.ω ^ (a * N * i) * c.ω ^ ((a * N + u) * m)), fun u' => ?_⟩
  calc _ = (∑ i ∈ range N, w i * (c.ω ^ i) ^ u'.val) * (c.ω ^ ((a * N + u') * m) / c.ω ^ ((a * N + u) * m)) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_div_iff (by simp [ne]) (by simp [ne])]
        ring
    _ = _ := by
        rw [hw _ u'.2]
        by_cases h : u = u'
        · simp [h, ne]
        · simp [h, Fin.val_inj, Ne.symm h]

/-- Some word has a single nonzero entry in the block row `a`, at a given position of the block `(a, a + 2)`. -/
theorem exists_single (S a : ℕ) (u v : Fin N) : ∃ X,
    Word c.ω S (fun i j => G.band * N ≤ i ∧ i < G.band * N + N ∧ N ≤ j ∧ j < 3 * N) X ∧
      ∀ b u' v', block N X a b u' v' = if u = u' ∧ v = v' ∧ b = a + 2 then 1 else 0 := by
  obtain ⟨f, indicator⟩ := c.exists_indicator (G.band * N) a u
  refine ⟨∑ i ∈ range N, f i • pauli c.ω (G.band * N + i) (2 * N + v - u),
    .sum fun i hi => .term _ (by rw [mem_range] at hi; omega), fun b u' v' => ?_⟩
  have position : (a + 2) * N + v = b * N + v' ↔ v = v' ∧ b = a + 2 := ⟨fun e =>
    ⟨Fin.ext (by rw [← block_index_mod (a + 2) v, e, block_index_mod]),
      by rw [← block_index_div b v', ← e, block_index_div]⟩, fun e => by rw [e.1, e.2]⟩
  simp only [block_apply, Matrix.sum_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul, ← position, add_mul a 2 N]
  by_cases on : a * N + u' + (2 * N + v - u) = b * N + v'
  · simp only [ite_eq_left on, indicator]
    exact if_congr (by omega) rfl rfl
  · simp only [ite_eq_right on, mul_zero, sum_const_zero]
    exact (ite_eq_right (by omega)).symm

/-- So some word has the block `x` at `(a, a + 2)`, and zeros in the rest of that block row. -/
theorem exists_word (S a : ℕ) (x : Square N L) : ∃ X,
    Word c.ω S (fun i j => G.band * N ≤ i ∧ i < G.band * N + N ∧ N ≤ j ∧ j < 3 * N) X ∧
      ∀ b, block N X a b = if b = a + 2 then x else 0 := by
  choose X word single using c.exists_single S a
  refine ⟨∑ u, ∑ v, x u v • X u v, .sum fun u _ => .sum fun v _ => (word u v).smul _, fun b => ?_⟩
  ext u v
  simp only [block_apply] at single
  simp only [block_apply, Matrix.sum_apply, Matrix.smul_apply, single]
  by_cases h : b = a + 2 <;> simp [h, ite_and]

/-- The linear conditions on matrices that are to hold a product in their blocks `(0, 2)`, `(2, 4)` and `(0, 4)`. -/
structure Encodes (X Y Z : Matrix ℕ ℕ L) : Prop where
  left : c.Passes X
  right : c.Passes Y
  product : c.Passes Z
  row : ∀ b < G.rows, b ≠ 2 → block N X 0 b = 0

/-- **Every product can be encoded.** -/
theorem exists_encoding (x y : Square N L) : ∃ X Y Z, c.Encodes X Y Z ∧ block N X 0 2 = x ∧ block N Y 2 4 = y ∧
    VanishesBelow (G.rows * N) (mulBelow (G.rows * N) X Y - Z) := by
  have wide := Nat.mul_le_mul_right N G.band_ge
  have le : G.rows * N ≤ G.size * N := Nat.mul_le_mul_right N (Nat.le_add_right _ _)
  obtain ⟨X, wordX, blocksX⟩ := c.exists_word (G.size * N) 0 x
  obtain ⟨Y, wordY, blocksY⟩ := c.exists_word (G.size * N) 2 y
  have encodes : c.Encodes X Y (mulBelow (G.size * N) X Y) :=
    ⟨passes_of_word (wordX.mono (by omega)), passes_of_word (wordY.mono (by omega)),
      passes_of_word (wordX.mul wordY (by omega)), fun b _ ne => (blocksX b).trans (ite_eq_right ne)⟩
  refine ⟨_, _, _, encodes, (blocksX 2).trans (ite_eq_left rfl), (blocksY 4).trans (ite_eq_left rfl), fun u _ v hv => ?_⟩
  -- `Y` is upper triangular, so it does not matter where the product is cut off.
  refine sub_eq_zero.2 (sum_subset (range_subset_range.2 le) fun w inside outside => ?_)
  rw [mem_range] at inside outside
  rw [wordY.apply_eq_zero inside (by omega) (by omega), mul_zero]

end RigidMatrices.RankCode.Code
