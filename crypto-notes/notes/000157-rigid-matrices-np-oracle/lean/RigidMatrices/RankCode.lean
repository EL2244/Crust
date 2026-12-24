import RigidMatrices.RankCode.Encoding
import RigidMatrices.RankCode.Layout

/-!
# The rank-metric code and its two uses

The verifier knows a product of matrices only up to a matrix of low rank. In both tests below that is enough, because
the result is a codeword, which is either zero or of high rank.

* `Words`: codewords and their leading terms.
* `Membership`, `Code`: the linear test that a matrix is a codeword.
* `NormForm`, `Condense`: the norm form, and Roth's bound on the rank.
* `Encoding`: any product is a block of a product of codewords.
* `Layout`: many matrices as the blocks of a few codewords.
* `Factorization`: the fixed matrices of the tests are made of sparse matrices.
-/

noncomputable section

namespace RigidMatrices.RankCode.Code

open Finset

variable {G : Grid} {N r : ℕ} {L : Type} [Field L] {c : Code G N L}

/-- **A product that cannot be slightly wrong.** If `X Y - Z` has low rank, then the encoded product is right. -/
theorem product_test {X Y Z : Matrix ℕ ℕ L} (h : c.Encodes X Y Z)
    (low : ∀ a < G.rows, ∀ b < G.rows, (block N (mulBelow (G.rows * N) X Y - Z) a b).rank ≤ r)
    (small : G.rows * (G.rows * r) ≤ N) : block N X 0 2 * block N Y 2 4 = block N Z 0 4 := by
  have := G.band_ge
  have := G.band_le
  have wide := Nat.mul_le_mul_right N G.band_ge
  have long := Nat.mul_le_mul_right N G.band_le
  rw [mul_assoc] at long
  -- The difference is a codeword,
  have word : Codeword c.ω (G.rows * N) (8 * (G.band * N)) (mulBelow (G.rows * N) X Y - Z) :=
    ((h.left.codeword.mul h.right.codeword (by omega)).add ((h.product.codeword.smul (-1)).mono (by omega))).congr
      fun _ _ _ _ => by simp [sub_eq_add_neg]
  -- and its rank is below the distance of the code.
  have zero : VanishesBelow (G.rows * N) (mulBelow (G.rows * N) X Y - Z) := by
    by_contra ne
    have := word.rank_distance ne c.laws.powers (by omega)
    have := rank_window_le low
    omega
  have := vanishesBelow_iff_blocks.1 zero 0 (by omega) 4 (by omega)
  rwa [block_sub, sub_eq_zero, block_mulBelow, sum_eq_single_of_mem 2 (mem_range.2 (by omega))
    fun b hb ne => by rw [h.row b (mem_range.1 hb) ne, Matrix.zero_mul]] at this

/-- **The norm test.** If the condensed norm form of many codewords has low rank, then they are all zero. -/
theorem norm_test {M : ℕ → Matrix ℕ ℕ L} (passes : ∀ t < 2 ^ G.depth, c.Passes (M t))
    (low : ∀ a < 16 * G.band, ∀ b < 16 * G.band, (block N (c.norm M) a b).rank ≤ r) (small : 64 * G.band * r ≤ N) :
    ∀ t < 2 ^ G.depth, VanishesBelow (G.rows * N) (M t) := by
  have wide := Nat.mul_le_mul_right N G.band_ge
  have := c.laws.pos
  obtain ⟨i, hi, j, hj, a, lead, zero⟩ :=
    leading_normForm c.laws.ne_zero c.laws.anisotropic (by omega) G.depth fun t ht => (passes t ht).codeword
  refine (zero (not_not.1 fun ne => ?_)).2.2
  have high := lead.rank_condense ne hi hj c.laws.condenses c.laws.powers (Nat.two_pow_pos _) (G.room N)
  rw [show 4 * (4 * (G.band * N)) = 16 * G.band * N by ring] at high
  refine absurd (high.trans_le (rank_window_le low)) (Nat.not_lt.2 ?_)
  calc _ = 4 * (G.band * (64 * G.band * r)) := by ring
    _ ≤ _ := by gcongr

/-- **Many checks in one.** Matrices whose layout passes the membership tests and the norm test are all zero. -/
theorem layout_test {y : G.Slot → Square N L} (members : ∀ t < 2 ^ G.depth, c.NoSyndrome (G.layout y t))
    (low : ∀ a < 16 * G.band, ∀ b < 16 * G.band, (block N (c.norm (G.layout y)) a b).rank ≤ N / (64 * G.band)) :
    ∀ i, y i = 0 := by
  rintro ⟨t, a, d⟩
  have passes (t) (ht : t < 2 ^ G.depth) : c.Passes (G.layout y t) :=
    ⟨fun a _ b _ off => (block_ofBlocks _ a b).trans (dite_eq_right (by omega)), members t ht⟩
  have zero := vanishesBelow_iff_blocks.1 (norm_test passes low (Nat.mul_div_le _ _) t t.2) a (by omega)
    (a + d + 1) (by omega)
  rw [Grid.layout, block_ofBlocks, dite_eq_left (by omega)] at zero
  exact Eq.trans (congrArg (fun d => y (t, a, d)) (Fin.ext (by dsimp only; omega))) zero

end RigidMatrices.RankCode.Code
