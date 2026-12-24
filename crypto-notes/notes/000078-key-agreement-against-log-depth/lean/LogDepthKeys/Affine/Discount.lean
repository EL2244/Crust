import LogDepthKeys.Affine.Discount.OneBlock

/-!
# A code with a discount (Lemma 11.2)

Sent term by term, `Q` labels of a sum of `Q` terms cost `Q` labels of each term. If the terms are extended to a
codeword, they cost only `Q ^ o(1)` labels of each entry.

The code is a Reed–Muller code in `(m log m)⁶` blocks of `m` variables. Each block has a cube of about `2 ^ m²` points and
costs a factor `2 ^ O(m log m)`, so the rate is `Q ^ O(log m / m)` for a cube of `Q` points. The steps are in the folder
`Discount`: one digit of the exponents (`Lines`), all digits (`Digits`), one block (`OneBlock`), all blocks (`Blocks`).
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

/-- **Lemma 11.2.** Let `m = 2 ^ k`, and take `(m k)⁶` blocks. Together they cost a factor `2 ^ O(m⁷ k⁷)`, and so does
padding to the batch that one block needs. Their cube is far larger, with about `2 ^ (m⁸ k⁶)` points. -/
theorem exists_code_hasDiscount : ∃ C ≥ 1, ∀ k ≥ 1, ∀ D < 2 ^ k,
    ∃ (K Γ : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F2 K) (_ : Fintype Γ) (𝒞 : Code K Γ) (χ : K →+ F2),
      χ 1 = 1 ∧ #𝒞.cube = 2 ^ ((2 ^ k * k) ^ 6 * (2 ^ k * (2 ^ k - k))) ∧ 𝒞.HasDiscount χ D (C * (2 ^ k * k) ^ 7) := by
  obtain ⟨C, hC, one_block⟩ := Discount.exists_one_block
  refine ⟨301 * C, by omega, fun k hk D hD => ?_⟩
  obtain ⟨K, _, _, _, block, χ, r, p, one, block_cube, rate, few, spreads⟩ := one_block k hk D hD
  have hx : 2 ^ k ≤ 2 ^ k * k := Nat.le_mul_of_pos_right _ hk
  generalize 2 ^ k * k = x at *
  obtain ⟨Γ, _, 𝒞, cube, all_blocks⟩ := spreads.pow few block_cube (x ^ 6) (q := x ^ 8)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hx ((Nat.sub_le _ _).trans hx))).trans_eq (by ring))
  have le {i j : ℕ} (h : i ≤ j) : x ^ i ≤ x ^ j := Nat.pow_le_pow_right (Nat.one_le_two_pow.trans hx) h
  refine ⟨K, Γ, _, inferInstance, inferInstance, inferInstance, 𝒞, χ, one, cube,
    all_blocks.hasDiscount Nat.one_le_two_pow ?cost ?field ?weights⟩
  case cost =>
    have batch : 2 ^ p ≤ 2 ^ (C * x ^ 7) :=
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)).trans few
    exact Size.mul ((Nat.pow_le_pow_left rate _).trans (pow_mul ..).ge) batch (by linarith [Nat.zero_le (C * x ^ 7)])
  case field =>
    exact Size.mono ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)).trans rate)
      (Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) x))
  case weights =>
    have hn : x ^ 7 ≤ C * x ^ 7 := Nat.le_mul_of_pos_left _ hC
    linarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_right (C * x ^ 7) ((le (by omega : 6 ≤ 7)).trans hn),
      le (by omega : 8 ≤ 14), le (by omega : 6 ≤ 14), Nat.zero_le (x ^ 14)]

end LogDepthKeys
