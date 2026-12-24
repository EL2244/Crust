import OneHardCode.Degree.Halving
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Entropy.Binary

/-!
# The parameters for halving the degree

The code has `2 ^ B` checks, and its errors are cut into `G` groups of `g`. There are `g ^ O(G)` tables, and each is approximated
up to relative rank `2 ^ (-Ω(GB))`. So the sum has low rank if `g` is a small power of the length of the code.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype Filter

namespace Halving

/-- The monomials of small relative degree in the position of one error are few. -/
theorem few_pieces {δ : ℝ} {B Q : ℕ} (pos : 0 < Q) (unit : 0 < B / Q) (δ0 : 0 ≤ δ) (half : δ ≤ 1 / 2)
    (entropy : binaryEntropy δ ≤ 1 / (6 * Q)) : card (Small (Fin (3 * B)) ⌊3 * B * δ⌋₊) ≤ 2 ^ (B / Q) := by
  have close : (B : ℝ) ≤ 2 * Q * (B / Q : ℕ) := by
    exact_mod_cast (by linarith [Nat.lt_mul_div_succ B pos, Nat.le_mul_of_pos_right Q unit] : B ≤ 2 * Q * (B / Q))
  have exponent : card (Fin (3 * B)) * binaryEntropy δ ≤ (B / Q : ℕ) :=
    (mul_le_mul_of_nonneg_left entropy (by positivity)).trans <| by
      rw [mul_one_div, div_le_iff₀ (by positivity), card_fin, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have count := (card_small_le_entropy (ι := Fin (3 * B)) (k := ⌊3 * B * δ⌋₊) δ0 half
    ((Nat.floor_le (by positivity)).trans_eq (by simp))).trans (Real.rpow_le_rpow_of_exponent_le one_le_two exponent)
  rw [Real.rpow_natCast] at count
  exact_mod_cast count

/-- Two short strings, each with room for `r` further bits, fit into one syndrome. -/
theorem short_enough {G g r S B : ℕ} (G0 : 0 < G) (g0 : 0 < g) (S0 : 0 < S) (group : 4 * g ≤ 2 ^ S)
    (room : G * 2 ^ (20 * S) ≤ 2 ^ B) (string : 4 * r ≤ 2 ^ B) : 2 * (r + G * (4 * (g * 2 ^ S)) ^ 8 + 1) ≤ 2 ^ B := by
  have one : 0 < G * (4 * (g * 2 ^ S)) ^ 8 := by positivity
  have : G * (4 * (g * 2 ^ S)) ^ 8 * 2 ^ 3 ≤ G * 2 ^ (20 * S) := calc
    _ ≤ G * (2 ^ S * 2 ^ S) ^ 8 * 2 ^ (4 * S) :=
      Nat.mul_le_mul (by rw [← mul_assoc 4]; gcongr _ * (?_ * _) ^ 8) (Nat.pow_le_pow_right two_pos (by omega))
    _ = _ := by ring
  omega

/-- The remainders of all the tables together still have low rank. -/
theorem remainders_small {γ : ℝ} {G g B b a : ℕ} (slow : b ≤ γ * B) (group : 4 * g ≤ 2 ^ b) (gain : a ≤ G * b) :
    ((4 * g) ^ (4 * G) : ℕ) * (2 : ℝ) ^ (-(γ * (12 * (G * B) : ℕ))) ≤ 1 / 2 ^ a := by
  have tables : (4 * g) ^ (4 * G) * 2 ^ a ≤ 2 ^ (12 * (G * b)) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left group _)).trans (by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by linarith [Nat.zero_le (G * b)]))
  rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (b := 2 ^ (12 * (G * b))) (by exact_mod_cast tables) ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (by push_cast; linarith [mul_le_mul_of_nonneg_left slow (G.cast_nonneg (α := ℝ))])

/-- Halving the degree, in terms of the number `2 ^ B` of checks. -/
theorem by_length {Q₀ : ℕ} (pos : 0 < Q₀) : ∃ Q, 0 < Q ∧ ∀ᶠ B : ℕ in atTop, ∀ (G g r e a : ℕ) (ε : ℝ), 0 < G → 0 < g →
    4 * g ≤ 2 ^ (B / Q) → G * 2 ^ (20 * (B / Q₀)) ≤ 2 ^ B → 4 * r ≤ 2 ^ B → 36 * (G * B) ≤ e → a ≤ G * (B / Q) →
    Masks (2 ^ (2 * B)) (2 ^ B) (G * g) ε → ∃ (M : Type) (_ : Fintype M) (𝒮 : Set (M → F2)),
      card M ≤ 2 ^ e ∧ Mergeable 𝒮 r e a (2 ^ e * ε) ∧ Sparsifiable 𝒮 (2 ^ e) ((4 * g) ^ (4 * G)) (2 ^ e * ε) := by
  obtain ⟨δ, δ0, half, entropy⟩ := exists_binaryEntropy_le (ε := 1 / (6 * Q₀)) (by positivity)
  obtain ⟨γ, γ0, truncates⟩ := truncates_square (θ := δ / 2) (by positivity) (by linarith)
  obtain ⟨p₀, truncates⟩ := eventually_atTop.1 truncates
  obtain ⟨Q, finer, small⟩ := ((eventually_ge_atTop Q₀).and (by growth : ∀ᶠ Q : ℕ in atTop, 1 ≤ γ * Q)).exists
  refine ⟨Q, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (p₀ + Q₀), (by growth : ∀ᶠ B : ℕ in atTop, 1 ≤ δ * B)]
    with B large long G g r e a ε G0 g0 group room string cost gain masks
  have unit : 0 < B / Q₀ := Nat.div_pos (by omega) pos
  have group₀ : 4 * g ≤ 2 ^ (B / Q₀) := group.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left finer pos))
  have errors : G * g ≤ 2 ^ B :=
    le_trans (Nat.mul_le_mul_left G (le_trans (by omega) (Nat.pow_le_pow_right two_pos (i := B / Q₀) (by omega)))) room
  have m0 : 1 ≤ ⌊3 * B * δ⌋₊ := Nat.le_floor (by push_cast; linarith)
  have slow : ((B / Q : ℕ) : ℝ) ≤ γ * B := by
    have : ((B / Q : ℕ) : ℝ) * Q ≤ B := by exact_mod_cast Nat.div_mul_le_self B Q
    linarith only [mul_le_mul_of_nonneg_left this γ0.le, mul_le_mul_of_nonneg_left small ((B / Q).cast_nonneg (α := ℝ))]
  have := Nat.le_mul_of_pos_left B G0
  refine exists_mergeable (S := B / Q₀) G0 g0 m0 (by omega) masks errors
    (truncates (12 * (G * B)) (by omega) _ _ (by simp only [card_prod, card_sum, card_fin]; ring)
      (by rw [card_fin]; exact pow_dvd_pow 2 (by omega))) (Nat.floor_le_of_le ?_) (by positivity)
    (few_pieces pos unit δ0.le half (entropy δ δ0.le le_rfl)) (short_enough G0 g0 unit group₀ room string)
    (remainders_small slow group gain) (by omega)
  have one : (1 : ℝ) ≤ ⌊3 * B * δ⌋₊ := by exact_mod_cast m0
  have close : 3 * B * δ ≤ 2 * ⌊3 * B * δ⌋₊ := by linarith only [Nat.lt_floor_add_one (3 * B * δ), one]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left close (G.cast_nonneg (α := ℝ))]

end Halving

variable {C : ℕ}

/-- **Halving the degree** (Lemma 16.7), together with the number of errors that an element of the class needs. -/
theorem MaskFamily.exists_mergeable (h : MaskFamily C) : ∃ K : ℕ, ∀ᶠ k : ℕ in atTop, ∀ a g r : ℕ, a ≤ k → k ≤ g * a → g ^ K ≤ k →
    (4 * r) ^ C ≤ k ^ (C + 1) → ∃ (M : Type) (_ : Fintype M) (𝒮 : Set (M → F2)), card M ≤ 2 ^ (K * a) ∧
      Mergeable 𝒮 r (K * a) a (2 ^ (K * a) / 2 ^ k) ∧
      Sparsifiable 𝒮 (2 ^ (K * a)) ((K * g * Nat.log 2 k) ^ (K * a / Nat.log 2 k)) (2 ^ (K * a) / 2 ^ k) := by
  have C0 := h.constant_pos
  obtain ⟨Q, Q0, halving⟩ := Halving.by_length (Q₀ := 20 * (C + 1)) (by omega)
  obtain ⟨B₀, halving⟩ := eventually_atTop.1 halving
  obtain ⟨b₀, exponential⟩ : ∃ b₀, ∀ b ≥ b₀, (4 * C * b) ^ 2 ≤ 2 ^ b := by growth
  obtain ⟨K, KQ, KC⟩ : ∃ K, 144 * Q ≤ K ∧ 8 * C * C ≤ K := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  filter_upwards [h, (by growth : ∀ᶠ k : ℕ in atTop, B₀ + (b₀ + 2) * Q + 1 ≤ Nat.log 2 k), eventually_gt_atTop 0,
    (by growth : ∀ᶠ k : ℕ in atTop, (2 * C * Nat.log 2 k) ^ 2 ≤ k)]
    with k ⟨B, lower, upper, masks⟩ large k0 logarithm a g r ak ratio small string
  have g0 : 0 < g := Nat.pos_of_mul_pos_right (k0.trans_le ratio)
  -- The number `B` is within a constant factor of `log k`, and is at most `a`.
  have kB : k ≤ 2 ^ B := (Nat.pow_le_pow_iff_left C0.ne').1 ((Nat.pow_le_pow_right k0 C.le_succ).trans lower)
  have LB : Nat.log 2 k ≤ B := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_log_le_self 2 k0.ne').trans kB)
  have BL : B ≤ 2 * C * Nat.log 2 k := by
    have := (Nat.pow_le_pow_iff_right one_lt_two).1
      (upper.trans ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two k).le C).trans (pow_mul _ _ _).ge))
    exact this.trans ((Nat.mul_le_mul_right C (show _ ≤ 2 * Nat.log 2 k by omega)).trans_eq (by ring))
  generalize Nat.log 2 k = L at *
  have ga : g ≤ a :=
    Nat.le_of_mul_le_mul_left ((sq g).ge.trans ((Nat.pow_le_pow_right g0 (by omega)).trans (small.trans ratio))) g0
  have Ba : B ≤ a := BL.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 (logarithm.trans (ratio.trans (by rw [sq]; gcongr))))
  have b2 : b₀ + 2 ≤ B / Q := (Nat.le_div_iff_mul_le Q0).2 (by omega)
  have bB := Nat.div_le_self B Q
  have Bb : B ≤ B / Q * (2 * Q) := (Nat.lt_mul_div_succ B Q0).le.trans
    ((Nat.mul_le_mul_left Q (show _ ≤ 2 * (B / Q) by omega)).trans_eq (by ring))
  replace halving := halving B (by omega)
  generalize B / Q = b at *
  -- Take about `a / b` groups of `Cgb` errors each.
  obtain ⟨G, enough, notMore⟩ : ∃ G, a < G * b ∧ G * b ≤ 2 * a :=
    ⟨a / b + 1, (Nat.lt_mul_div_succ a (by omega)).trans_eq (mul_comm _ _),
      by have := Nat.div_mul_le_self a b; rw [add_mul]; omega⟩
  have cost : 36 * (G * B) ≤ K * a := by
    linarith [Nat.mul_le_mul_left G Bb, Nat.mul_le_mul_left Q notMore, Nat.mul_le_mul_right a KQ]
  have group : 4 * (C * g * b) ≤ 2 ^ b := by
    have : g ^ 2 ≤ 2 ^ b := (Nat.pow_le_pow_iff_left (n := 2 * Q) (by omega)).1 (by
      rw [← pow_mul, ← pow_mul]
      exact (Nat.pow_le_pow_right g0 (by omega)).trans (small.trans (kB.trans (Nat.pow_le_pow_right two_pos Bb))))
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (by linarith [Nat.mul_le_mul this (exponential b (by omega))])
  have room : k * 2 ^ (20 * (B / (20 * (C + 1)))) ≤ 2 ^ B := (Nat.pow_le_pow_iff_left C.succ_ne_zero).1 (by
    rw [mul_pow, pow_succ (2 ^ B), ← pow_mul]
    exact Nat.mul_le_mul lower (Nat.pow_le_pow_right two_pos (by
      rw [Nat.succ_eq_add_one]; linarith [Nat.div_mul_le_self B (20 * (C + 1))])))
  have b0 : 0 < b := by omega
  have L0 : 0 < L := by omega
  obtain ⟨M, _, 𝒮, size, mergeable, N, _, length, sparse⟩ := halving G (C * g * b) r (K * a) a _
    (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt enough)) (by positivity) group
    ((Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left G (show 2 ≤ b by omega); omega)).trans room)
    ((Nat.pow_le_pow_iff_left C0.ne').1 (string.trans lower)) cost enough.le
    (masks.more_errors ((Nat.mul_le_mul_left C (ratio.trans (Nat.mul_le_mul_left g enough.le))).trans_eq (by ring)))
  rw [mul_one_div] at mergeable sparse
  refine ⟨M, _, 𝒮, size, mergeable, N, _, length, sparse.imp fun _ _ ⟨e, weight, eq⟩ => ⟨e, weight.trans ?_, eq⟩⟩
  have base : 4 * (C * g * b) ≤ K * g * L := by
    linarith [Nat.mul_le_mul_left (C * g) (bB.trans BL), Nat.mul_le_mul_right (g * L) KC]
  exact (Nat.pow_le_pow_right (by positivity) ((Nat.le_div_iff_mul_le L0).2
    (by linarith [Nat.mul_le_mul_left G LB, Nat.zero_le (G * B)]))).trans (Nat.pow_le_pow_left base _)

/-- **Lemma 11.4.** -/
theorem MaskFamily.merges (h : MaskFamily C) : Merges C :=
  h.exists_mergeable.imp fun _ h => h.mono fun _ h a g r one two three four =>
    let ⟨M, _, 𝒮, size, mergeable, _⟩ := h a g r one two three four
    ⟨M, _, 𝒮, size, mergeable⟩

end OneHardCode
