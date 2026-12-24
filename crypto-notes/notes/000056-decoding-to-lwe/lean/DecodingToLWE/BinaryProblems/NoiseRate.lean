import DecodingToLWE.BinaryProblems.Decision
import Shared.Algebra.Codes.Krawtchouk

/-! # The noise rate of a sum of equations

A sum of `2 t` random equations out of `2 n` is wrong if it contains an odd number of the `t` wrong ones. Its bias is at least
(1 - 3 t / n) ^ t. In the paper the summands are independent and this is an identity. Here their number is fixed, so the bias is
a value of a Krawtchouk polynomial, which we bound from below by its three-term recurrence. -/

noncomputable section
namespace DecodingToLWE.Decoding
open Classical Matrix
open Code (krawtchouk)
local prefix:max "#" => Fintype.card
variable {n w t : ℕ}

/-- Up to the degree `t`, the values stay non-negative and grow almost as fast as the binomial coefficients. -/
theorem krawtchouk_growth (small : 4 * w + 4 * t ≤ n) (k : ℕ) (le : k ≤ t) :
    0 ≤ krawtchouk n k w ∧ krawtchouk n k w * (n - 2 * w - 2 * t) ≤ (k + 1) * krawtchouk n (k + 1) w := by
  have small' : 4 * (w : ℝ) + 4 * t ≤ n := by exact_mod_cast small
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
  induction k with
  | zero =>
    rw [Code.krawtchouk_zero_left, Nat.zero_add, Code.krawtchouk_one (by omega), Nat.cast_zero]
    constructor <;> linarith
  | succ k ih =>
    obtain ⟨nonneg, grows⟩ := ih (by omega)
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have le' : (k : ℝ) + 1 ≤ t := by exact_mod_cast le
    have next : 0 ≤ krawtchouk n (k + 1) w :=
      nonneg_of_mul_nonneg_right ((mul_nonneg nonneg (by linarith)).trans grows) (by linarith)
    refine ⟨next, ?_⟩
    rw [Nat.cast_succ, show k + 1 + 1 = k + 2 from rfl]
    linarith [Code.krawtchouk_add_two (show w ≤ n by omega) k, mul_le_mul_of_nonneg_right le' next,
      mul_le_mul_of_nonneg_right (show (n : ℝ) - k ≤ 2 * (n - 2 * w - 2 * t) by linarith) nonneg]

theorem le_krawtchouk (small : 4 * w + 4 * t ≤ n) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hρ : ρ * n ≤ n - 2 * w - 2 * t) (k : ℕ) (le : k ≤ t) :
    ρ ^ k * n.choose k ≤ krawtchouk n k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨nonneg, grows⟩ := krawtchouk_growth small k (by omega)
    have binomial : (n.choose (k + 1) : ℝ) * (k + 1) ≤ n.choose k * n := by
      exact_mod_cast (Nat.choose_succ_right_eq _ _).le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    refine le_of_mul_le_mul_left (a := (k : ℝ) + 1) ?_ (by positivity)
    calc (k + 1) * (ρ ^ (k + 1) * n.choose (k + 1)) = ρ ^ (k + 1) * (n.choose (k + 1) * (k + 1)) := by ring
      _ ≤ ρ ^ (k + 1) * (n.choose k * n) := mul_le_mul_of_nonneg_left binomial (pow_nonneg ρ0 _)
      _ = ρ ^ k * n.choose k * (ρ * n) := by ring
      _ ≤ krawtchouk n k w * (n - 2 * w - 2 * t) := mul_le_mul (ih (by omega)) hρ (mul_nonneg ρ0 n.cast_nonneg) nonneg
      _ ≤ _ := grows

variable {M : Type} [Fintype M]

/-- The bias of a sum of `w` random equations, if those in `e` are wrong. -/
theorem bias_eq (fits : w ≤ #M) (e : M → ZMod 2) :
    ((exactWeight (ZMod 2) M w).ex fun f => bitSign (f ⬝ᵥ e)) =
      krawtchouk #M (hammingNorm e) w / (#M).choose (hammingNorm e) := by
  have sphere := Code.sum_sphere_bitSign e w
  rw [Finset.sum_filter] at sphere
  calc _ = krawtchouk #M w (hammingNorm e) / (#M).choose w := by
        rw [ex_eq_sum_mass, ← sphere, Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [mass_errors fits, dotProduct_comm]
        split_ifs
        exacts [(div_eq_inv_mul ..).symm, by rw [zero_mul, zero_div]]
    _ = _ := by
        have := Nat.choose_pos fits
        have := Nat.choose_pos (hammingNorm_le_card_fintype (x := e))
        field_simp
        linarith [Code.choose_mul_krawtchouk #M w (hammingNorm e)]

/-- **The error of a sum is a bit whose noise rate is at most the η of Lemma 8.1.** -/
theorem exists_noiseRate {e : M → ℤ} (he : HasOnes t e) (size : #M = 2 * n) (few : 6 * t ≤ n) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ (1 - (1 - 3 * t / n) ^ t) / 2 ∧ inRing (ZMod 2) ((· ⬝ᵥ e) <$> ones M (2 * t)) = sparseEntry _ η := by
  have few' : 6 * (t : ℝ) ≤ n := by exact_mod_cast few
  have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have cancel : 3 * (t : ℝ) / n * n = 3 * t := div_mul_cancel_of_imp fun zero => by linarith
  have ρ0 : 0 ≤ 1 - 3 * (t : ℝ) / n := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith))
  have bias : (1 - 3 * (t : ℝ) / n) ^ t ≤ (inRing (ZMod 2) ((· ⬝ᵥ e) <$> ones M (2 * t))).ex fun b => bitSign b := by
    have value := bias_eq (w := 2 * t) (by omega) fun i => (e i : ZMod 2)
    rw [he.weight_mod_two, size, ← modulo_ones] at value
    simp only [inRing, modulo, ex_map, dotProduct, Int.cast_sum, Int.cast_mul] at value ⊢
    rw [value, le_div_iff₀ (Nat.cast_pos.2 (Nat.choose_pos (by omega)))]
    exact le_krawtchouk (t := t) (by omega) ρ0 (by push_cast; linarith) t le_rfl
  generalize inRing (ZMod 2) _ = β at bias ⊢
  have one := ex_eq_two_masses β fun _ => 1
  rw [ex_const] at one
  rw [ex_eq_two_masses, bitSign_zero, bitSign_one] at bias
  refine ⟨β.mass 1, β.mass_nonneg 1, by linarith, ext_ex fun F => ?_⟩
  rw [ex_eq_two_masses β, ex_bit (β.mass_nonneg 1) (β.mass_le_one 1), show β.mass 0 = 1 - β.mass 1 by linarith]

end DecodingToLWE.Decoding
