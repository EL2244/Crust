import SecretSBoxes.LowDegree.ExponentialMoments
import SecretSBoxes.LowDegree.Permutations
import SecretSBoxes.LowDegree.Summands

/-!
# A uniform S-box has no good linear approximation

For a uniform function, each correlation is a sum of `N` independent signs. A uniform permutation is worse by at most a
factor of two, by the same comparison that makes the matrices independent. So each correlation has Gaussian tails, and
there are fewer than `N²` of them.
-/

namespace SecretSBoxes.LowDegree
open Real Matrix Finset

variable {w : ℕ}

theorem four_le_card_word (large : 2 ≤ w) : 4 ≤ Fintype.card (Word w) :=
  card_word w ▸ Nat.pow_le_pow_right two_pos large

/-- One correlation of a uniform S-box has Gaussian tails. -/
theorem correlation_tails (large : 2 ≤ w) (α : Word w) {β : Word w} (ne : β ≠ 0) (l : ℝ) :
    ((unif (SBox w)).ex fun T => exp (l * correlation T α β)) ≤ exp (4 * N w * l ^ 2 / 2) := by
  let sign (b a : Word w) : ℝ := bitSign (α ⬝ᵥ b) * bitSign (β ⬝ᵥ a)
  have centered (b : Word w) : ∑ a, sign b a = 0 := walsh_const _ ne
  have hoeffding (b : Word w) :
      ((unif (Word w)).ex fun a => exp (2 * l * sign b a)) ≤ exp (1 ^ 2 * (2 * l) ^ 2 / 2) := by
    have bounded : ∀ a ∈ (unif (Word w)).support, |sign b a| ≤ 1 := fun a _ => by simp [sign, abs_mul, abs_bitSign]
    simpa only [ex_unif _ (sign b), centered, zero_div, sub_zero] using Law.subGaussian_of_abs_le bounded (2 * l)
  have convex : ConvexOn ℝ Set.univ fun x => exp (2 * l * x) := by
    simpa only [add_zero] using convexOn_exp.comp_mul_add convex_univ (2 * l) 0 fun _ _ => trivial
  calc ((unif (SBox w)).ex fun T => exp (l * correlation T α β))
      = (unif (SBox w)).ex fun T => exp (2 * l * ((1 / 2 : ℝ) • ∑ b, sign b (T b))) :=
        Law.ex_congr _ fun T => congrArg exp (by
          simp only [correlation, walsh, sign, smul_eq_mul, mul_comm (bitSign (α ⬝ᵥ _))]
          ring)
    _ ≤ (unif (Table w)).ex fun F => exp (2 * l * ∑ b, sign b (F b)) :=
        ex_perm_le_ex_function (four_le_card_word large) sign centered convex
    _ ≤ exp (∑ _b : Word w, 1 ^ 2 * (2 * l) ^ 2 / 2) :=
        unif_fun (Word w) (Word w) ▸ Law.ex_pi_exp_sum_le fun b _ => hoeffding b
    _ = exp (4 * N w * l ^ 2 / 2) := congrArg exp (by rw [sum_const, card_univ, card_word, nsmul_eq_mul]; ring)

/-- A correlation is determined by the number of inputs on which the two parities differ. -/
theorem correlation_mem (T : Table w) (α β : Word w) :
    correlation T α β ∈ (range (N w + 1)).image fun k : ℕ => (N w - 2 * k : ℝ) := by
  refine mem_image.2 ⟨#{b | β ⬝ᵥ T b + α ⬝ᵥ b = 1},
    mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (card_word w))), ?_⟩
  have sign (c : ZMod 2) : bitSign c = 1 - 2 * if c = 1 then 1 else 0 := by
    rw [bitSign_zmod]
    split_ifs <;> norm_num
  simp only [correlation, walsh, ← bitSign_add]
  simp only [sign, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, card_word, nsmul_eq_mul, mul_one]

/-- The linearity of a uniform S-box is `O(√(N w))`, with Gaussian tails. -/
theorem ex_exp_linearity_le (large : 2 ≤ w) :
    ((unif (SBox w)).ex fun T => exp (linearity T ^ 2 / (8 * N w))) ≤ exp (4 * w) := by
  let Pairs := Word w × {β : Word w // β ≠ 0}
  have : Nonempty Pairs := ⟨0, 1, fun zero => one_ne_zero (congrFun zero ⟨0, by omega⟩)⟩
  have few : Fintype.card Pairs ≤ N w * N w := by
    rw [Fintype.card_prod, ← card_word]
    exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)
  have one (p : Pairs) : ((unif (SBox w)).ex fun T => exp (correlation T p.1 p.2 ^ 2 / (8 * N w))) ≤ (N w + 1 : ℕ) := by
    rw [show (8 * N w : ℝ) = 2 * (4 * N w) by ring]
    exact (ex_exp_sq_le (by positivity) (correlation_tails large p.1 p.2.2)
      fun T : SBox w => correlation_mem T _ _).trans (Nat.cast_le.2 (card_image_le.trans_eq (card_range _)))
  calc ((unif (SBox w)).ex fun T => exp (linearity T ^ 2 / (8 * N w)))
      ≤ (unif (SBox w)).ex fun T => ∑ p : Pairs, exp (correlation T p.1 p.2 ^ 2 / (8 * N w)) :=
        Law.ex_mono _ fun T => by
          obtain ⟨p, largest⟩ := exists_eq_ciSup_of_finite (f := fun p : Pairs => |correlation T p.1 p.2|)
          rw [linearity, ← largest, sq_abs]
          exact single_le_sum (f := fun p : Pairs => exp (correlation T p.1 p.2 ^ 2 / (8 * N w)))
            (fun _ _ => (exp_pos _).le) (mem_univ p)
    _ ≤ (Fintype.card Pairs * (N w + 1) : ℕ) := by
        rw [Law.ex_sum, Nat.cast_mul, ← nsmul_eq_mul (Fintype.card Pairs)]
        exact sum_le_card_nsmul _ _ _ fun p _ => one p
    _ ≤ (N w * N w * (N w * N w) : ℕ) := by
        have four := (four_le_card_word large).trans_eq (card_word w)
        exact Nat.cast_le.2 (Nat.mul_le_mul few (by nlinarith))
    _ = 2 ^ (4 * w) := by push_cast; ring
    _ ≤ exp 1 ^ (4 * w) := pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _
    _ = exp (4 * w) := by rw [← exp_nat_mul]; push_cast; rw [mul_one]

end SecretSBoxes.LowDegree
