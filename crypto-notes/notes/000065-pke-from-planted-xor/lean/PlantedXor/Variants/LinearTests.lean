import PlantedXor.Statements
import Shared.Algebra.Codes.Krawtchouk
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Bias
import Shared.Probability.RandomLinear

/-!
# Linear tests (Lemma 9.5)

A linear test `v` of the XOR is the parity of the secret set within the codeword `vᵀ H`. By Hoeffding's inequality, all
nonzero codewords are nearly balanced. The bias of the parity is then a value of a Krawtchouk polynomial near the middle,
which we bound by the three-term recurrence, where the paper uses the generating function.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Matrix Code

namespace Variants
variable {L M t : ℕ} {ρ : ℝ}

theorem abs_krawtchouk_le {w : ℕ} (le : w ≤ M) (nonneg : 0 ≤ ρ) (balanced : |(M - 2 * w : ℝ)| ≤ ρ * M / 3) (half : 2 * t ≤ M)
    (few : 6 * t ≤ ρ ^ 2 * M) : ∀ k ≤ t, |krawtchouk M k w| ≤ M.choose k * ρ ^ k
  | 0, _ => by simp
  | 1, _ => by
    rw [krawtchouk_one le, Nat.choose_one_right, pow_one]
    linarith [mul_nonneg nonneg (Nat.cast_nonneg M)]
  | k + 2, small => by
    have older := abs_krawtchouk_le le nonneg balanced half few k (by omega)
    have newer := abs_krawtchouk_le le nonneg balanced half few (k + 1) (by omega)
    have step {i : ℕ} (h : i ≤ M) : (M.choose (i + 1) * (i + 1) : ℝ) = M.choose i * (M - i) := by
      rw [← Nat.cast_sub h]
      exact_mod_cast Nat.choose_succ_right_eq M i
    have first := step (i := k) (by omega)
    have second : (M.choose (k + 2) * ((k + 1 : ℕ) + 1) : ℝ) = _ := step (i := k + 1) (by omega)
    have small : (k + 2 : ℝ) ≤ t := by exact_mod_cast small
    have half : (2 * t : ℝ) ≤ M := by exact_mod_cast half
    have start : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have rest : (0 : ℝ) ≤ M - k := by linarith
    have pos : (0 : ℝ) < k + 2 := by linarith
    have key : ρ * M / 3 * ρ + (k + 1) ≤ (M - (k + 1)) * ρ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (M / 2 : ℝ) ≤ M - (k + 1)) (sq_nonneg ρ)]
    push_cast at second
    refine le_of_mul_le_mul_left ?_ pos
    calc (k + 2) * |krawtchouk M (k + 2) w|
        = |(M - 2 * w) * krawtchouk M (k + 1) w - (M - k) * krawtchouk M k w| := by
          rw [← krawtchouk_add_two le, abs_mul, abs_of_pos pos]
      _ ≤ ρ * M / 3 * (M.choose (k + 1) * ρ ^ (k + 1)) + (M - k) * (M.choose k * ρ ^ k) := by
          grw [abs_sub, abs_mul, abs_mul, abs_of_nonneg rest, balanced, newer, older]
      _ = M.choose (k + 1) * ρ ^ k * (ρ * M / 3 * ρ + (k + 1)) := by linear_combination (-ρ ^ k) * first
      _ ≤ M.choose (k + 1) * ρ ^ k * ((M - (k + 1)) * ρ ^ 2) := by gcongr
      _ = (k + 2) * (M.choose (k + 2) * ρ ^ (k + 2)) := by linear_combination (-ρ ^ (k + 2)) * second

/-- A nearly balanced word meets a random set of `t` positions in a nearly unbiased parity. -/
theorem abs_bias_fixedWeight_le {x : Str M} (nonneg : 0 ≤ ρ) (balanced : |∑ j, bitSign (x j)| ≤ ρ * M / 3) (half : 2 * t ≤ M)
    (few : 6 * t ≤ ρ ^ 2 * M) : |(fixedWeight M t).bias x| ≤ ρ ^ t := by
  have le : t ≤ M := by omega
  have pos : (0 : ℝ) < M.choose t := Nat.cast_pos.2 (Nat.choose_pos le)
  have bias : (fixedWeight M t).bias x = krawtchouk M t (hammingNorm x) / M.choose t := by
    have sphere := sum_sphere_bitSign x t
    rw [Fintype.card_fin] at sphere
    rw [← sphere, Law.bias, Law.ex_eq_sum_mass, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mass_fixedWeight le]
    split_ifs <;> ring
  have excess : ∑ j, bitSign (x j) = M - 2 * hammingNorm x := by
    have sign (b : F2) : bitSign b = 1 - 2 * if b = 0 then 0 else 1 := by
      obtain rfl | rfl := F2.eq_zero_or_one b <;> norm_num [bitSign_zero, bitSign_one]
    simp [sign, hammingNorm_eq_sum, Finset.mul_sum]
  rw [bias, abs_div, abs_of_pos pos, div_le_iff₀' pos]
  exact abs_krawtchouk_le (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin M)) nonneg (excess ▸ balanced) half few t
    le_rfl

/-- Hoeffding's inequality for one codeword. -/
theorem pr_unbalanced (pos : 0 < M) (nonneg : 0 ≤ ρ) (large : 36 * L ≤ ρ ^ 2 * M) :
    ((unif (Str M)).pr fun x => ρ * M / 3 ≤ |∑ j, bitSign (x j)|) ≤ 2 / 2 ^ (2 * L) := by
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 pos
  rw [unif_fun]
  refine (Law.hoeffding_centered_abs (μ := fun _ : Fin M => unif F2) (X := fun _ b => bitSign b) (S := Finset.univ)
    (c := fun _ => 1) (v := M) (fun _ _ => by simp [ex_unif_F2, bitSign_zero, bitSign_one])
    (fun _ _ b => (abs_bitSign b).le) (by simp) (by positivity)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv]
  gcongr
  calc (2 : ℝ) ^ (2 * L) ≤ Real.exp 1 ^ (2 * L) := by grw [Real.exp_one_gt_two]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, le_div_iff₀ (by positivity)]
      push_cast
      linarith [mul_le_mul_of_nonneg_right large pos.le]

end Variants

open Variants in
/-- **Lemma 9.5.** -/
theorem resists_linear_tests : ResistsLinearTests := by
  intro L M t short weight
  obtain ⟨ρ, nonneg, square⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = 40 * L / M := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  rw [← square, Real.rpow_div_two_eq_sqrt _ (sq_nonneg ρ), Real.sqrt_sq nonneg, Real.rpow_natCast]
  rcases le_or_gt 1 (ρ ^ t) with trivial | below
  · exact (Law.pr_eq_zero _ fun H => not_not.2 fun v _ => (Law.abs_bias_le_one _ v).trans trivial).trans_le (by positivity)
  have pos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by rintro rfl; simp at below)) weight
  have small : ρ ≤ 1 := not_lt.1 fun h => below.not_ge (one_le_pow₀ h.le)
  rw [eq_div_iff (Nat.cast_pos.2 pos).ne'] at square
  have short : (t : ℝ) ≤ L := Nat.cast_le.2 short
  have rows : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have half : (2 * t : ℝ) ≤ M := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ nonneg small : ρ ^ 2 ≤ 1) (Nat.cast_nonneg M)]
  have each (v : Str L) : ((unif (Matrix (Fin L) (Fin M) F2)).pr fun H =>
      v ≠ 0 ∧ ρ * M / 3 ≤ |∑ j, bitSign ((v ᵥ* H) j)|) ≤ 2 / 2 ^ (2 * L) := by
    by_cases zero : v = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    · exact (Law.pr_mono _ fun _ h => h.2).trans
        ((pr_unif_comp (law_vecMul zero) fun x : Str M => ρ * M / 3 ≤ |∑ j, bitSign (x j)|).trans_le
          (pr_unbalanced pos nonneg (by linarith)))
  refine (Law.pr_mono _ fun H biased => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans_eq ?_)
  · by_contra balanced
    refine biased fun v nonzero => ?_
    simp only [Law.bias, Law.ex_map, dotProduct_mulVec]
    exact abs_bias_fixedWeight_le nonneg (not_le.1 fun h => balanced ⟨v, nonzero, h⟩).le (by exact_mod_cast half)
      (by linarith)
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, two_mul, pow_add]
    push_cast
    field_simp

end PlantedXor
