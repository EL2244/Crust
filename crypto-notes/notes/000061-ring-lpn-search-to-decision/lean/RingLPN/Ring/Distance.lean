import RingLPN.Ring.Ideals
import RingLPN.Ring.Parity
import Shared.Algebra.Codes.Volume

/-!
# The distance of a random quasi-cyclic code

This is the union bound of Lemma 7.4 once more, for errors in place of erasures. It lets every solver recognize the secret
among any number of candidates, and so it replaces the paper's two verification steps.
-/

noncomputable section
namespace RingLPN
open Complexity Filter Finset Cyclic

namespace Cyclic
variable {n : ℕ} [NeZero n]

/-- Eight uniform windows of length `h` rarely have as few as `h` ones between them. -/
theorem pr_light_windows_le (x : R n) (p : ZMod n) :
    ((unif (Fin 8 → R n)).pr fun a =>
      ∑ t, hammingNorm ((a t * x).window (dim (Ideal.span {x})) p) ≤ dim (Ideal.span {x})) ≤
        (1 / 12) ^ dim (Ideal.span {x}) := by
  set h := dim (Ideal.span {x})
  have one : ((unif (R n)).ex fun a => (1 / 7 : ℝ) ^ hammingNorm ((a * x).window h p)) = (4 / 7) ^ h := by
    have total := Code.sum_pow_hammingDist (0 : Fin h → F2) (1 / 7 : ℝ)
    simp only [hammingDist_zero_right] at total
    rw [ex_unif_comp (law_window_mul x p) fun v => (1 / 7 : ℝ) ^ hammingNorm v, ex_unif, total]
    norm_num [← div_pow, h]
  calc _ ≤ (unif (Fin 8 → R n)).ex fun a => 7 ^ h * ∏ t, (1 / 7 : ℝ) ^ hammingNorm ((a t * x).window h p) := by
        simp only [prod_pow_eq_pow_sum]
        refine Law.pr_le_ex _ (fun _ => by positivity) fun a light => ?_
        rw [one_div_pow, mul_one_div, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) light
    _ = (7 * (4 / 7) ^ 8) ^ h := by
        rw [Law.ex_const_mul, ex_unif_prod fun _ (a : R n) => (1 / 7 : ℝ) ^ hammingNorm ((a * x).window h p), one,
          prod_const, card_univ, Fintype.card_fin, mul_pow, pow_right_comm]
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- A light codeword has a light window. -/
theorem pr_light_le (x : R n) :
    ((unif (Fin 8 → R n)).pr fun a => ∑ t, (a t * x).weight < n) ≤ n * (1 / 12) ^ dim (Ideal.span {x}) := by
  refine le_trans (Law.pr_mono _ fun a light => ?_)
    ((Law.pr_exists_le_card_mul_const _ (pr_light_windows_le x)).trans_eq (by rw [ZMod.card]))
  exact (exists_light_window (dim (Ideal.span {x})) fun t => a t * x).imp fun p share => Nat.le_of_mul_le_mul_left
    (share.trans ((Nat.mul_le_mul_left _ light.le).trans_eq (mul_comm ..))) (NeZero.pos n)

/-- The codeword of the message `Φ` is light only if all eight multipliers have even weight. -/
theorem pr_light_Φ_le : ((unif (Fin 8 → R n)).pr fun a => ∑ t, (a t * Φ).weight < n) ≤ (1 / 2) ^ 8 := by
  rw [← pr_parity (n := n) 0]
  refine (Law.pr_mono _ fun a light t => ?_).trans_eq (pr_unif_forall (ι := Fin 8) fun a : R n => a.parity = 0)
  refine (F2.eq_zero_or_one _).resolve_right fun odd => light.not_ge (le_trans ?_ (single_le_sum (by simp) (mem_univ t)))
  simp [R.mul_Φ, odd, R.weight_eq_sum]

end Cyclic

/-- A random quasi-cyclic code with eight blocks has distance at least `n`, except with probability `1 / 200`. -/
theorem pr_light_codeword_le : ∀ᶠ n : Nat.Primes in cofinite,
    ((unif (Fin 8 → R n)).pr fun a => ∃ x : R n, x ≠ 0 ∧ ∑ t, (a t * x).weight < n.val) ≤ 1 / 200 := by
  filter_upwards [(eventually_ge_atTop (2 ^ 21)).primes] with n large
  have odd : Odd n.val := n.2.odd_of_ne_two (by omega)
  let Light (x : R n) (a : Fin 8 → R n) : Prop := ∑ t, (a t * x).weight < n
  -- a nonzero message is `Φ`, or else `x` or `x + Φ` for a nonzero `x` of even weight
  have split : ((unif _).pr fun a => ∃ x, x ≠ 0 ∧ Light x a) ≤ (unif _).pr (Light Φ) +
      (unif _).pr fun a => ∃ x : R n, x ≠ 0 ∧ x.parity = 0 ∧ (Light x a ∨ Light (x + Φ) a) := by
    refine Law.pr_le_add _ fun a ⟨x, nonzero, light⟩ => (eq_or_ne x Φ).imp (fun eq : x = Φ => eq ▸ light) fun ne => ?_
    obtain even | one := F2.eq_zero_or_one x.parity
    · exact ⟨x, nonzero, even, .inl light⟩
    · exact ⟨x + Φ, mt CharTwo.add_eq_zero.1 ne, by simp [one, R.parity_Φ odd], .inr (by simpa)⟩
  have others := pr_exists_even_le odd (unif _) (fun x a => Light x a ∨ Light (x + Φ) a) (C := n + n) (z := 1 / 12)
    (by positivity) (by norm_num) (by norm_num) fun x even => by
      have larger : dim (Ideal.span {x}) ≤ dim (Ideal.span {x + Φ}) := dim_mono <|
        Ideal.span_singleton_le_span_singleton.2 ⟨1 + Φ, by simp [mul_add, R.mul_Φ, even, R.parity_Φ odd]⟩
      rw [add_mul]
      exact (Law.pr_or_le ..).trans (add_le_add (pr_light_le x) ((pr_light_le _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) larger) n.val.cast_nonneg)))
  have small : n * (4 * (1 / 12) : ℝ) ^ leastDim n ≤ (2 / 3) ^ 21 :=
    calc _ ≤ 2 ^ leastDim n * (4 * (1 / 12) : ℝ) ^ leastDim n :=
          mul_le_mul_of_nonneg_right (mod_cast lt_two_pow_leastDim.le) (by positivity)
      _ = (2 / 3) ^ leastDim n := by rw [← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ_of_le (Nat.le_log_of_pow_le one_lt_two large))
  have message : (unif _).pr (Light Φ) ≤ _ := pr_light_Φ_le
  exact split.trans (by linarith)

end RingLPN
