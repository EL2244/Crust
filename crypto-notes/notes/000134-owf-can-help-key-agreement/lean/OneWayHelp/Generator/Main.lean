import OneWayHelp.Generator.Time
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-!
# A pseudorandom generator from any one-way function, by a uniform black-box reduction

Theorem 8.4 of the paper, which cites it from Håstad, Impagliazzo, Levin and Luby. The proof goes from a distinguisher
to a test for one column of bits (`Hybrids`), from the test to a predictor for these bits (`Learning`), and from the
predictor to an inverter (`Inversion`). `Reduction` joins the three steps and `Time` bounds their running time. It
remains to fix the distinguisher's coins and to choose the accuracy.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Cryptography Hill Filter

/-- A polynomial bound is rounded up to a power of two, whose exponent is then far below the length. -/
theorem exists_accuracy {B : ℕ → ℕ} (hB : PTime enc B) :
    ∃ (μ : ℕ → ℕ) (d : ℕ), PTime enc μ ∧ (PTime enc fun n => 2 ^ μ n) ∧
      ∀ᶠ n in atTop, B n ≤ 2 ^ μ n ∧ 2 ^ μ n ≤ n ^ d ∧ 4 * μ n ≤ n := by
  have hμ : PTime enc fun n => Nat.log 2 (B n + 1) + 1 := by ptime
  have small : PTime enc fun n => 2 ^ (Nat.log 2 (B n + 1) + 1) :=
    .powNat (.const 2) hμ ((hB.succ.mulNat (.const 2)).pbound.of_le fun n =>
      Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)))
  obtain ⟨d, hd⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound small.pbound)
  refine ⟨_, d, hμ, small, ?_⟩
  filter_upwards [hd, (by growth : ∀ᶠ n : ℕ in atTop, n ^ (d * 4) ≤ 2 ^ n)] with n poly far
  refine ⟨(Nat.le_succ _).trans (Nat.lt_pow_succ_log_self one_lt_two _).le, poly,
    (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_ far)⟩
  rw [pow_mul', pow_mul n]
  exact Nat.pow_le_pow_left poly 4

variable {n N : ℕ}

/-- A randomized distinguisher keeps half of its bias for a noticeable fraction of its coins. -/
theorem le_inversionRate_bind {Ω : Type} (coins : Law Ω) (φ : Layout n) (f : Str n → Str n) (D : Ω → Str N → Bool)
    {q μ : ℕ} (hq : 0 < q) (biased : 2 / q ≤ coins.ex fun ρ => bias φ f (D ρ)) (large : 4 * μ ≤ n)
    (fine : 12 * (height n + 1) * (q * N * columns n) ≤ 2 ^ μ) :
    1 / (q * (2 ^ μ) ^ 9) ≤ inversionRate f fun y => coins.bind fun ρ => inverter φ f (D ρ) (2 ^ μ) (3 * μ) y := by
  have pos : (0 : ℝ) < 1 / q := by positivity
  have each (ρ : Ω) :
      (bias φ f (D ρ) - 1 / q) * (1 / (2 ^ μ) ^ 9) ≤ inversionRate f (inverter φ f (D ρ) (2 ^ μ) (3 * μ)) := by
    obtain good | poor := le_total (1 / q : ℝ) (bias φ f (D ρ))
    · have one : bias φ f (D ρ) ≤ 1 := (sub_le_self _ (Law.pr_nonneg ..)).trans (Law.pr_le_one ..)
      exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans (le_inversionRate φ f (D ρ) hq good large fine)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
        (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
  refine le_trans ?_ ((coins.ex_mono each).trans_eq (Law.ex_comm ..))
  rw [Law.ex_mul_const, Law.ex_sub, Law.ex_const, ← one_div_mul_one_div]
  rw [div_eq_mul_one_div] at biased
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Generator

open Complexity Cryptography Hill Filter Generator

set_option synthInstance.maxSize 1024 in
/-- **Theorem 8.4.** -/
theorem exists_generator : Nonempty Generator := by
  obtain ⟨r, seed, hr, hseed, uniform⟩ : PSample enc fun n => unif (Public n × Secret n) := by ptime
  refine ⟨{
    seed := r
    run := fun {n} f _ x j => output (next (layout n) f (seed n x).1) j (seed n x).2
    seed_time := hr.polyTime
    run_time := ?_
    secure := fun c => ?_ }⟩
  · intro α Q A _ _ e O n N f x hn hN hf hx
    have start : PTime e fun a => seed (n a) (x a) := hseed.pull (fun a => ⟨n a, x a⟩) (PTree.node hn hx)
    have output := oTime_output hn hf
    clear hf hseed
    oracletime
  obtain ⟨μ, d, hμ, small, fits⟩ :=
    exists_accuracy (B := fun n => 12 * (height n + 1) * (2 * n ^ c * n ^ c * columns n)) (by ptime)
  obtain ⟨n₀, fits⟩ := eventually_atTop.1 fits
  refine ⟨c + 1 + d * 9, n₀ + 2, ?_⟩
  intro α Q A _ _ e O n N f D hn hN hf hD
  obtain ⟨coins, test, hcoins, htest, same⟩ := hD.common (Z := fun _ _ => Bool) (by ptime)
  refine ⟨fun a y => (unif (Str (coins a))).bind fun ρ =>
    inverter (layout (n a)) (f a) (test a ρ) (2 ^ μ (n a)) (3 * μ (n a)) y, ?_, fun a large short biased => ?_⟩
  · exact (OPPT.unif (by ptime)).bind (oppt_inverter hn.weaken.weaken (by oracletime) hN.weaken.weaken (by oracletime)
      (hμ.pull n hn).weaken.weaken (small.pull n hn).weaken.weaken PTime.var.weaken)
  obtain ⟨fine, poly, far⟩ := fits (n a) (by omega)
  have pos : 0 < n a := by omega
  refine le_trans ?_ (le_inversionRate_bind _ _ _ _ (q := 2 * n a ^ c) (by positivity) ?_ far
    (le_trans (by gcongr) fine))
  · have : 2 * n a ^ c * (2 ^ μ (n a)) ^ 9 ≤ n a ^ (c + 1 + d * 9) := by
      rw [pow_add, pow_succ' (n a), pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left poly 9)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this)
  · refine le_of_eq_of_le (by push_cast; field_simp) (biased.trans_eq ?_)
    simp only [preference, bias, same, uniform, pr_law, Law.ex_sub]
    exact congrArg₂ _ (Law.ex_comm ..) (Law.ex_comm ..)

end OneWayHelp
