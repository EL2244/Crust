import EarlyWarning.Statements.Tests
import EarlyWarning.Limit.Boxes
import Shared.Probability.RandomSubsets

/-!
# A limit for all black-box tests (Section 6.4)

The decoder `A₀` finds the error vectors of weight at most `g`, and is within the baseline. The decoder `A_V` also finds those inside a
secret set `V` of positions, and is strong and monotone. A call tells them apart only if it guesses more than `g` positions of `V`.
-/

noncomputable section
namespace EarlyWarning
open Limit

variable {Coins : Type} {coins : Law Coins} {test : Test (ParityCheck × Syndrome × Coins) (Option ErrorVector)} {g c : ℝ}

/-- Proposition 6.9, for every level `c` that the decoders `A_V` with `b` positions reach. -/
theorem exists_missed_decoder (sound : (decoding coins).IsSound test 60 g) (nonneg : 0 ≤ g) (small : g ≤ 60) {b : ℕ}
    (hb : b ≤ 65536) (level : 2 ^ (g + 0.001 - c) ≤ (b / 65536 : ℝ) ^ t) :
    ∃ A, (decoding coins).MonotoneWorkFactorLE A g c ∧ warns test A ≤ 1 / 2 ^ 20 + 2 ^ (60 - g) * (b / 65536 : ℝ) ^ (⌊g⌋₊ + 1) := by
  obtain ⟨all, card_all, mem_all⟩ : ∃ all : Finset Position, all.card = 65536 ∧ ∀ i, i ∈ all :=
    ⟨.univ, by rw [Finset.card_univ, card_position], Finset.mem_univ⟩
  have nonempty : (all.powersetCard b).Nonempty := Finset.powersetCard_nonempty.2 (card_all ▸ hb)
  let A₀ : Decoder Coins := finding fun e => hammingNorm e ≤ ⌊g⌋₊
  let A (V : Finset Position) : Decoder Coins := finding fun e => hammingNorm e ≤ ⌊g⌋₊ ∨ supp e ⊆ V
  have differ (x) : (unifOn _ nonempty).pr (A · x ≠ A₀ x) ≤ (b / 65536 : ℝ) ^ (⌊g⌋₊ + 1) := by
    by_cases light : hammingNorm (lightSolution x.1 x.2.1) ≤ ⌊g⌋₊
    · rw [Law.pr_eq_zero _ fun V => by simp [A, A₀, finding, light]]
      positivity
    have guessed := pr_powersetCard_superset_le nonempty (t := supp (lightSolution x.1 x.2.1)) fun i _ => mem_all i
    rw [card_all, card_supp, Nat.cast_ofNat] at guessed
    refine (Law.pr_mono _ fun V h => ?_).trans (guessed.trans (pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by norm_num)).2 (by exact_mod_cast hb)) (not_le.1 light)))
    simpa [A, A₀, finding, light] using h
  obtain ⟨V, hV, typical⟩ := (unifOn _ nonempty).exists_mem_le_ex fun V => warns test (A V)
  rw [support_unifOn, Finset.mem_powersetCard] at hV
  refine ⟨A V, finding_monotone (V := V) (fun _ => .inr) (hV.2 ▸ level),
    typical.trans ((ex_warns_le sound.1 (by positivity) differ).trans ?_)⟩
  exact add_le_add (sound.2 A₀ (light_within_baseline nonneg small))
    (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_pos_of_pos two_pos _).le) (by positivity))

theorem black_box_limit : BlackBoxLimit := fun Coins coins g b one_le small b_pos b_le => by
  have pos : (0 : ℝ) < b / 65536 := div_pos (by exact_mod_cast b_pos) (by norm_num)
  rw [show (2 * k : ℝ) = 65536 by norm_num [k_eq]]
  refine fun test sound => exists_missed_decoder sound (by linarith) small (by rw [k_eq] at b_le; omega) (le_of_eq ?_)
  rw [sub_sub_cancel, mul_comm, Real.rpow_mul zero_le_two, Real.two_rpow_logb pos, Real.rpow_natCast]

/-- One choice of `b` rules out the level `c` for all `g` from `low` to `high`. -/
theorem not_attains_between (G b : ℕ) (low high : ℝ) (range : G ≤ low ∧ low ≤ g ∧ g ≤ high ∧ high ≤ 60) (hb : b ≤ 65536 := by norm_num)
    (level : 2 ^ (high + 0.001 - c) ≤ (b / 65536 : ℝ) ^ 384 := by numerical)
    (missed : 1 / 2 ^ 20 + 2 ^ (60 - low) * (b / 65536 : ℝ) ^ (G + 1) < 0.97 := by numerical) :
    ¬(decoding coins).Attains test 60 g c := fun ⟨sound, detects⟩ => by
  obtain ⟨G_le, low_le, le_high, high_le⟩ := range
  obtain ⟨A, strong, quiet⟩ := exists_missed_decoder (c := c) sound (G.cast_nonneg.trans (G_le.trans low_le)) (by linarith) hb
    (le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (t_eq ▸ level))
  refine (le_trans (detects A strong) (quiet.trans (add_le_add le_rfl ?_))).not_gt missed
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    (pow_le_pow_of_le_one (by positivity) ((div_le_one (by norm_num)).2 (by exact_mod_cast hb))
      (Nat.succ_le_succ (Nat.le_floor (G_le.trans low_le)))) (by positivity) (Real.rpow_pos_of_pos two_pos _).le

/-- A test that cannot afford a single call does not tell a perfect decoder from one that always gives up. -/
theorem not_attains_of_slow (slow : 60 < g) (le : g + 0.001 ≤ c) : ¬(decoding coins).Attains test 60 g c := fun ⟨sound, detects⟩ => by
  have none : affordableCalls 60 g = 0 := Nat.floor_eq_zero.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have same := ex_warns_le (none ▸ sound.1) (ν := .pure ()) (A := finding fun _ => False) (B := fun _ => finding fun _ => True)
    zero_le_one fun _ => Law.pr_le_one _ _
  have quiet : warns test (finding fun _ => False) ≤ _ := sound.2 _ fun v _ =>
    (success_finding_le v).trans ((Law.pr_false _).trans_le (Real.rpow_pos_of_pos two_pos _).le)
  have loud : _ ≤ warns test (finding fun _ => True) := detects _ (finding_monotone (V := .univ) (fun _ _ => trivial) (by
    rw [Finset.card_univ, card_position, Nat.cast_ofNat, div_self (by norm_num), one_pow]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
  rw [Law.ex_pure] at same
  norm_num at same quiet loud
  linarith

theorem unattainable_levels : UnattainableLevels := fun Coins coins test => by
  refine ⟨not_attains_between 40 47058 40.5 40.5 (by norm_num), not_attains_between 44 51178 44 44 (by norm_num), fun g low high => ?_⟩
  rcases le_total g 47 with h | low
  · exact not_attains_between 46 53252 46 47 ⟨by norm_num, low, h, by norm_num⟩
  rcases le_total g 53 with h | low
  · exact not_attains_between 47 53831 47 53 ⟨by norm_num, low, h, by norm_num⟩
  rcases le_or_gt g 60 with h | slow
  · exact not_attains_between 53 54516 53 60 ⟨by norm_num, low, h, le_rfl⟩
  · exact not_attains_of_slow slow (by norm_num; linarith)

end EarlyWarning
