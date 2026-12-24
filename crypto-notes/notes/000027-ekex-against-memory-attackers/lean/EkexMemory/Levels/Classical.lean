import EkexMemory.Levels.Batch
import EkexMemory.Levels.Table
import EKEX.Sessions.Security

/-! # One batch against a classical Eve

Her queries are a list of guesses at Bob's string. Replacing the runs is enough for circuits and for machines of up to 2¹²² steps. The last ten bits
come from eKEX's potential. -/

noncomputable section
namespace EkexMemory
open EKEX Finset
set_option exponentiation.threshold 3000
open Tails
variable {P : Protocol} {R : RunModel P} {O : Observers} {U q scale : ℝ}

namespace Of402
variable (N : Of402 R O)
include N

/-- An Eve with `q` guesses and at most 2¹⁹⁸ √q gates. -/
theorem hardToGuess (q0 : 0 ≤ q) (few : q ≤ 2 ^ 133) (low : 2 ^ 150 ≤ U) (high : U ^ 2 ≤ 2 ^ 396 * q) :
    P.HardToGuess O 280 U (2 ^ 220) q (q / 2 ^ 166) (2 ^ 24) := by
  intro guesses A short
  have top : U ≤ 2 ^ 265 := le_of_sq_le_sq (by linarith) (by positivity)
  have batch := N.batch_le 0.501 0.6338139 (3 / 2 ^ 276) 587261 (by decide +kernel) (p := fun y => (guesses y.1).pr (y.2 ∈ ·))
    (fun _ => Law.pr_nonneg _ _) q0 (e := q / 2 ^ 168) (j := 200) (by positivity) fun π views => by
      have := (N.hides low le_rfl).guesses_le (ε := 0.0006) (τ' := 0.001) (n := 19) (j := 200) (by norm_num) (by unfold leak; linarith)
        (by simp [N.firstDegree]) (by simp [N.balance, N.degree]) A short q0 (by linarith) (by decide) (by simp [N.runs]) π views (fun _ => True)
        fun _ _ _ => Iff.rfl
      simp only [ite_true, Law.pr_true, one_mul, Pattern.guessBound] at this
      exact this.trans (add_le_add (mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (min_le_left _ 200)).trans (by norm_num)) q0) (by ring_nf; linarith only [high, q0]))
  push_cast at batch
  rw [Protocol.onAccepted]
  linarith only [batch, q0]

theorem nearness_eq (c : ℕ) : R.nearness c = ((1 - below 398 500000 (226 - c)) / 2 : ℚ) := by
  rw [Rat.cast_div, ← pr_ge (by decide) (by omega), Layout.nearness, N.size, N.degree]
  norm_num

theorem sqrt_nearness_le (c : ℕ) : √(R.nearness c) ≤ near c := by
  rw [Real.sqrt_le_iff]
  rcases lt_or_ge c 12 with listed | later
  · rw [N.nearness_eq, ← Rat.cast_pow, Rat.cast_le, Rat.cast_nonneg]
    exact near_spec c listed
  · rw [near, List.getD_eq_default _ _ (by exact later)]
    exact ⟨by norm_num, (div_le_div_of_nonneg_right (Law.pr_le_one _ _) zero_le_two).trans (by norm_num)⟩

/-- The potential bounds the usual patterns. -/
theorem usual_le (low : 1 / 2 ^ 10 ≤ scale) (high : scale ≤ 1) {guesses : P.Messages → Law (List P.String)}
    (A : O.AmplifiesCounts guesses 280 (498 * 2 ^ 264 * scale) (2 ^ 220) (2 ^ 24))
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ scale * 2 ^ 122) (π : Pattern R) (views) [DecidablePred (Unusual R π.hidden)] :
    ((unif P.String).ex fun a => if Unusual R π.hidden a then 0 else π.value ∅ ∅ views (fun y => (guesses y.1).pr (y.2 ∈ ·)) a) ≤
      scale * ((0.55 + 0.2 * if #π.hidden < 280 then 1 else 0) / 2 ^ 32) := by
  classical
  have nonneg : 0 ≤ scale := by linarith
  by_cases rare : #π.hidden < 255 ∨ 336 ≤ #π.hidden
  · exact Law.ex_le_const _ fun a => (ite_eq_left (Or.inl rare)).trans_le (by split_ifs <;> positivity)
  have even (a) : Unusual R π.hidden a ↔ ¬R.Even π.hidden 86 a := or_iff_right rare
  simp only [even, ite_not]
  have root : scale ≤ √scale := Real.le_sqrt_of_sq_le (by nlinarith only [nonneg, high])
  have most : ((rates.q : ℚ) : ℝ) = 2 ^ 122 := by simp [rates]
  obtain ⟨Z, bounded, above⟩ := (N.hides (by linarith) le_rfl).potential_le (scale := scale) rates A (by rwa [most]) (by rw [most]; linarith)
    (by simp only [rates]; push_cast; linarith) (by simp only [rates, leak]; push_cast; linarith) (by simp only [rates]; push_cast; linarith)
    (by rw [N.nearness_eq]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left
      (Rat.cast_le.2 (show (1 / 2 ^ 20 : ℚ) ≤ _ by decide +kernel)) (by positivity)))
    N.sqrt_nearness_le N.degree.symm π (fun g => (card_filter_le _ _).trans (show #π.hidden ≤ 335 by omega)) gaps 0 (by decide)
    (by rw [N.firstDegree, N.size, N.degree]; decide)
  rw [show rates.finest + gaps.sum = 217 by decide] at bounded
  obtain ⟨fewer, more⟩ := potentials_le
  generalize rates.potentials gaps 0 = entries at fewer more above
  have positions (i : ℕ) (b : ℝ) (enough : i ≤ #π.hidden) (few : i ≤ 280) (lt : 217 < i)
      (entry : (entries.getD i 0 : ℝ) ≤ 0.99 * b * (i - 217 : ℕ) * 2 ^ 28) : ((unif P.String).ex fun a =>
        if R.Even π.hidden 86 a then π.value ∅ ∅ views (fun y => (guesses y.1).pr (y.2 ∈ ·)) a else 0) ≤ scale * (b / 2 ^ 32) := by
    obtain ⟨J, hidden, rfl⟩ := exists_subset_card_eq enough
    refine le_of_mul_le_mul_left ((Pattern.ex_value_le_potential (d := #J - 217) (by simp [N.balance, N.degree]) hidden (by omega)).trans
      ((bounded ∅ views J hidden le_rfl few).trans ((above.2 _ few).trans ?_))) (mul_pos (by norm_num) (Nat.cast_pos.2 (by omega)))
    linarith only [mul_le_mul_of_nonneg_left entry nonneg]
  rw [← Nat.cast_le (α := ℝ)] at fewer more
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at fewer more
  split_ifs with small
  · exact positions 255 _ (by omega) (by decide) (by decide) (by push_cast; linarith only [fewer])
  · exact positions 280 _ (by omega) le_rfl (by decide) (by push_cast; linarith only [more])

/-- A simulated machine of `scale * 2¹³²` steps. -/
theorem hardToGuess_large (low : 1 / 2 ^ 10 ≤ scale) (high : scale ≤ 1) :
    P.HardToGuess O 280 (498 * 2 ^ 264 * scale) (2 ^ 220) (scale * 2 ^ 122) (0.98 * scale / 2 ^ 32) (2 ^ 24) := by
  classical
  intro guesses A short
  have nonneg : 0 ≤ scale := by linarith
  obtain ⟨labels, likely, batch⟩ := N.exists_labels
  have batch := batch (p := fun y => (guesses y.1).pr (y.2 ∈ ·)) (bound := fun S => scale * (2 ^ 122 * 0.502 ^ #S +
    (500 / 2 ^ 32 * (unif P.String).pr (Unusual R S) + (0.55 + 0.2 * if #S < 280 then 1 else 0) / 2 ^ 32))) (fun _ => Law.pr_nonneg _ _) fun π views => by
      have unusual := (N.hides (by linarith) le_rfl).guesses_le (ε := 0.0014) (τ' := 0.002) (n := 19) (j := 170) (by norm_num) (by unfold leak; linarith)
        (by simp [N.firstDegree]) (by simp [N.balance, N.degree]) A short (by positivity) (by linarith) (by decide) (by simp [N.runs]) π views
        (Unusual R π.hidden) fun a b same => or_congr_right (not_congr (forall₂_congr fun g x => by
          rw [filter_congr (q := fun j => R.half j = g ∧ j ∉ π.hidden ∧ b j = x) fun j _ =>
            and_congr_right fun _ => and_congr_right fun out => by rw [same j out]]))
      have replacement : Pattern.guessBound (scale * 2 ^ 122) (scale * 2 ^ 122) (2 * 0.002) 0.002
          (0.29 * (0.0008 / 2 ^ 283 * (498 * 2 ^ 264 * scale)) ^ 2 / 0.0014) 19 170 ≤ scale * (500 / 2 ^ 32) := by
        unfold Pattern.guessBound
        ring_nf; linarith only [mul_le_mul_of_nonneg_left high nonneg, nonneg]
      rw [show (1 / 2 + 0.002 : ℝ) = 0.502 by norm_num] at unusual
      refine le_trans ?_ ((add_le_add unusual (N.usual_le low high A short π views)).trans ?_)
      · rw [← Law.ex_add]
        exact Law.ex_mono _ fun a => by split_ifs <;> simp
      · linarith only [mul_le_mul_of_nonneg_left replacement ((unif P.String).pr_nonneg (Unusual R π.hidden))]
  have mean := batch.trans (Law.ex_mono _ (ψ := fun v => scale * (2 ^ 122 * (if 269 ≤ #{i | v i ≠ .discarded} then 0.502 ^ #{i | v i = .hidden} else 0) +
    (500 / 2 ^ 32 * (unif P.String).pr (Unusual R {i | v i = .hidden}) + (0.55 + 0.2 * if #{i | v i = .hidden} < 280 then 1 else 0) / 2 ^ 32))) fun v => by
      have := (unif P.String).pr_nonneg (Unusual R {i | v i = .hidden})
      split_ifs <;> first | exact le_rfl | positivity)
  simp only [Law.ex_const_mul, Law.ex_add, Law.ex_div_const, Law.ex_const] at mean
  rw [← Law.pr_eq] at mean
  have guessing := N.guessing likely 0.502 0.6345477 (1 / 2 ^ 274) 587738 (by decide +kernel)
  have few := N.few_hidden likely 280 0.06 (by decide +kernel)
  push_cast at guessing few
  rw [Protocol.onAccepted]
  linarith only [mean, nonneg, mul_le_mul_of_nonneg_left guessing nonneg, mul_le_mul_of_nonneg_left few nonneg,
    mul_le_mul_of_nonneg_left (N.unusual likely) nonneg]

end Of402
end EkexMemory
