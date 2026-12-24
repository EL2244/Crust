import EKEX.Sessions.ModifiedGame
import Shared.Probability.Concentration.Hoeffding
import Shared.LinearAlgebra.Estimates

/-! # Few sessions have a second batch

In the game without seeds the sessions are independent, and each goes on after its first batch with probability about 1/250. So Hoeffding's
inequality applies. -/

noncomputable section
namespace EKEX.Implementation
open Finset
variable {P : Protocol} (I : Implementation P) {n : ℕ}

/-- 1 if more than 2²⁵ sessions have a second batch, and 0 otherwise. -/
def crowded (x : Fin n → I.Transcript) : ℝ := if 2 ^ 25 < #{j | (x j 1).isSome} then 1 else 0

/-- The first batch does not end the session. -/
abbrev GoesOn (s : I.Play) : Prop := ¬((s.1 0).verdict = .accepted ∨ (s.1 0).verdict = .stopped)

theorem goesOn_of_second {H : Hash} {s : I.Play} (second : ((I.settled H s).transcript 1).isSome) : I.GoesOn s := fun ends => by
  rw [Result.transcript, settled, settle, List.finRange_succ, Fate.reached, ite_eq_left ends] at second
  cases second

variable (admissible : I.Admissible) (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ 1 / 250)
include admissible fails

theorem pr_goesOn : (law I.play).pr I.GoesOn ≤ 1 / 240 := by
  obtain ⟨joint, played, ideal, agree, -⟩ := admissible.faithful
  have coupling := played.pr_le I.GoesOn
  rw [Law.pr_prod'] at coupling
  simp only [GoesOn, Law.ex_const, Law.pr_map joint] at coupling
  rw [← Law.pr_pi_apply (fun _ : Fin 8 => P.batch) 0, ← Law.iid, ← ideal, Law.pr_map] at fails
  refine coupling.trans ((add_le_add (le_trans (Law.pr_mono_support _ fun x mem goes accepts => goes ?_) fails) le_rfl).trans (by norm_num))
  cases outcome : x.1 0 with
  | stopped => exact .inr rfl
  | completed B => exact .inl (Protocol.verdict_eq_accepted.2 (agree x mem 0 B outcome ▸ accepts))

theorem pr_many_go_on (few : n ≤ 2 ^ 32) : (((law I.play).iid (Fin n)).pr fun plays => 2 ^ 25 < #{j | I.GoesOn (plays j)}) ≤ 1 / 2 ^ 190 := by
  obtain rfl | pos := n.eq_zero_or_pos
  · rw [Law.pr_eq_zero _ (by simp)]; positivity
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have few : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast few
  obtain ⟨ε, large, total⟩ : ∃ ε : ℝ, 1 / 2 ^ 9 ≤ ε ∧ n * ε = 2 ^ 23 := ⟨2 ^ 23 / n, (le_div_iff₀ pos).2 (by linarith), mul_div_cancel₀ _ pos.ne'⟩
  have tail := Law.hoeffding_count_upper (S := (univ : Finset (Fin n))) (E := fun _ => I.GoesOn) (ε := ε) (fun _ => law I.play)
    (fun _ _ => I.pr_goesOn admissible fails) (by linarith)
  rw [card_univ, Fintype.card_fin] at tail
  refine (Law.pr_mono _ fun plays many => ?_).trans (tail.trans ?_)
  · exact le_trans (by push_cast; linarith) (Nat.cast_le.2 many.le)
  · rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) (le_trans (by norm_num) ((Real.one_add_pow_le_exp_mul (x := 1) (by norm_num) 190).trans ?_))
    rw [Real.exp_le_exp, sq, ← mul_assoc, mul_assoc 2, total]
    push_cast; linarith

theorem ex_crowded (runs : P.runs ≤ 696) (few : n ≤ 2 ^ 32) :
    ((unif Hash).ex fun H => (unif (Fin n → Seed × Seed)).ex fun seeds => I.crowded fun j => (I.session H (seeds j)).transcript) ≤
      1 / 2 ^ 187 := by
  have ordinary : Strategy.Ordinary (n := n) (fun _ (x : Fin n → I.Transcript) _ => I.crowded x) 0 ∅ :=
    ⟨fun _ _ _ => by unfold crowded; split_ifs <;> simp, fun _ _ _ => by unfold crowded; split_ifs <;> simp,
      fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp⟩
  have near := (abs_le.1 (I.game_near_modified ordinary few runs true)).2
  have modified : I.modified (n := n) (fun _ x _ => I.crowded x) ∅ ≤ 1 / 2 ^ 190 := by
    refine Law.ex_le_const _ fun _ => le_trans ?_ (I.pr_many_go_on admissible fails few)
    rw [Law.pr_eq]
    refine Law.ex_mono _ fun plays => Law.ex_le_const _ fun H => ?_
    have : #{j | ((I.settled H (plays j)).transcript 1).isSome} ≤ #{j | I.GoesOn (plays j)} :=
      card_le_card fun j second => mem_filter.2 ⟨mem_univ j, I.goesOn_of_second (mem_filter.1 second).2⟩
    change I.crowded (fun j => (I.settled H (plays j)).transcript) ≤ _
    unfold crowded
    by_cases many : 2 ^ 25 < #{j | I.GoesOn (plays j)}
    · rw [ite_eq_left many]; split_ifs <;> norm_num
    · rw [ite_eq_right many, ite_eq_right (mt this.trans_lt' many)]
  simp only [game, Law.ex_const, ite_true] at near
  linarith

end EKEX.Implementation
