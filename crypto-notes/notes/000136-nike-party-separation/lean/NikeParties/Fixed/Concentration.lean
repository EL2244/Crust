import NikeParties.Basic.Reads
import Shared.Probability.Concentration.SubGaussian
import Shared.Probability.Concentration.Jensen

/-!
# From an average oracle to almost every oracle (Section 7.1)

An experiment is repeated many times with the same oracle, and each repetition is told what the earlier ones have read.
If each goes well in expectation, whatever the earlier ones have revealed, then only an exponentially small fraction of
the oracles can make them go badly on average.
-/

noncomputable section

namespace NikeParties.Fixed

open Cryptography (QueryAlg Agrees Possible given)
open Cryptography.QueryAlg Finset Real

variable {Ω β : Type} (coins : Law Ω) (M : View → Ω → Alg β) (score : β → ℝ)

/-- Run the experiment once with each of the listed coins, and add all that is read to a given partial oracle. -/
def repetitions : List Ω → View → Alg View
  | [], P => ret P
  | ω :: rest, P => (record (M P ω)).bind fun new => repetitions rest (P ++ new)

/-- The coins of the repetitions that come before a uniformly chosen one among `t`. -/
def earlierCoins (t : ℕ) [NeZero t] : Law (List Ω) := (unif (Fin t)).bind fun r => (coins.iid (Fin r)).map List.ofFn

/-- The expected score of one repetition that is told `P`, when the oracle is `T`. -/
def meanScore (P : View) (T : Table) : ℝ := coins.ex fun ω => score ((M P ω).run T.answer)

/-- The expected total score of `t` repetitions, of which the first is told `P`. -/
def totalScore (t : ℕ) (P : View) (T : Table) : ℝ :=
  ∑ r ∈ range t, (coins.iid (Fin r)).ex fun ω => meanScore coins M score ((repetitions M (.ofFn ω) P).run T.answer) T

theorem totalScore_succ (t : ℕ) (P : View) (T : Table) : totalScore coins M score (t + 1) P T =
    coins.ex fun ω =>
      score ((M P ω).run T.answer) + totalScore coins M score t (P ++ (byPoints (M P ω)).trace T) T := by
  rw [totalScore, sum_range_succ', add_comm]
  simp only [totalScore, Law.iid, Law.pi_finCons, List.ofFn_zero, List.ofFn_cons, repetitions, Law.ex_add, Law.ex_sum,
    Law.ex_bind, Law.ex_map, Law.ex_const, run_bind, run_record]
  rfl

variable {coins M score} {μ : Law Table} {q : ℕ} {γ L l : ℝ}

/-- Given the run of an algorithm, the oracle is conditioned on the points that were read and on nothing else. -/
theorem ex_mul_le_of_given {P : View} (hP : Possible μ P) {A : Alg β} (few : A.AtMost q) {first : β → ℝ}
    (nonneg : ∀ a, 0 ≤ first a) {rest : View → Table → ℝ} {c : ℝ}
    (h : ∀ new, Possible μ (P ++ new) → new.length ≤ q * 2 → (given μ (P ++ new)).ex (rest new) ≤ c) :
    ((given μ P).ex fun T : Table => first (A.run T.answer) * rest ((byPoints A).trace T) T) ≤
      ((given μ P).ex fun T : Table => first (A.run T.answer)) * c := by
  simp only [← run_byPoints]
  rw [(byPoints A).ex_given_trace _ fun a new T => first a * rest new T, ← Law.ex_mul_const]
  refine Law.ex_mono_support _ fun T hT => ?_
  obtain ⟨mem, agrees⟩ := hP.mem_support.1 hT
  have both : Possible μ (P ++ (byPoints A).trace T) :=
    ⟨T, mem, Cryptography.agrees_append.2 ⟨agrees, agrees_trace _ T⟩⟩
  rw [Law.ex_const_mul, given_given both]
  exact mul_le_mul_of_nonneg_left (h _ both ((atMost_byPoints few).length_trace_le T)) (nonneg _)

/-- Hoeffding's lemma, for one repetition. -/
theorem ex_exp_score_le (bounded : ∀ a b, score a - score b ≤ L) (hl : 0 ≤ l) {P : View}
    (fair : -γ ≤ μ.ex (meanScore coins M score P)) :
    (coins.ex fun ω => μ.ex fun T => exp (l * (-score ((M P ω).run T.answer) - γ))) ≤ exp (L ^ 2 / 4 * l ^ 2 / 2) := by
  refine le_trans ?_ ((Law.subGaussian_of_sub_le (μ := coins.prod μ) (X := fun w => score ((M P w.1).run w.2.answer))
    fun _ _ _ _ => bounded _ _).neg l)
  rw [Law.ex_prod, Law.ex_neg, Law.ex_prod']
  exact coins.ex_mono fun ω => μ.ex_mono fun T =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_left (neg_le.1 fair) _) hl)

/-- Hoeffding's lemma, applied to one repetition at a time. -/
theorem ex_exp_totalScore_le (few : ∀ P ω, (M P ω).AtMost q) (bounded : ∀ a b, score a - score b ≤ L) (hl : 0 ≤ l)
    {size : ℕ} (fair : ∀ P, Possible μ P → P.length ≤ size → -γ ≤ (given μ P).ex (meanScore coins M score P))
    (t : ℕ) {P : View} (hP : Possible μ P) (room : P.length + t * (q * 2) ≤ size) :
    ((given μ P).ex fun T => exp (l * (-totalScore coins M score t P T - t * γ))) ≤
      exp (t * (L ^ 2 / 4) * l ^ 2 / 2) := by
  induction t generalizing P with
  | zero => simp [totalScore]
  | succ t ih =>
    rw [Nat.succ_mul] at room
    let first (a : β) := exp (l * (-score a - γ))
    let rest (new : View) (T : Table) := exp (l * (-totalScore coins M score t (P ++ new) T - t * γ))
    calc _ ≤ coins.ex fun ω => (given μ P).ex fun T : Table =>
          first ((M P ω).run T.answer) * rest ((byPoints (M P ω)).trace T) T := by
          rw [Law.ex_comm]
          simp only [first, rest, ← exp_add]
          refine Law.ex_mono _ fun T => le_of_eq_of_le (congrArg exp ?_) (coins.jensen_exp _)
          simp only [totalScore_succ, Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_neg, Law.ex_const, Nat.cast_succ]
          ring
      _ ≤ coins.ex fun ω =>
          ((given μ P).ex fun T : Table => first ((M P ω).run T.answer)) * exp (t * (L ^ 2 / 4) * l ^ 2 / 2) :=
        coins.ex_mono fun ω => ex_mul_le_of_given hP (few P ω) (first := first) (fun _ => (exp_pos _).le)
          fun new possible short => ih possible (by rw [List.length_append]; omega)
      _ ≤ exp (L ^ 2 / 4 * l ^ 2 / 2) * exp (t * (L ^ 2 / 4) * l ^ 2 / 2) := by
          rw [Law.ex_mul_const]
          exact mul_le_mul_of_nonneg_right (ex_exp_score_le bounded hl (fair P hP (by omega))) (exp_pos _).le
      _ = _ := by
          rw [← exp_add, Nat.cast_succ]
          exact congrArg exp (by ring)

/-- **Lemma 7.1.** The scores lie in an interval of length `L`, and their mean is at least `-γ` under every partial
oracle no larger than what `t` repetitions can reveal. Then few oracles bring the mean score of a random repetition down
to `-2γ`. -/
theorem concentration (t : ℕ) [NeZero t] (few : ∀ P ω, (M P ω).AtMost q) (bounded : ∀ a b, score a - score b ≤ L)
    (hL : 0 < L) (hγ : 0 ≤ γ)
    (fair : ∀ P, Possible μ P → P.length ≤ t * (q * 2) → -γ ≤ (given μ P).ex (meanScore coins M score P)) :
    (μ.pr fun T =>
      ((earlierCoins coins t).ex fun l => meanScore coins M score ((repetitions M l []).run T.answer) T) ≤ -2 * γ) ≤
      exp (-(2 * (γ ^ 2 * t / L ^ 2))) := by
  have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have tail := Law.pr_ge_le_of_forall_ex_exp_le (t := t * γ)
    (fun l hl => ex_exp_totalScore_le few bounded hl fair t (Cryptography.possible_nil μ) (by simp)) (by positivity)
  rw [Cryptography.given_nil] at tail
  refine (μ.pr_mono fun T h => ?_).trans (tail.trans_eq (congrArg (exp <| -·) (by field_simp; ring)))
  have mean : totalScore coins M score t [] T / t ≤ -2 * γ := by
    simpa only [earlierCoins, totalScore, Law.ex_bind, Law.ex_map, ex_unif, Fintype.card_fin, sum_range] using h
  linarith [(div_le_iff₀ t0).1 mean]

/-- The bound of Lemma 7.1 in the form that suits a union bound over strings of `N` bits. -/
theorem exp_neg_two_mul_le {x : ℝ} {N : ℕ} (h : N ≤ x) : exp (-(2 * x)) ≤ 1 / 4 ^ N := by
  rw [exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (4 : ℝ) ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
    _ ≤ exp 1 ^ (2 * N) := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    _ ≤ exp (2 * x) := by rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith

end NikeParties.Fixed
