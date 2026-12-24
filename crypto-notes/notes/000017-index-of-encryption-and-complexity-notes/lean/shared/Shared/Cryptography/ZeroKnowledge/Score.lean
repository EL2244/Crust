import Shared.Cryptography.Definitions.ZeroKnowledge
import Shared.Probability.Divergence.KullbackLeibler
import Shared.Probability.Entropy.Fano
import Shared.Probability.Entropy.Mixtures

/-! # How a simulator gives itself away

This is the argument of Aiello and Håstad. In a real conversation, all the entropy of the verifier's coins either comes out in
its questions or is still hidden at the end. A simulator can cheat only by letting the answers depend on the coins, and then
some entropy goes missing. The missing amount is the divergence of the simulation from a real conversation with the prover that
imitates it.

The `score` of a law of views is its probability of acceptance, less the missing entropy. A real view scores its probability of
acceptance (`score_view`), no law scores much more than some prover can achieve (`score_le`), and close laws have close scores
(`score_le_of_close`). Counting the probability of acceptance in the score saves reducing the error of the proof first. -/

noncomputable section
namespace Cryptography
open Real

section
variable {X Y Z : Type*}

/-- The chain rule, for two steps whose outcomes are both recorded. -/
theorem entropy_bind_record (ρ : Law X) (f : X → Law Y) {record : X → Y → Z}
    (inj : ∀ x y x' y', record x y = record x' y' → x = x' ∧ y = y') :
    (ρ.bind fun x => (f x).map (record x)).entropy = ρ.entropy + ρ.ex fun x => (f x).entropy :=
  ((ρ.bind fun x => (f x).map (x, ·)).entropy_map_of_injective (f := fun p => record p.1 p.2)
    fun _ _ h => Prod.ext_iff.2 (inj _ _ _ _ h)).trans (ρ.entropy_bind_pair f)

/-- The inequality of Donsker and Varadhan, in bits and for an event. -/
theorem entropy_add_pr_le {μ ν : Law X} (h : μ.support ⊆ ν.support) (E : X → Prop) :
    μ.entropy + μ.pr E ≤ (μ.ex fun x => -logb 2 (ν.mass x)) + logb 2 (1 + ν.pr E) := by
  classical
  have le := ex_log_le_klDiv_add_log h (u := fun x => if E x then 2 else 1) (fun x => by split_ifs <;> norm_num)
    fun x _ => by split_ifs <;> norm_num
  simp only [apply_ite log, Law.ex_ite, klDiv_eq_sub h, log_one] at le
  rw [show ν.pr E * 2 + (1 - ν.pr E) * 1 = 1 + ν.pr E by ring] at le
  have pos : 0 < log 2 := log_pos one_lt_two
  refine le_of_mul_le_mul_right ?_ pos
  simp only [Law.entropy, logb, Law.ex_neg, Law.ex_div_const, add_mul, neg_mul, div_mul_cancel₀ _ pos.ne']
  linarith

end

namespace Verifier
variable (V : Verifier)

/-! ## Replaying a view

On a no-instance the simulator may output anything. We keep only its coins and its answers, and run the verifier on them. -/

/-- The view after one more round, in which the answer is `a`. -/
def extend (v : V.View) (a : Str V.answerLength) : V.View := (v.1, v.2 ++ [(V.ask v, a)])

/-- The answer in round `i`, counted from 0. -/
def answer (v : V.View) (i : ℕ) : Str V.answerLength := (v.2.map Prod.snd).getD i fun _ => 0

/-- The view after `i` rounds of a verifier that has the coins of `v` and hears the answers of `v`. -/
def replay (v : V.View) : ℕ → V.View
  | 0 => (v.1, [])
  | i + 1 => V.extend (replay v i) (V.answer v i)

theorem viewAfter_succ (P : V.Prover) (i : ℕ) :
    V.viewAfter P (i + 1) = (V.viewAfter P i).bind fun v => (P v.2 (V.ask v)).map (V.extend v) := rfl

@[simp] theorem length_replay (v : V.View) (i : ℕ) : (V.replay v i).2.length = i := by
  induction i <;> simp_all [replay, extend]

theorem replay_extend (v : V.View) (a : Str V.answerLength) {i : ℕ} (le : i ≤ v.2.length) :
    V.replay (V.extend v a) i = V.replay v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have same : V.answer (V.extend v a) i = V.answer v i := by
      simp only [answer, extend, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left le]
    rw [replay, ih (Nat.le_of_succ_le le), same, replay]

/-- Replaying does not change a real view. -/
theorem replay_of_mem_support {P : V.Prover} {i : ℕ} {v : V.View} (h : v ∈ (V.viewAfter P i).support) : V.replay v i = v := by
  induction i generalizing v with
  | zero => obtain ⟨r, rfl⟩ := mem_support_law.1 h; rfl
  | succ i ih =>
    rw [viewAfter_succ, Law.mem_support_bind] at h
    obtain ⟨w, hw, h⟩ := h
    obtain ⟨a, -, rfl⟩ := Law.mem_support_map.1 h
    obtain rfl : w.2.length = i := by rw [← ih hw, length_replay]
    rw [replay, V.replay_extend w a le_rfl, ih hw]
    simp [answer, extend]

theorem viewAfter_map_replay (P : V.Prover) {i n : ℕ} (le : i ≤ n) :
    (V.viewAfter P n).map (V.replay · i) = V.viewAfter P i := by
  induction le with
  | refl => exact (Law.map_congr_support _ fun v => V.replay_of_mem_support).trans (Law.map_id _)
  | @step n le ih =>
    rw [← ih, viewAfter_succ, Law.bind_map]
    refine Law.bind_congr_support _ fun v hv => ?_
    have long : i ≤ v.2.length := by rw [← V.replay_of_mem_support hv, length_replay]; exact le
    simp only [Law.map_map, V.replay_extend v _ long, Law.map_const]

/-! ## Accounting for the entropy of the coins -/

/-- The entropy of the next question, given the conversation. -/
def spent (ν : Law V.View) : ℝ := ν.condEntropy V.ask Prod.snd

/-- The entropy of the coins, given the conversation. -/
def hidden (ν : Law V.View) : ℝ := ν.condEntropy Prod.fst Prod.snd

/-- The entropy of the coins that has neither been spent in the first `n` rounds nor is hidden after them. -/
def missing (μ : Law V.View) (n : ℕ) : ℝ :=
  V.coins - ∑ i ∈ Finset.range n, V.spent (μ.map (V.replay · i)) - V.hidden (μ.map (V.replay · n))

/-- The probability of acceptance, less the missing entropy. -/
def score (μ : Law V.View) : ℝ := ((μ.map (V.replay · V.rounds)).pr fun v => V.accepts v) - V.missing μ V.rounds

theorem hidden_eq (ν : Law V.View) : V.hidden ν = ν.entropy - (ν.map Prod.snd).entropy := rfl

theorem logb_card_coins : logb 2 (Fintype.card (Str V.coins)) = V.coins := by
  simp [logb_pow, logb_self_eq_one one_lt_two]

/-- A real prover does not know the coins, so its answer reveals nothing about them. -/
theorem hidden_viewAfter_succ (P : V.Prover) (i : ℕ) :
    V.hidden (V.viewAfter P (i + 1)) = V.hidden (V.viewAfter P i) - V.spent (V.viewAfter P i) := by
  have view : (V.viewAfter P (i + 1)).entropy = _ :=
    entropy_bind_record (V.viewAfter P i) (fun v => P v.2 (V.ask v)) (record := V.extend) fun v a v' a' h => by
      simp only [extend, Prod.mk.injEq, List.append_singleton_inj] at h
      exact ⟨Prod.ext h.1 h.2.1, h.2.2.2⟩
  have conversation : ((V.viewAfter P (i + 1)).map Prod.snd).entropy = _ :=
    entropy_bind_record ((V.viewAfter P i).map fun v => (V.ask v, v.2)) (fun y => P y.2 y.1)
      (record := fun y a => y.2 ++ [(y.1, a)]) fun y a y' a' h => by
      simp only [Prod.mk.injEq, List.append_singleton_inj] at h
      exact ⟨Prod.ext h.2.1 h.1, h.2.2⟩
  rw [hidden_eq, hidden_eq, view, conversation, spent, Law.condEntropy, Law.ex_map]
  ring

theorem hidden_viewAfter (P : V.Prover) (n : ℕ) :
    V.hidden (V.viewAfter P n) = V.coins - ∑ i ∈ Finset.range n, V.spent (V.viewAfter P i) := by
  induction n with
  | zero =>
    rw [hidden, viewAfter, law, Law.condEntropy_map, Law.condEntropy_const, Law.map_id, Law.entropy_unif, logb_card_coins]
    simp
  | succ n ih => rw [hidden_viewAfter_succ, ih, Finset.sum_range_succ, sub_sub]

/-- In a real view no entropy is missing. -/
theorem score_view (P : V.Prover) : V.score (V.view P) = V.acceptance P := by
  have none : V.missing (V.view P) V.rounds = 0 := by
    rw [missing, view, V.viewAfter_map_replay P le_rfl, hidden_viewAfter,
      Finset.sum_congr rfl fun i hi => congrArg V.spent (V.viewAfter_map_replay P (Finset.mem_range.1 hi).le), sub_self]
  rw [score, none, sub_zero, view, V.viewAfter_map_replay P le_rfl, acceptance, view]

/-! ## The prover that imitates a simulator -/

/-- What the prover has heard when it gives its answer in round `i`. -/
def heard (v : V.View) (i : ℕ) : Str V.questionLength × V.Conversation := (V.ask (V.replay v i), (V.replay v i).2)

/-- The prover that answers as the prover in `μ` does after hearing the same things. -/
def imitator (μ : Law V.View) : V.Prover := fun t q => (μ.cond (V.heard · t.length = (q, t))).map (V.answer · t.length)

variable (μ : Law V.View)

theorem mass_mul_le_mass_replay_succ (v : V.View) (n : ℕ) :
    (V.viewAfter (V.imitator μ) n).mass (V.replay v n) * (μ.cond (V.heard · n = V.heard v n)).pr (V.answer · n = V.answer v n) ≤
      (V.viewAfter (V.imitator μ) (n + 1)).mass (V.replay v (n + 1)) := by
  rw [viewAfter_succ, Law.mass_bind]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Law.mass_nonneg _ _))
    (Law.mass_mul_le_ex _ (fun _ => Law.mass_nonneg _ _) (V.replay v n))
  rw [Law.mass_map, imitator, length_replay, Law.pr_map]
  exact Law.pr_mono _ fun w h => congrArg (V.extend _) h

theorem pr_answer_pos {v : V.View} (h : v ∈ μ.support) (n : ℕ) :
    0 < (μ.cond (V.heard · n = V.heard v n)).pr (V.answer · n = V.answer v n) :=
  Law.pr_pos_iff.2 ⟨v, (Law.mem_support_cond (Law.pr_fiber_pos (V.heard · n) h)).2 ⟨h, rfl⟩, rfl⟩

/-- Whatever happens in the simulation can happen with the imitator. -/
theorem mass_replay_pos {v : V.View} (h : v ∈ μ.support) : ∀ n, 0 < (V.viewAfter (V.imitator μ) n).mass (V.replay v n)
  | 0 => Law.mass_pos (mem_support_law.2 ⟨v.1, rfl⟩)
  | n + 1 => (mul_pos (mass_replay_pos h n) (V.pr_answer_pos μ h n)).trans_le (V.mass_mul_le_mass_replay_succ μ v n)

/-- A round adds to the conversation the entropy of the question and that of the answer. -/
theorem entropy_conversation_succ (n : ℕ) :
    (μ.map fun v => (V.replay v (n + 1)).2).entropy = (μ.map fun v => (V.replay v n).2).entropy +
      V.spent (μ.map (V.replay · n)) + μ.condEntropy (V.answer · n) (V.heard · n) := by
  rw [μ.entropy_map_congr (fun v => (V.replay v (n + 1)).2) (fun v => (V.answer v n, V.heard v n)) fun v _ w _ => by
    simp only [replay, extend, heard, Prod.mk.injEq, List.append_singleton_inj]; tauto]
  simp only [spent, Law.condEntropy, Law.map_map, heard]
  ring

/-- The divergence of the simulation from a real view with the imitator is at most the missing entropy. -/
theorem crossEntropy_le (n : ℕ) : (μ.ex fun v => -logb 2 ((V.viewAfter (V.imitator μ) n).mass (V.replay v n))) ≤
    (μ.map (V.replay · n)).entropy + V.missing μ n := by
  simp only [missing, hidden_eq, Law.map_map]
  induction n with
  | zero =>
    have start (v : V.View) : (V.viewAfter (V.imitator μ) 0).mass (v.1, []) = 1 / Fintype.card (Str V.coins) :=
      (Law.mass_map_of_injective _ (f := fun r => ((r, []) : V.View)) (fun _ _ h => congrArg Prod.fst h) v.1).trans (mass_unif _)
    simp only [replay, start, one_div, logb_inv, logb_card_coins]
    simp
  | succ n ih =>
    have step : (μ.ex fun v => -logb 2 ((V.viewAfter (V.imitator μ) (n + 1)).mass (V.replay v (n + 1)))) ≤
        (μ.ex fun v => -logb 2 ((V.viewAfter (V.imitator μ) n).mass (V.replay v n))) +
          μ.condEntropy (V.answer · n) (V.heard · n) := by
      rw [Law.condEntropy_eq_ex_logb, ← μ.ex_add]
      refine μ.ex_mono_support fun v h => ?_
      have before := V.mass_replay_pos μ h n
      have now := V.pr_answer_pos μ h n
      rw [← neg_add, ← logb_mul before.ne' now.ne']
      exact neg_le_neg (logb_le_logb_of_le one_lt_two (mul_pos before now) (V.mass_mul_le_mass_replay_succ μ v n))
    rw [entropy_conversation_succ, Finset.sum_range_succ]
    linarith

/-- A simulation with a high score yields a convincing prover. -/
theorem score_le : V.score μ ≤ logb 2 (1 + V.acceptance (V.imitator μ)) := by
  have le := entropy_add_pr_le (μ := μ.map (V.replay · V.rounds)) (ν := V.viewAfter (V.imitator μ) V.rounds) (fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 hw
    exact Law.mem_support_iff_pos.2 (V.mass_replay_pos μ hv _)) fun v => V.accepts v
  rw [Law.ex_map] at le
  rw [score, acceptance, view]
  linarith [V.crossEntropy_le μ V.rounds]

/-! ## Continuity -/

/-- How fast the score can change with the law. -/
def sensitivity : ℕ := V.rounds * (V.questionLength + 3) + (V.coins + 3) + 1

/-- Close laws have close scores. -/
theorem score_le_of_close {μ ν : Law V.View} {ε : ℝ} (h : Close ε μ ν) (half : ε ≤ 1 / 2) :
    V.score μ ≤ V.score ν + V.sensitivity * √ε := by
  have root : ε ≤ √ε := (le_sqrt h.nonneg h.nonneg).2 (by nlinarith [h.nonneg])
  have string {m : ℕ} (X : V.View → Str m) (i : ℕ) : (μ.map (V.replay · i)).condEntropy X Prod.snd ≤
      (ν.map (V.replay · i)).condEntropy X Prod.snd + (m + 3) * √ε := by
    have le := (le_abs_self _).trans ((h.map (V.replay · i)).abs_condEntropy_sub_le half X Prod.snd)
    rw [show logb 2 (Fintype.card (Str m)) = m by simp [logb_pow, logb_self_eq_one one_lt_two]] at le
    linarith [binaryEntropy_le_three_mul_sqrt h.nonneg (by linarith), mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α := ℝ) m)]
  have questions := Finset.sum_le_sum (s := Finset.range V.rounds) fun i _ => string V.ask i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at questions
  simp only [score, missing, spent, hidden, sensitivity]
  push_cast
  linarith [string Prod.fst V.rounds, (h.map (V.replay · V.rounds)).pr_le fun v => V.accepts v]

end Verifier
end Cryptography
