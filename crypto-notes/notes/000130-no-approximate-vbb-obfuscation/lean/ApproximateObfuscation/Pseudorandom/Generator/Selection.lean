import ApproximateObfuscation.Background.Attackers
import Shared.Probability.Concentration.Hoeffding

/-!
# Selecting a sample that a test likes

Draw many samples, estimate for each how often the test accepts it, and keep the one with the best estimate. A further sample
will rarely be much better than the one that was kept.
-/

noncomputable section

namespace ApproximateObfuscation.Generator

open Complexity Cryptography Finset

section OneLength
variable {S ι : Type} (T : S → Law F2)

/-- The probability that the test accepts `s`. -/
def value (s : S) : ℝ := (T s).pr (· = 1)

theorem value_nonneg (s : S) : 0 ≤ value T s := Law.pr_nonneg _ _

theorem value_le_one (s : S) : value T s ≤ 1 := Law.pr_le_one _ _

theorem gap_eq (μ ν : Law S) : gap T μ ν = μ.ex (value T) - ν.ex (value T) := rfl

/-- A sample of `ν`, with the number of times that it is accepted in `N` runs of the test. -/
def scored (N : ℕ) (ν : Law S) : Law (S × ℕ) :=
  ν.bind fun s => ((T s).iid (Fin N)).map fun runs => (s, #{j | runs j = 1})

private theorem exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

/-- The score is a good estimate of the value. -/
theorem pr_misjudged_le {N : ℕ} {γ : ℝ} (hN : 0 < N) (hγ : 0 < γ) (ν : Law S) :
    ((scored T N ν).pr fun x => γ ≤ |x.2 / N - value T x.1|) ≤ 1 / (N * γ ^ 2) := by
  refine ν.ex_le_const fun s => ?_
  have tail := Law.hoeffding_frequency (Fin N) (T s) (· = 1) hγ.le
  rw [Fintype.card_fin] at tail
  refine le_trans tail ((mul_le_mul_of_nonneg_left (exp_neg_le (by positivity)) zero_le_two).trans_eq ?_)
  field_simp

variable [Fintype ι] (ν : ι → Law S) (M : ℕ)

/-- The contest at the accuracy `1 / M`: there are `M ^ 2` scored samples from each of the laws `ν i`. -/
def contest : Law (ι × Fin (M ^ 2) → S × ℕ) := Law.pi fun j => scored T (Fintype.card ι * M ^ 5) (ν j.1)

variable {ν M}

/-- An event of probability above `1 / M` is seen in the contest. -/
theorem pr_unseen_le (hM : 0 < M) {E : S → Prop} {i : ι} (often : 1 / M < (ν i).pr E) :
    ((contest T ν M).pr fun x => ∀ j, ¬E (x (i, j)).1) ≤ 1 / M := by
  have same := Law.pi_map_comp (fun j : ι × Fin (M ^ 2) => scored T (Fintype.card ι * M ^ 5) (ν j.1))
    (e := Prod.mk i) fun _ _ h => (Prod.mk.inj h).2
  have one : ((scored T (Fintype.card ι * M ^ 5) (ν i)).pr fun x => ¬E x.1) ≤ Real.exp (-(1 / M)) := by
    rw [← Law.pr_map _ Prod.fst (¬E ·)]
    simp only [scored, Law.bind_map, Law.map_map, Law.map_const, Law.bind_pure, Law.pr_not]
    linarith [Real.add_one_le_exp (-(1 / M))]
  calc _ = ((scored T (Fintype.card ι * M ^ 5) (ν i)).pr fun x => ¬E x.1) ^ Fintype.card (Fin (M ^ 2)) := by
        rw [← Law.pr_iid_forall]
        exact congrArg (·.pr fun x => ∀ j, ¬E (x j).1) same
    _ ≤ Real.exp (-(1 / M)) ^ Fintype.card (Fin (M ^ 2)) := pow_le_pow_left₀ (Law.pr_nonneg _ _) one _
    _ = Real.exp (-M) := by
        rw [← Real.exp_nat_mul, Fintype.card_fin]
        push_cast
        field_simp
    _ ≤ 1 / M := exp_neg_le (by positivity)

/-- The winner of the contest is nearly as good as any value `t` that is reached with probability above `1 / M`. -/
theorem le_value_winner (hM : 0 < M) {winner : (ι × Fin (M ^ 2) → S × ℕ) → ι × Fin (M ^ 2)}
    (wins : ∀ (x : ι × Fin (M ^ 2) → S × ℕ) j, (x j).2 ≤ (x (winner x)).2) {t : ℝ} {i : ι}
    (often : 1 / M < (ν i).pr (t ≤ value T ·)) : t ≤ ((contest T ν M).ex fun x => value T (x (winner x)).1) + 4 / M := by
  have pos : (0 : ℝ) < 1 / M := by positivity
  have many : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨s, reached⟩ := (ν i).exists_of_pr_pos (pos.trans often)
  let Misjudged (x : S × ℕ) : Prop := 1 / M ≤ |x.2 / (Fintype.card ι * M ^ 5 : ℕ) - value T x.1|
  have misjudged : ((contest T ν M).pr fun x => ∃ j, Misjudged (x j)) ≤ 1 / M := by
    have each (j) : ((contest T ν M).pr fun x => Misjudged (x j)) ≤ 1 / ((Fintype.card ι * M ^ 5 : ℕ) * (1 / M) ^ 2) := by
      rw [contest, Law.pr_pi_apply (A := fun _ => S × ℕ) _ j Misjudged]
      exact pr_misjudged_le T (Nat.mul_pos many (Nat.pow_pos hM)) pos _
    refine (Law.pr_exists_le_card_mul_const _ each).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  have loss := (contest T ν M).ex_le_add_pr (φ := fun x => t - value T (x (winner x)).1) (c := 2 * (1 / M))
    (bad := fun x => (∃ j, Misjudged (x j)) ∨ ∀ j, ¬t ≤ value T (x (i, j)).1) (by positivity)
    (fun x => by linarith [value_le_one T s, value_nonneg T (x (winner x)).1]) fun x fine => by
      simp only [Misjudged, not_or, not_exists, not_forall, not_le, not_lt, abs_lt] at fine
      obtain ⟨accurate, j, good⟩ := fine
      have le := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 (wins x (i, j))) (Fintype.card ι * M ^ 5).cast_nonneg
      linarith [(accurate (i, j)).1, (accurate (winner x)).2]
  rw [Law.ex_sub, Law.ex_const] at loss
  rw [div_eq_mul_one_div]
  linarith [loss.trans (add_le_add le_rfl (Law.pr_or_le _ _ _)), pr_unseen_le T hM often]

end OneLength

/-- **Selection.** In polynomial time one can sample an element whose mean value the samples of each `ν i` hardly exceed. -/
theorem exists_selection {α : Type} {e : α → Tree} {S ι : α → Type} [∀ a, Coded (S a)] [∀ a, Coded (ι a)]
    [∀ a, Fintype (ι a)] [∀ a, Nonempty (ι a)] (T : ∀ a, S a → Law F2) (ν : ∀ a, ι a → Law (S a)) {M : α → ℕ}
    (hM : PTime e M) (pos : ∀ a, 0 < M a) (hι : Listed e ι) (hT : PSample (ext e S) fun p => T p.1 p.2)
    (hν : PSample (ext e ι) fun p => ν p.1 p.2) :
    ∃ best : ∀ a, Law (S a), PSample e best ∧
      ∀ a i, ((ν a i).ex fun s => max (value (T a) s - (best a).ex (value (T a))) 0) ≤ 6 / M a := by
  have (a : α) : Nonempty (Fin (M a ^ 2)) := ⟨⟨0, Nat.pow_pos (pos a)⟩⟩
  obtain ⟨winner, hwinner, wins⟩ := PDec.exists_ptime (e := ext e fun a => ι a × Fin (M a ^ 2) → S a × ℕ)
    (ι := fun x => ι x.1 × Fin (M x.1 ^ 2)) (p := fun x i => ∀ j, (x.2 j).2 ≤ (x.2 i).2) (by ptime) (by ptime)
    fun x => Finite.exists_max fun j => (x.2 j).2
  have hcontest : PSample e fun a => contest (T a) (ν a) (M a) := by
    unfold contest scored
    ptime
  refine ⟨fun a => (contest (T a) (ν a) (M a)).map fun x => (x (winner ⟨a, x⟩)).1,
    hcontest.map (PTime.app _ _ PTime.var hwinner).fst, fun a i => ?_⟩
  have nearly := fun t => le_value_winner (T a) (ν := ν a) (t := t) (i := i) (pos a) fun x => wins ⟨a, x⟩
  have nonneg := (contest (T a) (ν a) (M a)).ex_nonneg _ fun x => value_nonneg (T a) (x (winner ⟨a, x⟩)).1
  have small : (0 : ℝ) < 1 / M a := one_div_pos.2 (Nat.cast_pos.2 (pos a))
  simp only [Law.ex_map, div_eq_mul_one_div (4 : ℝ), div_eq_mul_one_div (6 : ℝ)] at nearly ⊢
  generalize ((contest (T a) (ν a) (M a)).ex fun x => value (T a) (x (winner ⟨a, x⟩)).1) = v at nearly nonneg ⊢
  have rare : (ν a i).pr (v + 5 * (1 / M a) ≤ value (T a) ·) ≤ 1 / M a := not_lt.1 fun often => by linarith [nearly _ often]
  refine ((ν a i).ex_le_add_pr (bad := (v + 5 * (1 / M a) ≤ value (T a) ·)) (c := 5 * (1 / M a)) (by linarith)
    (fun s => max_le (by linarith [value_le_one (T a) s]) zero_le_one)
    fun s low => max_le (by linarith [not_le.1 low]) (by linarith)).trans (by linarith)

end ApproximateObfuscation.Generator
