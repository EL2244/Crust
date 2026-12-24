import ThreeXors.Background.Probability.AveragingOverSecondComponent
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BinaryPositionsAndSelection
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictorsAndVotes

/-! # Averaging and repetition

Parts (a) to (c) of Lemma 15.7, which serve the reduction from inverting to distinguishing. A bounded function with a
large mean is often large, and an event of probability at least 1/n occurs in one of n independent trials with
probability at least 1/2. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke KeySearch Finset Classical

/-- Markov's inequality in reverse (Lemma 15.7(a)): if f is at most b and its mean is well above a, then f is often at
least a. -/
theorem ex_le_add_mul_pr {α : Type} (μ : Law α) {f : α → ℝ} {a b : ℝ} (a0 : 0 ≤ a) (h : ∀ x, f x ≤ b) :
    μ.ex f ≤ a + b * μ.pr fun x => a ≤ f x := by
  have e : μ.ex f ≤ μ.ex fun x => a + b * if a ≤ f x then (1 : ℝ) else 0 := μ.ex_mono fun x => by
    have := h x
    split_ifs with c
    · linarith
    · linarith [not_le.1 c]
  rwa [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq] at e

/-- A nonnegative function that is at least b on an event has mean at least b times the probability of the event. -/
theorem mul_pr_le_ex_of_nonneg {α : Type} (μ : Law α) {G : α → Prop} {f : α → ℝ} {b : ℝ} (f0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, G x → b ≤ f x) : b * μ.pr G ≤ μ.ex f := by
  have e : (μ.ex fun x => b * if G x then (1 : ℝ) else 0) ≤ μ.ex f := μ.ex_mono fun x => by
    split_ifs with c
    · linarith [h x c]
    · linarith [f0 x]
  rwa [Law.ex_const_mul, ← Law.pr_eq] at e

/-- If a fraction a of the first components is good, and for each good one the event has probability b, then the event
has probability at least ab. -/
theorem mul_le_pr_pair {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {G : X → Prop} {E : X × Y → Prop}
    {a b : ℝ} (b0 : 0 ≤ b) (hG : a ≤ (unif X).pr G) (h : ∀ x, G x → b ≤ (unif Y).pr fun y => E (x, y)) :
    a * b ≤ (unif (X × Y)).pr E := by
  rw [pr_unif_prod]
  have := mul_pr_le_ex_of_nonneg (unif X) (G := G) (f := fun x => (unif Y).pr fun y => E (x, y))
    (fun _ => Law.pr_nonneg _ _) h
  nlinarith [mul_le_mul_of_nonneg_left hG b0]

/-- A form of Lemma 15.7(b). If for a fraction q of the c the event has probability p over y, then for a fraction p/2 of
the y it has probability qp/2 over c. -/
theorem often_likely_swap {C Y : Type} [Finite C] [Nonempty C] [Finite Y] [Nonempty Y] (G : C → Prop) (H : C → Y → Prop)
    {q p : ℝ} (q0 : 0 < q) (p0 : 0 ≤ p) (hG : q ≤ (unif C).pr G) (h : ∀ c, G c → p ≤ (unif Y).pr (H c)) :
    p / 2 ≤ (unif Y).pr fun y => q * p / 2 ≤ (unif C).pr fun c => H c y := by
  have g0 : 0 < (unif C).pr G := lt_of_lt_of_le q0 hG
  -- Let g be the fraction of good c. A uniform pair has a good c and satisfies H with probability at least gp.
  have a : (unif C).pr G * p ≤ (unif (C × Y)).pr fun w => G w.1 ∧ H w.1 w.2 :=
    mul_le_pr_pair (G := G) p0 le_rfl fun c g => (h c g).trans (Law.pr_mono _ fun y hy => ⟨g, hy⟩)
  rw [pr_pair_eq_ex_snd] at a
  -- For each y that probability over c is at most g, so it is at least gp/2 for a fraction p/2 of the y.
  have b := ex_le_add_mul_pr (unif Y) (f := fun y => (unif C).pr fun c => G c ∧ H c y)
    (a := (unif C).pr G * p / 2) (b := (unif C).pr G) (by positivity) fun y => Law.pr_mono _ fun c hc => hc.1
  -- These y are as required, since q ≤ g.
  have c : ((unif Y).pr fun y => (unif C).pr G * p / 2 ≤ (unif C).pr fun c => G c ∧ H c y) ≤
      (unif Y).pr fun y => q * p / 2 ≤ (unif C).pr fun c => H c y := Law.pr_mono _ fun y hy => by
    have : ((unif C).pr fun c => G c ∧ H c y) ≤ (unif C).pr fun c => H c y := Law.pr_mono _ fun c hc => hc.2
    nlinarith [mul_le_mul_of_nonneg_right hG p0]
  refine le_trans ?_ c
  have d := a.trans b
  by_contra lt
  nlinarith [mul_lt_mul_of_pos_left (not_le.1 lt) g0]

/-- Lemma 15.7(c): (1 − t)^n ≤ 1/(1 + nt). -/
theorem one_sub_pow_mul_one_add_le {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : ∀ n : ℕ, (1 - t) ^ n * (1 + n * t) ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_mul_one_add_le t0 t1 n
    have p : 0 ≤ (1 - t) ^ n := pow_nonneg (by linarith) n
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have s : (1 - t) * (1 + (n + 1) * t) ≤ 1 + n * t := by
      nlinarith [mul_nonneg t0 t0, mul_nonneg n0 (mul_nonneg t0 t0)]
    have := mul_le_mul_of_nonneg_left s p
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    linarith

/-- An event of probability at least 1/n occurs in one of n independent trials with probability at least 1/2. -/
theorem half_le_pr_some_trial {Ω : Type} [Finite Ω] [Nonempty Ω] (n : ℕ) (E : Ω → Prop) (h : 1 ≤ n * (unif Ω).pr E) :
    1 / 2 ≤ (unif (Fin n → Ω)).pr fun ω => ∃ i, E (ω i) := by
  -- All trials fail with probability (1 − t)^n ≤ 1/(1 + nt) ≤ 1/2, where t is the probability of the event.
  have a := pr_unif_forall (ι := Fin n) fun ω : Ω => ¬E ω
  rw [Law.pr_not, Fintype.card_fin] at a
  have b := one_sub_pow_mul_one_add_le (Law.pr_nonneg (unif Ω) E) (Law.pr_le_one _ E) n
  have p : 0 ≤ (1 - (unif Ω).pr E) ^ n := pow_nonneg (by linarith [Law.pr_le_one (unif Ω) E]) n
  have c := Law.pr_not (unif (Fin n → Ω)) fun ω => ∃ i, E (ω i)
  have d : ((unif (Fin n → Ω)).pr fun ω => ¬∃ i, E (ω i)) = (unif (Fin n → Ω)).pr fun ω => ∀ i, ¬E (ω i) :=
    congrArg _ (funext fun ω => propext not_exists)
  nlinarith [mul_le_mul_of_nonneg_left h p]

end Prediction
