import OTThreshold.Background.Advantage

/-! # Some forecast is far from the martingale (Step 3 of Theorem 13.2)

Let `y 0, …, y R` be forecasts and let `x k` be the mean of the coin's sign given `y 0, …, y k`. While `y k` is within `d` of
both `x k` and `x (k + 1)`, the martingale moves by at most `2d` a step, which is too slow to get from `0` to `±1`. So with
constant probability some `y k` is far from one of the two, and a cheater who quits at the first such `k` gains `d` in a
direction that it knows. This is the argument of Cleve and Impagliazzo. It is run here one step at a time, without a stopping
time. -/

noncomputable section
namespace OTThreshold.Coins
open Complexity Function

/-- `0` for going on, and the sign of `b` for quitting in favour of the outcome `b`. -/
def stake (decision : Option F2) : ℝ := decision.elim 0 bitSign

theorem abs_stake_le (decision : Option F2) : |stake decision| ≤ 1 := by cases decision <;> simp [stake]

/-! ## One path -/

section Path
open Classical
variable (d : ℝ) (x y : ℕ → ℝ) (k : ℕ)

/-- Quit if that changes the mean of the outcome by more than `d`. -/
def quitIfFar (gap : ℝ) : Option F2 := if |gap| ≤ d then none else some (if 0 ≤ gap then 0 else 1)

/-- Up to time `k`, each forecast was within `d` of the martingale before and after the next step. -/
def Calm : Prop := ∀ j < k, |y j - x j| ≤ d ∧ |y j - x (j + 1)| ≤ d

def decision : Option F2 :=
  if Calm d x y k then quitIfFar d (y k - if |y k - x k| ≤ d then x (k + 1) else x k) else none

/-- The variance that the coin still has, counted only while the path is calm. -/
def suspense : ℝ := if Calm d x y k then 1 - x k ^ 2 else 0

/-- A bet on the next step of the martingale. It is fixed at time `k`, so it earns nothing on average. -/
def bet : ℝ := if Calm d x y k then 4 * stake (quitIfFar d (y k - x k)) + 2 * d * x k else 0

variable {d x y k}

theorem le_stake_mul {gap : ℝ} (far : ¬|gap| ≤ d) : d ≤ stake (quitIfFar d gap) * gap := by
  rw [quitIfFar, ite_eq_right far]
  refine (not_le.1 far).le.trans_eq ?_
  split_ifs with h
  · simp [stake, abs_of_nonneg h]
  · simp [stake, abs_of_neg (not_le.1 h)]

/-- Apart from a fair bet, a step loses at most `4d²` of suspense if the path stays calm. If it does not, the step loses at
most `4`, and quitting gains `d`. -/
theorem suspense_step (hd : 0 ≤ d) (bounded : ∀ j, |x j| ≤ 1) :
    d * (suspense d x y k - suspense d x y (k + 1)) - 4 * d ^ 3 + bet d x y k * (x k - x (k + 1)) ≤
      4 * (stake (decision d x y k) * (y k - x (k + 1))) := by
  have next : Calm d x y (k + 1) ↔ Calm d x y k ∧ |y k - x k| ≤ d ∧ |y k - x (k + 1)| ≤ d := Nat.forall_lt_succ_right
  have jump : d * (1 + x k ^ 2 - 2 * (x k * x (k + 1))) ≤ d * 4 := by
    have square := (sq_le_one_iff_abs_le_one _).2 (bounded k)
    have product := (abs_mul _ _).trans_le (mul_le_one₀ (bounded k) (abs_nonneg _) (bounded (k + 1)))
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 product).1]) hd
  have goesOn {gap : ℝ} (near : |gap| ≤ d) : stake (quitIfFar d gap) = 0 := by rw [quitIfFar, ite_eq_left near]; rfl
  have cube := pow_nonneg hd 3
  simp only [suspense, bet, decision, next]
  by_cases calm : Calm d x y k
  swap
  · simp [calm, stake, cube]
  by_cases before : |y k - x k| ≤ d
  swap
  · simp only [calm, before, true_and, false_and, ite_true, ite_false]
    linarith [le_stake_mul before]
  by_cases after : |y k - x (k + 1)| ≤ d
  swap
  · simp only [calm, before, after, true_and, ite_true, ite_false, goesOn before]
    linarith [le_stake_mul after]
  have small : (x (k + 1) - x k) ^ 2 ≤ (2 * d) ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.1 before).1, (abs_le.1 after).2]) (by linarith [(abs_le.1 before).2, (abs_le.1 after).1])
  simp only [calm, before, after, true_and, ite_true, goesOn before, goesOn after]
  linarith [mul_le_mul_of_nonneg_left small hd]

theorem calm_of_decision (quits : decision d x y k ≠ none) :
    Calm d x y k ∧ ¬(|y k - x k| ≤ d ∧ |y k - x (k + 1)| ≤ d) :=
  ⟨by_contra fun h => quits (ite_eq_right h), fun h => quits (by simp [decision, quitIfFar, h.1, h.2])⟩

theorem calm_congr {x' y' : ℕ → ℝ} (same : ∀ j ≤ k, x j = x' j ∧ y j = y' j) : Calm d x y k ↔ Calm d x' y' k :=
  forall₂_congr fun j lt => by rw [(same j lt.le).1, (same j lt.le).2, (same (j + 1) lt).1]

end Path

/-! ## A plan of attack -/

variable {Z : Type} {R : ℕ}

/-- The forecasts that have been made by time `k`. -/
def known (k : ℕ) (y : Fin (R + 1) → Z) : Fin (R + 1) → Option Z := fun j => if j.val ≤ k then some (y j) else none

theorem known_eq_iff {k : ℕ} {y y' : Fin (R + 1) → Z} : known k y = known k y' ↔ ∀ j : Fin (R + 1), j ≤ k → y j = y' j :=
  funext_iff.trans <| forall_congr' fun j => by by_cases h : j.val ≤ k <;> simp [known, h]

/-- A plan tells the sender of message `k + 1` whether to quit, and which outcome that favours. -/
abbrev Plan (R : ℕ) (Z : Type) := Fin R → (Fin (R + 1) → Option Z) → Option F2

/-- The sender has computed the message, and so knows the forecasts up to time `k + 1`. -/
def Plan.move (plan : Plan R Z) (k : Fin R) (y : Fin (R + 1) → Z) : Option F2 := plan k (known (k + 1) y)

def Plan.QuitsOnce (plan : Plan R Z) : Prop := ∀ y j k, plan.move j y ≠ none → plan.move k y ≠ none → j = k

/-- The coin, to be guessed from the forecasts up to time `k`. -/
def atTime (μ : Law ((Fin (R + 1) → Z) × F2)) (k : ℕ) : Law ((Fin (R + 1) → Option Z) × F2) :=
  μ.map fun p => (known k p.1, p.2)

/-- Suppose that quitting at time `k` replaced the coin by the forecast `y k`. Then some plan gains about `d / 4` for each
unit of variance that the forecasts take out of the coin. -/
theorem exists_plan (μ : Law ((Fin (R + 1) → Z) × F2)) (value : Z → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ plan : Plan R Z, plan.QuitsOnce ∧ d * (adv₂ (atTime μ R) - adv₂ (atTime μ 0)) / 4 - d ^ 3 * R ≤
      ∑ k, μ.ex fun p => stake (plan.move k p.1) * (value (p.1 k.castSucc) - bitSign p.2) := by
  classical
  let x (z : Fin (R + 1) → Z) (k : ℕ) : ℝ := condMean (atTime μ k) (known k z)
  let y (z : Fin (R + 1) → Z) (k : ℕ) : ℝ := value (z ⟨min k R, by omega⟩)
  have adapted {k z z'} (h : known k z = known k z') (j) (le : j ≤ k) : x z j = x z' j ∧ y z j = y z' j :=
    ⟨congrArg (condMean _) (known_eq_iff.2 fun i hi => known_eq_iff.1 h i (hi.trans le)),
      congrArg value (known_eq_iff.1 h _ ((min_le_left _ _).trans le))⟩
  have martingale {k} {g : (Fin (R + 1) → Z) → ℝ} (hg : FactorsThrough g (known k)) :
      (μ.ex fun p => g p.1 * x p.1 k) = μ.ex fun p => g p.1 * bitSign p.2 := by
    obtain ⟨g, rfl⟩ := (factorsThrough_iff _).1 hg
    simpa only [atTime, Law.ex_map, mul_comm (g _), comp_apply, x] using (isCondMean_condMean (atTime μ k) g).symm
  have bet_known (k) : FactorsThrough (fun z => bet d (x z) (y z) k) (known k) := fun z z' h =>
    if_congr (calm_congr (adapted h)) (by simp only [adapted h k le_rfl]) rfl
  have decision_known (k) : FactorsThrough (fun z => decision d (x z) (y z) k) (known (k + 1)) := fun z z' h =>
    if_congr (calm_congr fun j le => adapted h j (Nat.le_succ_of_le le))
      (by simp only [adapted h k k.le_succ, adapted h (k + 1) le_rfl]) rfl
  choose plan hplan using fun k : Fin R => (factorsThrough_iff _).1 (decision_known k)
  have move (k z) : Plan.move plan k z = decision d (x z) (y z) k := (congrFun (hplan k) z).symm
  refine ⟨plan, fun z j k hj hk => ?_, ?_⟩
  · obtain ⟨calm_j, far_j⟩ := calm_of_decision (move j z ▸ hj)
    obtain ⟨calm_k, far_k⟩ := calm_of_decision (move k z ▸ hk)
    exact le_antisymm (not_lt.1 fun lt => far_k (calm_j k lt)) (not_lt.1 fun lt => far_j (calm_k j lt))
  let Φ (k : ℕ) : ℝ := μ.ex fun p => suspense d (x p.1) (y p.1) k
  have step (k : Fin R) : d * (Φ k - Φ (k + 1)) / 4 - d ^ 3 ≤
      μ.ex fun p => stake (Plan.move plan k p.1) * (value (p.1 k.castSucc) - bitSign p.2) := by
    have forecast (z) : value (z k.castSucc) = y z k := congrArg (fun j => value (z j)) (Fin.ext (min_eq_left k.2.le).symm)
    have path := μ.ex_mono fun p => suspense_step (x := x p.1) (y := y p.1) (k := k) hd fun _ => abs_condMean_le _ _
    have now := martingale (bet_known k)
    have later := martingale (k := k + 1) fun z z' h =>
      bet_known k (known_eq_iff.2 fun i hi => known_eq_iff.1 h i (Nat.le_succ_of_le hi))
    have outcome := martingale ((decision_known k).comp_left stake)
    simp only [move, forecast, mul_sub, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, comp_apply, Φ]
      at path now later outcome ⊢
    linarith
  have first : Φ 0 = 1 - adv₂ (atTime μ 0) := by simp [Φ, suspense, Calm, Law.ex_sub, adv₂, x, atTime]
  have last : Φ R ≤ 1 - adv₂ (atTime μ R) := by
    refine (μ.ex_mono (ψ := fun p => 1 - x p.1 R ^ 2) fun p => ?_).trans_eq (by rw [Law.ex_sub, Law.ex_const]; rfl)
    rw [suspense]
    split_ifs
    exacts [le_rfl, sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_condMean_le _ _))]
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => step k)
  rw [Fin.sum_univ_eq_sum_range fun k => d * (Φ k - Φ (k + 1)) / 4 - d ^ 3, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, first]
  linarith [mul_le_mul_of_nonneg_left last hd]

end OTThreshold.Coins
