import Foundations.Prob.Moments
import Foundations.Prob.Part
import Foundations.Extra

/-! # Levin's proof of the XOR lemma, with random advice

A test D guesses the XOR of the answers to ν problems. To attack a single problem, put it in place i, fix solved
problems in the places before it, and try D with many solved problems in the places after it. Then compare the number of
votes with a threshold. A circuit would contain the best choices. We show that *random* choices work noticeably often.

Let c be the correlation of D once the first i problems are fixed at random, and consider the mean amount by which |c|
exceeds θ^(ν - i). It starts at the advantage of D less θ^ν and ends at zero. So it drops at some step, and it can
only drop there if the voting rule has a correlation above θ. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Finset Function

variable {Ω Ξ β : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] {θ q : ℝ} {ν M : ℕ}

/-- The probability that C guesses b from X, less the probability that it does not. -/
def corr (X : Ω → β) (b : Ω → F2) (C : β → F2) : ℝ := (unif Ω).ex fun ω => F2.sign (C (X ω) + b ω)

theorem abs_ex_le {γ : Type} (μ : Law γ) {f g : γ → ℝ} (h : ∀ x, |f x| ≤ g x) : |μ.ex f| ≤ μ.ex g := by
  simpa using μ.abs_ex_sub_le (ψ := fun _ => 0) (e := g) (φ := f) (by simpa using h)

theorem abs_corr_le (X : Ω → β) (b : Ω → F2) (C : β → F2) : |corr X b C| ≤ 1 :=
  (abs_ex_le _ fun _ => (F2.abs_sign _).le).trans_eq (Law.ex_const ..)

/-- The amount by which |x| exceeds q. -/
def excess (q x : ℝ) : ℝ := max (|x| - q) 0

theorem excess_nonneg (q x : ℝ) : 0 ≤ excess q x := le_max_right ..
theorem abs_le_add_excess (q x : ℝ) : |x| ≤ q + excess q x := sub_le_iff_le_add'.1 (le_max_left ..)

namespace Levin

/-- A decreasing function of a count is a mixture of thresholds. -/
theorem abs_ex_mul_le_of_thresholds {c : Ω → ℕ} {m : ℕ} (small : ∀ ω, c ω ≤ m) {σ : Ω → ℝ} {h : ℕ → ℝ}
    (falls : ∀ j, h (j + 1) ≤ h j) (bound : ∀ j, |h j| ≤ q)
    (each : ∀ j < m + 2, |(unif Ω).ex fun ω => F2.sign (if j ≤ c ω then 1 else 0) * σ ω| ≤ θ) :
    |(unif Ω).ex fun ω => h (c ω) * σ ω| ≤ q * θ := by
  let g (j : ℕ) : ℝ := if j = 0 then q else if j ≤ m + 1 then h (j - 1) else -q
  have weight (j) : 0 ≤ (g j - g (j + 1)) / 2 := by
    have := abs_le.1 (bound j)
    rcases j with _ | j
    · simp [g]; linarith
    have := falls j
    have := abs_le.1 (bound j)
    simp only [g, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    split_ifs <;> first | omega | linarith
  have sum (k n : ℕ) : ∑ j ∈ range n, (g j - g (j + 1)) / 2 * F2.sign (if j < k then 1 else 0) =
      g (min n k) - (g 0 + g n) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      split_ifs with lt
      · rw [min_eq_left lt.le, min_eq_left (show n + 1 ≤ k from lt), F2.sign_one]; ring
      · rw [min_eq_right (by omega), min_eq_right (by omega), F2.sign_zero]; ring
  have ends : g 0 + g (m + 2) = 0 := by simp [g]
  have mixture (ω) : h (c ω) * σ ω =
      ∑ j ∈ range (m + 2), (g j - g (j + 1)) / 2 * (F2.sign (if j ≤ c ω then 1 else 0) * σ ω) := by
    have le := small ω
    have := sum (c ω + 1) (m + 2)
    simp only [Nat.lt_succ_iff] at this
    simp only [← mul_assoc]
    rw [← sum_mul, this, ends, min_eq_right (by omega)]
    simp [g, le]
  have total := sum 0 (m + 2)
  simp only [Nat.not_lt_zero, ite_false, F2.sign_zero, mul_one, ends] at total
  simp only [mixture, Law.ex_sum, Law.ex_const_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j mem => ?_).trans_eq
    ((sum_mul _ (fun j => (g j - g (j + 1)) / 2) θ).symm.trans (by rw [total]; simp [g])))
  rw [abs_mul, abs_of_nonneg (weight j)]
  exact mul_le_mul_of_nonneg_left (each j (mem_range.1 mem)) (weight j)

/-- The answer 1 if at least j of the trials say so. -/
def vote {m : ℕ} (F : β → Ξ → F2) (ξ : Fin m → Ξ) (j : ℕ) (x : β) : F2 :=
  if j ≤ (univ.filter fun l => F x (ξ l) = 1).card then 1 else 0

/-- One step. The mean vote T, cut off at ±q, is nearly a mixture of voting rules. -/
theorem step (X : Ω → β) (b : Ω → F2) (F : β → Ξ → F2) (hq : 0 ≤ q) (hq' : q ≤ 1) (hM : 0 < M) :
    excess (q * θ) ((unif Ω).ex fun ω => ((unif Ξ).ex fun ξ => F2.sign (F (X ω) ξ)) * F2.sign (b ω)) ≤
      ((unif Ω).ex fun ω => excess q ((unif Ξ).ex fun ξ => F2.sign (F (X ω) ξ))) + 1 / M +
        (unif (Fin (M ^ 2) → Ξ)).ex fun ξ => ∑ j : Fin (M ^ 2 + 2), excess θ (corr X b (vote F ξ j)) := by
  let T (ω : Ω) : ℝ := (unif Ξ).ex fun ξ => F2.sign (F (X ω) ξ)
  let mean (ξ : Fin (M ^ 2) → Ξ) (ω : Ω) : ℝ := (∑ l, F2.sign (F (X ω) (ξ l))) / M ^ 2
  let gain (ξ : Fin (M ^ 2) → Ξ) : ℝ := ∑ j : Fin (M ^ 2 + 2), excess θ (corr X b (vote F ξ j))
  let cut (x : ℝ) : ℝ := max (-q) (min q x)
  have gain_nonneg (ξ) : 0 ≤ gain ξ := sum_nonneg fun _ _ => excess_nonneg ..
  have votes (ξ) : |(unif Ω).ex fun ω => cut (mean ξ ω) * F2.sign (b ω)| ≤ q * (θ + gain ξ) := by
    simp only [mean, F2.sum_sign]
    refine abs_ex_mul_le_of_thresholds (m := M ^ 2) (fun ω => (card_filter_le ..).trans (by simp))
      (h := fun c => cut ((Fintype.card (Fin (M ^ 2)) - 2 * (c : ℝ)) / M ^ 2))
      (fun j => max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (by rw [Nat.cast_succ]; linarith) (by positivity))))
      (fun j => abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩) fun j lt => ?_
    simp only [← F2.sign_add]
    have term (f : ℕ → ℝ) (pos : ∀ j, 0 ≤ f j) : f j ≤ ∑ j : Fin (M ^ 2 + 2), f j :=
      single_le_sum (f := fun j : Fin (M ^ 2 + 2) => f j) (fun _ _ => pos _) (mem_univ (⟨j, lt⟩ : Fin (M ^ 2 + 2)))
    exact (abs_le_add_excess θ (corr X b (vote F ξ j))).trans (add_le_add le_rfl
      (term (fun j => excess θ (corr X b (vote F ξ j))) fun _ => excess_nonneg ..))
  have near (x y : ℝ) : |x - cut y| ≤ excess q x + |y - x| := by
    have := abs_le.1 (abs_le_add_excess q x)
    have := abs_le.1 (le_refl |y - x|)
    have := excess_nonneg q x
    simp only [cut, max_def, min_def, abs_le]
    split_ifs <;> constructor <;> linarith
  have each (ξ) : |(unif Ω).ex fun ω => T ω * F2.sign (b ω)| ≤
      q * θ + ((unif Ω).ex fun ω => excess q (T ω)) + ((unif Ω).ex fun ω => |mean ξ ω - T ω|) + gain ξ := by
    have close := (unif Ω).abs_ex_sub_le (φ := fun ω => T ω * F2.sign (b ω))
      (ψ := fun ω => cut (mean ξ ω) * F2.sign (b ω)) (e := fun ω => excess q (T ω) + |mean ξ ω - T ω|)
      fun ω => by rw [← sub_mul, abs_mul, F2.abs_sign, mul_one]; exact near ..
    rw [Law.ex_add] at close
    have := mul_le_mul_of_nonneg_right hq' (gain_nonneg ξ)
    have := (abs_sub_abs_le_abs_sub ..).trans close
    linarith [votes ξ]
  have error : ((unif (Fin (M ^ 2) → Ξ)).ex fun ξ => (unif Ω).ex fun ω => |mean ξ ω - T ω|) ≤ 1 / M := by
    rw [Law.ex_comm]
    exact Law.ex_le_const _ fun ω =>
      ex_abs_mean_sub_le (u := fun ξ => F2.sign (F (X ω) ξ)) (fun _ => (F2.abs_sign _).le) hM (Fintype.card_fin _)
  have all := (unif (Fin (M ^ 2) → Ξ)).const_le_ex each
  rw [Law.ex_add, Law.ex_add, Law.ex_const] at all
  refine max_le (sub_le_iff_le_add'.2 (all.trans ?_)) (add_nonneg (add_nonneg
    (Law.ex_nonneg _ _ fun _ => excess_nonneg ..) (by positivity)) (Law.ex_nonneg _ _ gain_nonneg))
  show _ ≤ q * θ + (((unif Ω).ex fun ω => excess q (T ω)) + 1 / M + (unif _).ex gain)
  linarith

/-- The problems of ω before place i, and those of ω' from there on. -/
def mix (i : ℕ) (ω ω' : Fin ν → Ω) : Fin ν → Ω := fun l => if l.1 < i then ω l else ω' l

/-- What D says about the problem x in place i, once the known answers to the other problems are subtracted. -/
def trial (X : Ω → β) (b : Ω → F2) (D : (Fin ν → β) → F2) (i : ℕ) (ω : Fin ν → Ω) (x : β) (ω' : Fin ν → Ω) : F2 :=
  D (fun l => if l.1 = i then x else X (mix i ω ω' l)) + ∑ l : Fin ν, if l.1 = i then 0 else b (mix i ω ω' l)

/-- A place, the problems before it, M² ways to fill the places after it, and a threshold. -/
abbrev Advice (Ω : Type) (ν M : ℕ) : Type := Fin (ν + 1) × (Fin ν → Ω) × (Fin (M ^ 2) → Fin ν → Ω) × Fin (M ^ 2 + 2)

/-- The test for a single problem. -/
def predictor (X : Ω → β) (b : Ω → F2) (D : (Fin ν → β) → F2) (s : Advice Ω ν M) : β → F2 :=
  vote (trial X b D s.1 s.2.1) s.2.2.1 s.2.2.2

theorem sum_eq_mul_ex {n : ℕ} (f : Fin (n + 1) → ℝ) : ∑ i, f i = (n + 1 : ℕ) * (unif (Fin (n + 1))).ex f := by
  rw [Law.ex_eq_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pr_unif_eq, Fintype.card_fin, ← mul_assoc, mul_one_div, div_self (by positivity), one_mul]

/-- **The XOR lemma.** Whatever D achieves beyond θ^ν is, up to a polynomial factor, achieved beyond θ on a single
problem by the predictor with random advice. -/
theorem abs_corr_sum_le (X : Ω → β) (b : Ω → F2) (D : (Fin ν → β) → F2) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (hM : 0 < M) :
    |corr (fun (ω : Fin ν → Ω) l => X (ω l)) (fun ω => ∑ l, b (ω l)) D| ≤ θ ^ ν + ν / M +
      ((ν + 1) * (M ^ 2 + 2) : ℕ) * (unif (Advice Ω ν M)).ex fun s => excess θ (corr X b (predictor X b D s)) := by
  let win (ω : Fin ν → Ω) : ℝ := F2.sign (D (fun l => X (ω l)) + ∑ l, b (ω l))
  let Φ (i : ℕ) : ℝ := (unif _).ex fun ω => excess (θ ^ (ν - i)) ((unif _).ex fun ω' => win (mix i ω ω'))
  let gain (i : ℕ) : ℝ := (unif (Fin ν → Ω)).ex fun ω => (unif (Fin (M ^ 2) → Fin ν → Ω)).ex fun ξ =>
    ∑ j : Fin (M ^ 2 + 2), excess θ (corr X b (vote (trial X b D i ω) ξ j))
  have redraw (i : Fin ν) (f : (Fin ν → Ω) → ℝ) :
      (unif _).ex f = (unif _).ex fun ω => (unif Ω).ex fun v => f (update ω i v) :=
    congrArg (·.ex f) ((isPart_update i).law_eq fun ω : Fin ν → Ω => ω)
  have drop (i : Fin ν) : Φ i ≤ Φ (i + 1) + 1 / M + gain i := by
    have put (ω ω' v) : win (update (mix i ω ω') i v) = F2.sign (b v) * F2.sign (trial X b D i ω (X v) ω') := by
      have answers : ∑ l, b (update (mix i ω ω') i v l) =
          ∑ l, ((if l = i then b v else 0) + if l.1 = i then 0 else b (mix i ω ω' l)) :=
        sum_congr rfl fun l _ => by by_cases h : l = i <;> simp [h, Fin.val_inj]
      have shown : (fun l => X (update (mix i ω ω') i v l)) =
          fun l : Fin ν => if l.1 = i.1 then X v else X (mix i ω ω' l) :=
        funext fun l => by by_cases h : l = i <;> simp [h, Fin.val_inj]
      simp only [win, answers, shown, sum_add_distrib, ← F2.sign_add, trial, sum_ite_eq', mem_univ, ite_true]
      rw [add_left_comm]
    have before (ω ω' : Fin ν → Ω) (v) : mix i ω (update ω' i v) = update (mix i ω ω') i v :=
      funext fun l => by by_cases h : l = i <;> simp [mix, h]
    have after (ω ω' : Fin ν → Ω) (v) : mix (i + 1) (update ω i v) ω' = update (mix i ω ω') i v := funext fun l => by
      by_cases h : l = i
      · simp [mix, h]
      · have : l.1 < i + 1 ↔ l.1 < i := by have := _root_.mt Fin.ext h; omega
        simp only [mix, this, update_of_ne h]
    simp only [Φ, gain]
    rw [redraw i fun ω => excess (θ ^ (ν - (i + 1))) _, ← Law.ex_const (unif (Fin ν → Ω)) (1 / M : ℝ), ← Law.ex_add,
      ← Law.ex_add]
    refine Law.ex_mono _ fun ω => le_trans (le_of_eq ?_) ((step (θ := θ) X b (trial X b D i ω)
      (pow_nonneg h₀ (ν - (i + 1))) (pow_le_one₀ h₀ h₁) hM).trans_eq ?_)
    · rw [← pow_succ, show ν - (i + 1) + 1 = ν - i by omega, redraw i fun ω' => win _, Law.ex_comm]
      simp only [before, put, Law.ex_const_mul]
      simp only [mul_comm]
    · simp only [after, put, Law.ex_const_mul, excess, abs_mul, F2.abs_sign, one_mul]
  have upTo : ∀ i ≤ ν, Φ 0 ≤ Φ i + i / M + ∑ l ∈ range i, gain l := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro lt
      have := drop ⟨i, lt⟩
      rw [sum_range_succ, Nat.cast_succ, add_div]
      linarith [ih (Nat.le_of_succ_le lt)]
  have first : Φ 0 = excess (θ ^ ν) ((unif _).ex win) := by
    simp only [Φ, show ∀ ω ω' : Fin ν → Ω, mix 0 ω ω' = ω' from fun _ _ => rfl, Law.ex_const, Nat.sub_zero]
  have last : Φ ν = 0 := by
    simp [Φ, show ∀ ω ω' : Fin ν → Ω, mix ν ω ω' = ω from fun _ _ => funext fun l => ite_eq_left l.2, excess, win,
      F2.abs_sign]
  have total : ∑ l ∈ range (ν + 1), gain l =
      ((ν + 1) * (M ^ 2 + 2) : ℕ) * (unif (Advice Ω ν M)).ex fun s => excess θ (corr X b (predictor X b D s)) := by
    rw [← Fin.sum_univ_eq_sum_range, sum_eq_mul_ex, Nat.cast_mul, mul_assoc]
    simp only [gain, sum_eq_mul_ex, Law.ex_const_mul, ex_unif_pair, predictor]
  have spare : 0 ≤ gain ν :=
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => excess_nonneg ..
  rw [← total, sum_range_succ]
  refine (abs_le_add_excess (θ ^ ν) ((unif _).ex win)).trans ?_
  linarith [upTo ν le_rfl]

end Levin
end NoAdvice
