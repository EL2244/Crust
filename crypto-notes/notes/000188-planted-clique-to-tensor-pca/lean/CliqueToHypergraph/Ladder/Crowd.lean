import CliqueToHypergraph.Ladder.NextScore

/-!
# Auxiliary cliques (Section 3.3)

We add to the graph many more cliques, distributed like the real one. Any one of them can change places with the real
clique, and yet there are few enough that nearly all rows stay random.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {h n : ℕ} {Clique : Type}

/-- Join every two vertices of `Y`. -/
def addClique (Y : Finset (Inner h n)) (H : InnerGraph h n) : InnerGraph h n :=
  fun e => if e.1.1 ∈ Y ∧ e.1.2 ∈ Y then true else H e

theorem addClique_comm (Y Y' : Finset (Inner h n)) (H : InnerGraph h n) :
    addClique Y (addClique Y' H) = addClique Y' (addClique Y H) :=
  funext fun e => by unfold addClique; split_ifs <;> rfl

theorem innerGraph_eq (Y : Finset (Inner h n)) : innerGraph Y = (unif (InnerGraph h n)).map (addClique Y) := by
  rw [innerGraph, planted_eq, unif_fun]
  refine (congrArg Law.pi (funext fun e => ?_)).trans
    (Law.pi_map (fun _ => unif Bool) fun (e : InnerPair h n) b => if e.1.1 ∈ Y ∧ e.1.2 ∈ Y then true else b)
  by_cases he : e.1.1 ∈ Y ∧ e.1.2 ∈ Y
  · simp only [ite_eq_left he, randomSign_one, Law.map_const]
  · simp only [ite_eq_right he, randomSign_zero, Law.map_id]

variable (π : Law Clique) (inner : Clique → Finset (Inner h n))

/-- A random graph with `m` cliques, drawn independently from `π`. -/
def crowd : ℕ → Law (InnerGraph h n)
  | 0 => unif _
  | m + 1 => π.bind fun X => (crowd m).map (addClique (inner X))

/-- **Lemma 5.7, the exchange.** A clique `X` that is added to `m + 1` others may be added before the last of them. -/
theorem crowd_exchange (m : ℕ) (E : Clique → InnerGraph h n → Prop) :
    (π.ex fun X => (crowd π inner (m + 1)).pr fun H => E X (addClique (inner X) H)) =
      π.ex fun D => π.ex fun X => (crowd π inner m).pr fun H => E X (addClique (inner D) (addClique (inner X) H)) := by
  rw [π.ex_comm π]
  exact π.ex_congr fun X => π.ex_congr fun D => (crowd π inner m).pr_congr fun H => by rw [addClique_comm]

/-- Negate the row of `v` on the part `b`. -/
def negateRow (v : Inner h n) (b : Fin h) : InnerGraph h n → InnerGraph h n :=
  times fun e => ¬ (e.1.1 = v ∧ e.1.2.1 = b)

/-- A quantity that is odd in the row of `v` averages to zero, unless `v` falls in one of the cliques. -/
theorem ex_crowd_le_of_odd (v : Inner h n) (b : Fin h) (m : ℕ) {F : InnerGraph h n → ℝ} (bounded : ∀ H, F H ≤ 1)
    (odd : ∀ H, F (negateRow v b H) = -F H) : (crowd π inner m).ex F ≤ m * π.pr (v ∈ inner ·) := by
  induction m generalizing F with
  | zero =>
    have : ((unif (InnerGraph h n)).ex fun H => F (negateRow v b H)) = _ := ex_unif_times _ F
    simp only [odd, Law.ex_neg] at this
    rw [crowd, Nat.cast_zero, zero_mul]
    linarith
  | succ m ih =>
    rw [Nat.cast_succ, add_one_mul]
    refine π.ex_le_add_pr (mul_nonneg m.cast_nonneg (π.pr_nonneg _)) (fun X => Law.ex_le_const _ bounded) fun X hv =>
      ih (F := fun H => F (addClique (inner X) H)) (fun _ => bounded _) fun H => ?_
    rw [← odd]
    refine congrArg F (funext fun e => ?_)
    by_cases he : e.1.1 = v <;> simp [addClique, negateRow, times, he, hv]

/-- The function `F` looks only at the pairs inside the first `a` parts. -/
abbrev ReadsFirst {β : Type} (a : ℕ) (F : InnerGraph h n → β) : Prop := DependsOn F {e | e.1.1.1.val < a}

theorem twist_negateRow (H : InnerGraph h n) {v : Inner h n} {b : Fin h} (hb : b < v.1) (U : Fin h → Bool)
    (y : Row h n) : times (twist (negateRow v b H) v U) y =
      if U b then negatePart b (times (twist H v U) y) else times (twist H v U) y := by
  funext u
  obtain rfl | ne := eq_or_ne u.1 b
  · cases hU : U u.1 <;> simp [times, twist, negateRow, negatePart, hb, hU]
    cases y u <;> simp
  · split_ifs <;> simp [times, twist, negateRow, negatePart, ne]

theorem pr_agree_below (a : Fin h) (U : Fin h → Bool) :
    ((unif (Fin h → Bool)).pr fun U' => ∀ b < a, U' b = U b) = 1 / 2 ^ a.val := by
  simpa [unif_fun, pr_unif_eq] using Law.pr_pi_forall_mem (fun _ : Fin h => unif Bool) (Iio a) fun b x => x = U b

variable {g : GraphScore h n} {a : Fin h}

/-- Different twists by a random row are uncorrelated, so averaging them divides the mean square by their number. -/
theorem ex_normSq_twisted_le (odd : ∀ H, IsOdd a (g H)) (bounded : ∀ H y, |g H y| ≤ 1) (reads : ReadsFirst a g)
    (m : ℕ) (v : Fin n) : ((crowd π inner m).ex fun H => normSq (twisted (g H) H (a, v)))
      ≤ ((crowd π inner m).ex fun H => normSq (g H)) / 2 ^ a.val + m * π.pr ((a, v) ∈ inner ·) := by
  let F (U U') (H) := corr (fun y => g H (times (twist H (a, v) U) y)) fun y => g H (times (twist H (a, v) U') y)
  have rare : 0 ≤ m * π.pr ((a, v) ∈ inner ·) := mul_nonneg m.cast_nonneg (π.pr_nonneg _)
  have pair (U U' : Fin h → Bool) : (crowd π inner m).ex (F U U') ≤
      (if ∀ b < a, U' b = U b then (crowd π inner m).ex fun H => normSq (g H) else 0)
        + m * π.pr ((a, v) ∈ inner ·) := by
    split_ifs with agree
    · refine le_add_of_le_of_nonneg (Law.ex_congr _ fun H => ?_).le rare
      have : twist H (a, v) U' = twist H (a, v) U := funext fun u => by
        unfold twist; split_ifs with earlier; exacts [by rw [agree _ earlier], rfl]
      simp only [F, this]
      exact (ex_unif_times _ fun y => g H y * g H y).trans (Law.ex_congr _ fun _ => (pow_two _).symm)
    push Not at agree
    obtain ⟨b, hb, differ⟩ := agree
    rw [zero_add]
    refine ex_crowd_le_of_odd π inner (a, v) b m (fun H => Law.ex_le_const _ fun y => (le_abs_self _).trans ?_)
      fun H => (Law.ex_congr _ fun y => ?_).trans (Law.ex_neg _ _)
    · rw [abs_mul]; exact mul_le_one₀ (bounded _ _) (abs_nonneg _) (bounded _ _)
    · have : g (negateRow (a, v) b H) = g H := reads fun e he => by
        simp [negateRow, times, show e.1.1 ≠ (a, v) from fun eq => by simp [eq] at he]
      simp only [this, twist_negateRow H (v := (a, v)) hb, Bool.eq_not_of_ne differ]
      cases U b <;> simp [(odd H).odd b hb]
  have expand (H) : normSq (twisted (g H) H (a, v)) = (unif _).ex fun U => (unif _).ex fun U' => F U U' H := by
    simp only [F, corr, ← Law.ex_comm (unif (Row h n)), Law.ex_const_mul, Law.ex_mul_const, normSq, twisted, pow_two]
  simp only [expand, Law.ex_comm (crowd π inner m)]
  refine Law.ex_le_const _ fun U => (Law.ex_mono _ (pair U)).trans_eq ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_ite, pr_agree_below]
  ring

/-- **Lemma 5.9, one step.** The noise shrinks by a factor that grows from stage to stage. -/
theorem ex_normSq_nextScore_le (odd : ∀ H, IsOdd a (g H)) (bounded : ∀ H y, |g H y| ≤ 1) (reads : ReadsFirst a g)
    (hn : 0 < n) (sparse : ∀ X ∈ π.support, (inPart (inner X) a).card ≤ 2 * √n) (α : ℝ) (m : ℕ) :
    ((crowd π inner m).ex fun H => normSq (nextScore α a (g H) H))
      ≤ α ^ 2 * (((crowd π inner m).ex fun H => normSq (g H)) / 2 ^ a.val + 2 * m / √n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have few : ∑ v, π.pr ((a, v) ∈ inner ·) ≤ 2 * √n := by
    rw [← π.ex_card_filter]; exact π.ex_le_const_support sparse
  set noise := ((crowd π inner m).ex fun H => normSq (g H)) / 2 ^ a.val
  calc _ ≤ α ^ 2 / n * ∑ v, (crowd π inner m).ex fun H => normSq (twisted (g H) H (a, v)) := by
        rw [← Law.ex_sum, ← Law.ex_const_mul]
        exact Law.ex_mono _ fun H => normSq_nextScore_le (odd H) α H
    _ ≤ α ^ 2 / n * ∑ v, (noise + m * π.pr ((a, v) ∈ inner ·)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ex_normSq_twisted_le π inner odd bounded reads m v)
          (by positivity)
    _ ≤ α ^ 2 / n * (n * noise + m * (2 * √n)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
    _ = _ := by
        rw [show 2 * m / √n = 2 * m * (√n / n) by rw [Real.sqrt_div_self']; ring]
        field_simp

end CliqueToHypergraph
