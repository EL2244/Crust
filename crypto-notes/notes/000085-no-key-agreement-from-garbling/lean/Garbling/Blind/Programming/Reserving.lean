import Garbling.Blind.Programming.Updates

/-!
# An unlikely query that the parties make has been predicted

This is the count in the proof of Lemma A.23. Suppose that a query is unlikely to be made, and that neither of two views
predicts it. Then among `d²` continuations that include theirs, few others make it, so their chance of making it counts
almost in full toward `Ψ`. As `Ψ` is far below `d²`, this chance is small, even when it is summed over all such queries.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

/-! ## The count, for any function of two independent samples -/

namespace Reserving
variable {α : Type} {d : ℕ}

/-- The sum of `f` over the `d²` pairs in `Y`. This is the paper's `p`. -/
def total (f : α → α → ℝ) (Y : Party × Fin d → α) : ℝ := ∑ i, ∑ j, f (Y (.alice, i)) (Y (.bob, j))

/-- The part of `f` that comes from pairs in which neither member raises its mean to `1 / d`. -/
def unpredicted (μ : Party → Law α) (f : α → α → ℝ) (d : ℕ) (a b : α) : ℝ :=
  if (μ .bob).ex (f a) < 1 / d ∧ (μ .alice).ex (f · b) < 1 / d then f a b else 0

/-- `min 1 s` is at least `s / (1 + s)`, and `1 / (1 + s)` is at least its tangent at `s = 4`. -/
theorem mul_tangent_le {t s : ℝ} (nonneg : 0 ≤ t) (le : t ≤ s) : t * (9 - s) ≤ 25 * min 1 s := by
  rcases le_total 1 s with h | h
  · rw [min_eq_left h]
    rcases le_total s 9 with h' | h'
    · nlinarith [sq_nonneg (s - 9 / 2)]
    · nlinarith
  · rw [min_eq_right h]; nlinarith

variable {μ : Party → Law α} {f : α → α → ℝ} (le_one : ∀ a b, f a b ≤ 1) (pos : 0 < d)
  (unlikely : ((μ .alice).ex fun a => (μ .bob).ex (f a)) ≤ 1 / (d : ℝ) ^ 2)
include le_one pos unlikely

/-- Given one pair in which neither member predicts `f`, the total has mean at most 4. That pair, the rest of its row,
the rest of its column and all the other pairs contribute at most 1 each. -/
theorem ex_total_le_four (i j : Fin d) {a b : α} (quiet : (μ .bob).ex (f a) < 1 / d ∧ (μ .alice).ex (f · b) < 1 / d) :
    ((Law.pi fun i : Party × Fin d => μ i.1).ex fun Y =>
      total f (Function.update (Function.update Y (.bob, j) b) (.alice, i) a)) ≤ 4 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast pos
  simp only [total, Law.ex_sum]
  refine (Finset.sum_le_sum fun i' _ => Finset.sum_le_sum
    (g := fun j' => ((if i' = i then 1 else 0) + 1 / (d : ℝ)) * ((if j' = j then 1 else 0) + 1 / (d : ℝ)))
    fun j' _ => ?_).trans ?_
  · have inv : 0 < 1 / (d : ℝ) := by positivity
    have square := mul_pos inv inv
    have two := ex_pi_two (fun i : Party × Fin d => μ i.1) (i := (.alice, i')) (j := (.bob, j')) (by simp) f
    have left := Law.ex_pi_apply (fun i : Party × Fin d => μ i.1) (.alice, i') (f · b)
    have right := Law.ex_pi_apply (fun i : Party × Fin d => μ i.1) (.bob, j') (f a)
    rw [← one_div_pow, sq] at unlikely
    by_cases hi : i' = i <;> by_cases hj : j' = j <;>
      simp only [Function.update_apply, Prod.mk.injEq, hi, hj, reduceCtorEq, true_and, false_and, ite_true, ite_false,
        Law.ex_const, two, left, right] <;> linarith [quiet.1, quiet.2, le_one a b]
  · simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
    simp [hd.ne']; norm_num

/-- So such a pair keeps a weight of at least 5 when it is weighted by `9` minus the total. -/
theorem ex_weighted_ge (nonneg : ∀ a b, 0 ≤ f a b) (i j : Fin d) :
    5 * ((μ .alice).ex fun a => (μ .bob).ex (unpredicted μ f d a)) ≤ (Law.pi fun i : Party × Fin d => μ i.1).ex
      fun Y => unpredicted μ f d (Y (.alice, i)) (Y (.bob, j)) * (9 - total f Y) := by
  rw [Law.ex_pi_update _ (Party.alice, i), Law.ex_comm (Law.pi _), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun a => ?_
  rw [Law.ex_pi_update _ (Party.bob, j), Law.ex_comm (Law.pi _), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun b => ?_
  simp only [Function.update_self, Function.update_of_ne (show (Party.bob, j) ≠ (Party.alice, i) by simp),
    Law.ex_const_mul, Law.ex_sub, Law.ex_const, unpredicted]
  split_ifs with quiet
  · linarith [mul_le_mul_of_nonneg_left (ex_total_le_four le_one pos unlikely i j quiet) (nonneg a b)]
  · simp

/-- The unpredicted pairs contribute at least a fifth of their share to the total, even when it is cut off at 1. -/
theorem unpredicted_le (nonneg : ∀ a b, 0 ≤ f a b) :
    d ^ 2 * ((μ .alice).ex fun a => (μ .bob).ex (unpredicted μ f d a)) ≤
      5 * (Law.pi fun i : Party × Fin d => μ i.1).ex fun Y => min 1 (total f Y) := by
  have part a b : 0 ≤ unpredicted μ f d a b ∧ unpredicted μ f d a b ≤ f a b := by
    unfold unpredicted; split_ifs <;> simp [nonneg]
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    ex_weighted_ge le_one pos unlikely nonneg i j
  simp only [← Law.ex_sum, ← Finset.sum_mul] at sum
  have cut := (Law.pi fun i : Party × Fin d => μ i.1).ex_mono fun Y =>
    mul_tangent_le (t := ∑ i, ∑ j, unpredicted μ f d (Y (.alice, i)) (Y (.bob, j))) (s := total f Y)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (part _ _).1)
      (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (part _ _).2)
  rw [Law.ex_const_mul] at cut
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

end Reserving

/-! ## Predicting a query -/

namespace State
variable {σ : Setting} (S : State σ)

/-- The probability that the remaining rounds make the query, given the view of one party. -/
def predicts : Party → View σ → Query → ℝ
  | .alice, a, q => (S.law .bob).ex fun b => S.board.hit a b (· = q)
  | .bob, b, q => (S.law .alice).ex fun a => S.board.hit a b (· = q)

/-- The probability that the remaining rounds make the query. -/
def chance (q : Query) : ℝ := (S.law .alice).ex (S.predicts .alice · q)

theorem ex_predicts (p : Party) (q : Query) : (S.law p).ex (S.predicts p · q) = S.chance q := by
  cases p; exacts [rfl, Law.ex_comm _ _ _]

theorem predicts_nonneg (p : Party) (w : View σ) (q : Query) : 0 ≤ S.predicts p w q := by
  cases p <;> exact Law.ex_nonneg _ _ fun _ => Board.hit_nonneg

/-- The remaining rounds make at most `n` queries. -/
theorem sum_chance_le (proper : S.board.Proper) (V : Finset Query) : ∑ q ∈ V, S.chance q ≤ σ.n := by
  simp only [chance, predicts, ← Law.ex_sum, Board.hit, ← Law.ex_card_filter]
  refine Law.ex_le_const _ fun a => Law.ex_le_const _ fun b => Law.ex_le_const _ fun H => Nat.cast_le.2 ?_
  exact le_trans (Finset.card_le_card fun q mem => by simpa using (Finset.mem_filter.1 mem).2)
    (proper.card_future_le (Party.alice.pair a b) H)

/-- The probability that an unlikely query is made although neither party predicts it is at most `5 / d²` times its term
in `Ψ`. -/
theorem pr_unpredicted_le {d : ℕ} (pos : 0 < d) {q : Query} (unlikely : S.chance q ≤ 1 / (d : ℝ) ^ 2) :
    (S.views.ex fun v => σ.table.pr fun H => q ∈ S.board.future v H ∧ ∀ p, S.predicts p (v p) q < 1 / d) ≤
      5 / d ^ 2 * (S.sample d).ex fun Y => S.board.ψ Y (· = q) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (Reserving.unpredicted_le (μ := S.law) (f := (S.board.hit · · (· = q)))
    (fun _ _ => Law.pr_le_one _ _) pos unlikely fun _ _ => Board.hit_nonneg)
  rw [views, Party.ex_pi .alice]
  refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun a => Law.ex_mono _ fun b => ?_) (by positivity)
  unfold Reserving.unpredicted
  split_ifs with quiet
  · exact Law.pr_mono _ fun H h => ⟨q, h.1, rfl⟩
  · exact (Law.pr_eq_zero _ fun H h => quiet ⟨h.2 .alice, h.2 .bob⟩).le

end State

end Garbling.Blind
