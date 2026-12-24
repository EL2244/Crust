import Mathlib

/-!
# The weak designs of Raz, Reingold and Vadhan

A seed is arranged in `l` rows of `b + 1` bits, and a set of the design takes one position from each row. If a set is
chosen at random, then the mean of `2 ^ |overlap|` with any given set is `(1 + 1 / (b + 1)) ^ l`. Choosing its positions
greedily, one row at a time, does at least as well against all earlier sets together.
-/

noncomputable section

open Finset

namespace WeakDesign

variable {m l b : ℕ}

/-- A choice of one position in each row. -/
abbrev Choice (l b : ℕ) : Type := Fin l → Fin (b + 1)

/-- The sum of `2 ^ |overlap|` between `c` and the sets before the `i`-th, counting only the first `T` rows. -/
def cost (D : Fin m → Choice l b) (i T : ℕ) (c : Choice l b) : ℕ :=
  ∑ j ∈ univ.filter fun j : Fin m => j.val < i, 2 ^ (univ.filter fun t : Fin l => t.val < T ∧ D j t = c t).card

/-- The choice `c` with position `v` in row `T`. -/
def setRow (c : Choice l b) (T : ℕ) (v : Fin (b + 1)) : Choice l b := fun t => if t.val = T then v else c t

/-- The first position in row `T` that minimizes the cost. -/
def best (D : Fin m → Choice l b) (i T : ℕ) (c : Choice l b) : Fin (b + 1) :=
  ((List.finRange (b + 1)).find? fun v =>
    decide (∀ v', cost D i (T + 1) (setRow c T v) ≤ cost D i (T + 1) (setRow c T v'))).getD 0

/-- The `i`-th set, after its first `T` positions have been chosen. -/
def nextSet (D : Fin m → Choice l b) (i : ℕ) : ℕ → Choice l b
  | 0 => fun _ => 0
  | T + 1 => setRow (nextSet D i T) T (best D i T (nextSet D i T))

/-- The design, after its first `i` sets have been chosen. -/
def firstSets (m l b : ℕ) : ℕ → Fin m → Choice l b
  | 0 => fun _ _ => 0
  | i + 1 => fun j => if j.val = i then nextSet (firstSets m l b i) i l else firstSets m l b i j

theorem best_le (D : Fin m → Choice l b) (i T : ℕ) (c : Choice l b) (v : Fin (b + 1)) :
    cost D i (T + 1) (setRow c T (best D i T c)) ≤ cost D i (T + 1) (setRow c T v) := by
  obtain ⟨v₀, -, least⟩ := exists_min_image univ (fun v => cost D i (T + 1) (setRow c T v)) univ_nonempty
  unfold best
  cases h : List.find? _ _ with
  | none => exact absurd (decide_eq_true fun v => least v (mem_univ v)) (List.find?_eq_none.1 h v₀ (by simp))
  | some v₁ =>
    have found := List.find?_some h
    exact of_decide_eq_true found v

/-- Of the `b + 1` positions in a new row, exactly one doubles the term of a given earlier set. -/
theorem sum_cost (D : Fin m → Choice l b) (i : ℕ) {T : ℕ} (hT : T < l) (c : Choice l b) :
    ∑ v, cost D i (T + 1) (setRow c T v) = (b + 2) * cost D i T c := by
  simp only [cost]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  generalize hS : (univ.filter fun t : Fin l => t.val < T ∧ D j t = c t) = S
  have term (v : Fin (b + 1)) : 2 ^ (univ.filter fun t : Fin l => t.val < T + 1 ∧ D j t = setRow c T v t).card =
      2 ^ S.card + if D j ⟨T, hT⟩ = v then 2 ^ S.card else 0 := by
    have overlap : (univ.filter fun t : Fin l => t.val < T + 1 ∧ D j t = setRow c T v t) =
        if D j ⟨T, hT⟩ = v then insert ⟨T, hT⟩ S else S := by
      ext ⟨t, ht⟩
      by_cases e : t = T
      · subst e
        split_ifs with h <;> simp [← hS, setRow, h]
      · have : t ≤ T ↔ t < T := by omega
        split_ifs <;> simp [← hS, setRow, e, this]
    rw [overlap]
    split_ifs
    · rw [card_insert_of_notMem (by simp [← hS]), pow_succ, mul_two]
    · rfl
  simp only [term, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem cost_nextSet_le (D : Fin m → Choice l b) (i : ℕ) {T : ℕ} (hT : T ≤ l) :
    (cost D i T (nextSet D i T) : ℝ) ≤ m * (1 + 1 / (b + 1 : ℝ)) ^ T := by
  induction T with
  | zero => simpa [cost] using card_le_univ (univ.filter fun j : Fin m => j.val < i)
  | succ T ih =>
    have step : (b + 1) * cost D i (T + 1) (nextSet D i (T + 1)) ≤ (b + 2) * cost D i T (nextSet D i T) := by
      rw [← sum_cost D i hT]
      simpa [nextSet] using sum_le_sum fun v (_ : v ∈ univ) => best_le D i T (nextSet D i T) v
    have step : (b + 1 : ℝ) * cost D i (T + 1) (nextSet D i (T + 1)) ≤ (b + 2) * cost D i T (nextSet D i T) := by
      exact_mod_cast step
    have pos : (0 : ℝ) < b + 1 := by positivity
    refine le_of_mul_le_mul_left (step.trans ?_) pos
    calc _ ≤ (b + 2) * (m * (1 + 1 / (b + 1 : ℝ)) ^ T) := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = _ := by
        rw [pow_succ]
        generalize (1 + 1 / (b + 1 : ℝ)) ^ T = y
        field_simp
        ring

theorem firstSets_stable {i i' : ℕ} (le : i ≤ i') {j : Fin m} (hj : j.val < i) :
    firstSets m l b i' j = firstSets m l b i j := by
  induction i', le using Nat.le_induction with
  | base => rfl
  | succ i' le ih => rw [firstSets, ← ih]; exact ite_eq_right (by omega)

end WeakDesign

open WeakDesign

/-- The greedy design of `m` sets. -/
def weakDesign (m l b : ℕ) : Fin m → Choice l b := firstSets m l b m

/-- The total size of the tables that describe the earlier output bits, as functions of the `i`-th set's seed bits. -/
def WeakDesign.load {m l b : ℕ} (D : Fin m → Choice l b) (i : Fin m) : ℕ :=
  ∑ j ∈ univ.filter (· < i), 2 ^ (univ.filter fun t => D j t = D i t).card

theorem load_weakDesign_le (m l b : ℕ) (i : Fin m) :
    (load (weakDesign m l b) i : ℝ) ≤ m * Real.exp (l / (b + 1)) := by
  have last : weakDesign m l b i = nextSet (firstSets m l b i) i l :=
    (firstSets_stable i.2 (Nat.lt_succ_self _)).trans (ite_eq_left rfl)
  have same : load (weakDesign m l b) i = cost (firstSets m l b i) i l (nextSet (firstSets m l b i) i l) :=
    sum_congr rfl fun j hj => by
      rw [last, weakDesign, firstSets_stable i.2.le (mem_filter.1 hj).2]
      simp
  rw [same, div_eq_mul_one_div (l : ℝ), Real.exp_nat_mul]
  refine (cost_nextSet_le _ _ le_rfl).trans (mul_le_mul_of_nonneg_left ?_ m.cast_nonneg)
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (b + 1 : ℝ))]) l
