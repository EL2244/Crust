import MirrorTheory.Systems.Throws
import MirrorTheory.RandomSets.Disjoint
/-!
# Theorem 3.1 for thrown rigid sets

We drop the gain `γ / 3` from repeats, and take the head start `m' / 2` out of the product of the `b_i`. With one class, `m' = m`,
and the head start covers the whole loss `4 s m`.
-/
noncomputable section
open Finset
open Fintype (card)
open Real (exp)

namespace MirrorTheory.Throws
variable {G V ι C : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype C]
  [DecidableEq C] (T : Throws G V ι C)

/-- For `w n = n` and no forbidden values, the sum of the cubes of the sizes, over `N`. -/
def s : ℝ :=
  (T.w₀ * (card C * #T.F) ^ 2 + ∑ j with 2 ≤ #(T.points j), T.w #(T.points j) * (#(T.points j) : ℝ) ^ 2) / card G

/-- The number of ordered pairs of points that are glued together, over `N`. -/
def m : ℝ := (∑ j, (#(T.points j) : ℝ) * (#(T.points j) - 1)) / card G

/-- The same for pairs of one class, which would otherwise have had to avoid each other. -/
def m' : ℝ := (∑ j, ∑ c, (#{a ∈ T.points j | T.cls a = c} : ℝ) * (#{a ∈ T.points j | T.cls a = c} - 1)) / card G

/-- The probability for loose points, multiplied by the head start and the loss. -/
def lowerBound : ℝ :=
  exp (T.m' / 2 - 4 * T.s * T.m) * (∏ c, (card G - #T.F).descFactorial #{a | T.cls a = c} : ℕ) / (card G : ℝ) ^ card V

theorem lowerBound_nonneg : 0 ≤ T.lowerBound :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

section
variable (O : T.Numbering)

theorem s_eq : (T.randomSets O).s = T.s := by
  rw [RandomSets.s, s, sum_range_succ_eq_add_sum_Icc, n_zero, Nat.cast_mul, ← O.sum_large_blocks fun A => T.w #A * (#A : ℝ) ^ 2,
    sum_congr rfl fun j hj => by rw [T.n_of_pos O (mem_Icc.1 hj).1, T.w_of_pos O (mem_Icc.1 hj).1]]
  rfl

theorem m_eq : (T.randomSets O).m = T.m := by
  have large (n : ℕ) (h : (n : ℝ) * (n - 1) ≠ 0) : 2 ≤ n := by obtain _ | _ | n := n <;> simp_all
  rw [m, ← sum_filter_of_ne fun j _ => large #(T.points j), ← O.sum_large_blocks fun A => #A * (#A - 1), RandomSets.m,
    sum_congr rfl fun j hj => by rw [T.n_of_pos O (mem_Icc.1 hj).1]]
  rfl

/-- The head starts of all the classes together. -/
theorem le_prod_b (room : ∀ c, #T.F + #{a | T.cls a = c} ≤ card G) :
    exp (T.m' / 2) * ((∏ c, (card G - #T.F).descFactorial #{a | T.cls a = c} : ℕ) / (card G : ℝ) ^ card V) ≤
      ∏ i ∈ Icc 1 O.k', (T.randomSets O).b i := by
  have each (c : C) := head_start (N := card G) (k := O.k') Fintype.card_pos ((T.randomSets O).count · c)
    (((T.hypotheses O room).room c).trans_eq (T.orbitSize_eq O c))
  have classes : ∑ c, #{a | T.cls a = c} = card V := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  have pairs : T.m' =
      (∑ c, ∑ i ∈ Icc 1 O.k', ((T.randomSets O).count i c : ℝ) * ((T.randomSets O).count i c - 1)) / card G := by
    rw [sum_comm, m', ← O.sum_blocks (fun A => ∑ c, (#{a ∈ A | T.cls a = c} : ℝ) * (#{a ∈ A | T.cls a = c} - 1)) (by simp)]
    exact congrArg (· / _) (sum_congr rfl fun j hj => by simp only [T.count_of_pos O (mem_Icc.1 hj).1])
  simp only [RandomSets.b, orbitSize_eq]
  rw [prod_comm]
  refine (prod_le_prod₀ (fun c _ => ?_) fun c _ => each c).trans_eq' ?_
  · exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
  · simp only [sum_count, prod_mul_distrib, ← Real.exp_sum, ← sum_div, prod_div_distrib, prod_pow_eq_pow_sum, classes, pairs,
      Nat.cast_prod]
    rfl

/-- Our bound is at most that of Theorem 3.1. -/
theorem lowerBound_le (room : ∀ c, #T.F + #{a | T.cls a = c} ≤ card G) :
    letI R := T.randomSets O
    T.lowerBound ≤ exp (R.γ / 3 - 4 * R.s * R.m) * ∏ i ∈ Icc 1 R.k', R.b i := by
  have gain : 0 ≤ (T.randomSets O).γ := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
  rw [s_eq, m_eq, lowerBound, sub_eq_neg_add (T.m' / 2), Real.exp_add, mul_div_assoc, mul_assoc (exp _)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (T.le_prod_b O room)
    (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))) (Real.exp_pos _).le

end

/-- **The common form of Corollaries 3.2, 5.6 and 6.1.** -/
theorem lowerBound_le_pr (small : T.s ≤ 1 / 8) : T.lowerBound ≤ (unif (ι → G)).pr fun g => T.Valid (T.throw g) := by
  by_cases room : ∀ c, #T.F + #{a | T.cls a = c} ≤ card G
  · obtain ⟨O⟩ := T.nonempty_numbering
    calc T.lowerBound
        ≤ (Law.pi fun j : Fin (O.k' + 1) => law (T.set O j)).pr fun B => Pairwise fun i j => Disjoint (B i) (B j) :=
          (T.lowerBound_le O room).trans (random_sets_theorem G _ C _ (T.hypotheses O room) ((T.s_eq O).trans_le small))
      _ ≤ (unif (Fin (O.k' + 1) → G)).pr fun g => T.Valid (O.glued.throw g) := by
          rw [← law_pi_eq_pi, pr_law]
          exact Law.pr_mono _ fun g => T.valid_of_disjoint O
      _ = _ := O.pr_throw T.Valid
  · obtain ⟨c, hc⟩ := not_forall.1 room
    have := card_le_univ T.F
    rw [lowerBound, prod_eq_zero (mem_univ c) (Nat.descFactorial_of_lt (by omega)), Nat.cast_zero, mul_zero, zero_div]
    exact Law.pr_nonneg _ _

/-- With one class, the head start covers the loss. -/
theorem loose_le_lowerBound (T : Throws G V ι Unit) (small : T.s ≤ 1 / 8) :
    (card G - #T.F).descFactorial (card V) / (card G : ℝ) ^ card V ≤ T.lowerBound := by
  have same : T.m' = T.m := by simp [m, m']
  have nonneg : 0 ≤ T.m :=
    div_nonneg (sum_nonneg fun j _ => Nat.cast_descFactorial_two ℝ _ ▸ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have covers : 1 ≤ exp (T.m' / 2 - 4 * T.s * T.m) := Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_right small nonneg])
  refine div_le_div_of_nonneg_right ((le_mul_of_one_le_left (Nat.cast_nonneg _) covers).trans_eq' ?_)
    (pow_nonneg (Nat.cast_nonneg _) _)
  simp

omit [Fintype ι] in
theorem Valid.injective {T : Throws G V ι Unit} {P : V → G} (h : T.Valid P) : P.Injective := fun a b => h.1 a b rfl

end MirrorTheory.Throws
