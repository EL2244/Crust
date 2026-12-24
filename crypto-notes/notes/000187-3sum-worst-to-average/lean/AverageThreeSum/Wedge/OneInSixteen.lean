import AverageThreeSum.Statements
import AverageThreeSum.Wedge.Fresh

/-!
# One chance in sixteen

Three uniform integers in `[-W, W]` have sum zero with probability about `3 / (8 W)`, and a list has about `n³ / 6`
triples. So for `W = n³` the expected number of solutions is just under 1/16. Two solutions are rare, so this is nearly
the probability of having one.
-/

noncomputable section
namespace AverageThreeSum
open Finset Function

/-- Bonferroni's inequality: the first two terms of inclusion and exclusion give a lower bound. -/
theorem bonferroni {α J : Type} [Fintype J] (μ : Law α) {E : J → α → Prop} {p r : ℝ} (nonneg : 0 ≤ r)
    (one : ∀ j, μ.pr (E j) = p) (two : ∀ j j', j ≠ j' → (μ.pr fun a => E j a ∧ E j' a) ≤ r) :
    Fintype.card J * p - (Fintype.card J : ℝ) ^ 2 * r / 2 ≤ μ.pr fun a => ∃ j, E j a := by
  classical
  suffices ∀ s : Finset J, #s * p - (#s : ℝ) ^ 2 * r / 2 ≤ μ.pr fun a => ∃ j ∈ s, E j a by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s new ih =>
    have overlap : (μ.pr fun a => E j a ∧ ∃ j' ∈ s, E j' a) ≤ #s * r :=
      calc _ ≤ μ.pr fun a => ∃ j' ∈ s, E j a ∧ E j' a :=
            μ.pr_mono fun a ⟨first, j', mem, second⟩ => ⟨j', mem, first, second⟩
        _ ≤ #s * r := μ.pr_exists_mem_le_card_mul s fun j' mem => two j j' fun same => new (same ▸ mem)
    simp only [card_insert_of_notMem new, mem_insert, exists_eq_or_imp, Nat.cast_succ]
    linarith [μ.pr_or_add_pr_and (E j) fun a => ∃ j' ∈ s, E j' a, one j]

/-! ## One triple, and two -/

private theorem sum_bounded {W : ℕ} (f : ℤ → ℕ) : ∑ a : Bounded W, f a = ∑ a ∈ Icc (-W : ℤ) W, f a :=
  (sum_subtype _ (fun _ => mem_Icc.trans abs_le.symm) f).symm

private theorem sum_natAbs (W : ℕ) : ∑ a : Bounded W, a.val.natAbs = W * (W + 1) := by
  have gauss := sum_range_id_mul_two (W + 1)
  rw [sum_bounded Int.natAbs]
  zify [Nat.add_sub_cancel] at gauss ⊢
  simpa [sum_Icc_of_even_eq_range (f := (|·|)) abs_neg, mul_comm] using gauss

/-- If the first of three integers is `a`, then `2 W + 1 - |a|` choices of the second leave room for a third. -/
private theorem card_zero_sums (W : ℕ) :
    #{x : Bounded W × Bounded W × Bounded W | (x.1 + x.2.1 + x.2.2 : ℤ) = 0} = 3 * W ^ 2 + 3 * W + 1 := by
  have third (s : ℤ) : (∑ c : Bounded W, if s + c = 0 then 1 else 0) = if -s ∈ Icc (-W : ℤ) W then 1 else 0 := by
    rw [sum_bounded fun c => if s + c = 0 then 1 else 0]
    simp only [add_eq_zero_iff_neg_eq, sum_ite_eq]
  have second (a : Bounded W) :
      (∑ b : Bounded W, if -(a + b : ℤ) ∈ Icc (-W : ℤ) W then 1 else 0) + a.val.natAbs = 2 * W + 1 := by
    have := abs_le.1 a.2
    have room : {b ∈ Icc (-W : ℤ) W | -(a + b : ℤ) ∈ Icc (-W : ℤ) W} =
        Icc (max (-W : ℤ) (-W - a)) (min (W : ℤ) (W - a)) :=
      Finset.ext fun _ => by simp only [mem_filter, mem_Icc]; omega
    rw [sum_bounded fun b => if -(a + b : ℤ) ∈ Icc (-W : ℤ) W then 1 else 0, ← card_filter, room, Int.card_Icc]
    omega
  have total := sum_congr (s₁ := univ) rfl fun a _ => second a
  rw [sum_add_distrib, sum_natAbs, sum_const, card_univ, card_bounded, smul_eq_mul] at total
  simp only [card_filter, Fintype.sum_prod_type, third]
  linarith

/-- The probability that three uniform integers in `[-W, W]` have sum zero. -/
private def chance (W : ℝ) : ℝ := (3 * W ^ 2 + 3 * W + 1) / (2 * W + 1) ^ 3

variable {n : ℕ}

private theorem pr_solution (W : ℕ) (I : Triple n) :
    (unif (Fin n → Bounded W)).pr (integerSum W n · I = 0) = chance W := by
  have tuple : Bijective fun x : Fin 3 → Bounded W => (x 0, x 1, x 2) :=
    bijective_iff_has_inverse.2
      ⟨fun x => ![x.1, x.2.1, x.2.2], fun x => funext fun t => by fin_cases t <;> rfl, fun _ => rfl⟩
  have uniform : (law fun h : Fin n → Bounded W => (h (I.val 0), h (I.val 1), h (I.val 2))) = unif _ :=
    (law_comp (law_restrict I.injective) fun x : Fin 3 → Bounded W => (x 0, x 1, x 2)).trans (law_bijective tuple)
  simp only [integerSum, tripleSum_eq]
  rw [pr_unif_comp uniform fun x => (x.1 + x.2.1 + x.2.2 : ℤ) = 0, pr_unif, card_zero_sums]
  simp [chance, card_bounded, pow_three]

/-- A second triple has an entry outside the first. -/
private theorem pr_two_solutions_le (W : ℕ) (I I' : Triple n) (ne : I ≠ I') :
    ((unif (Fin n → Bounded W)).pr fun h => integerSum W n h I = 0 ∧ integerSum W n h I' = 0) ≤
      chance W / (2 * W + 1) := by
  obtain ⟨t, outside⟩ := Triple.exists_outside ne.symm
  rw [← pr_solution W I]
  refine (pr_and_tripleSum_le Subtype.val_injective I' t 0 fun h x zero => ?_).trans_eq (by simp [card_bounded])
  simpa only [integerSum, tripleSum, update_of_ne (outside _)] using zero

/-! ## All triples -/

/-- There are about twelve integers in `[-n³, n³]` for each triple. -/
private theorem card_triple_between (large : 200 ≤ n) :
    0.082 * (2 * (n ^ 3 : ℕ) + 1 : ℝ) ≤ Fintype.card (Triple n) ∧ (Fintype.card (Triple n) : ℝ) ≤ (n ^ 3 : ℕ) / 6 := by
  have count := congrArg (Nat.cast (R := ℝ)) (six_mul_card_triple n)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at count ⊢
  replace large : (200 : ℝ) ≤ n := by exact_mod_cast large
  have square := mul_le_mul_of_nonneg_right large n.cast_nonneg
  have cube := mul_le_mul_of_nonneg_right square n.cast_nonneg
  constructor <;> linarith

/-- For such a number `M` of triples, the expected number of solutions lies between 0.0615 and 1/16. -/
private theorem expected_solutions {M W : ℝ} (nonneg : 0 ≤ W) (many : 0.082 * (2 * W + 1) ≤ M) (few : M ≤ W / 6) :
    0.0615 ≤ M * chance W ∧ M * chance W ≤ 1 / 16 := by
  have zeros : 0 ≤ 3 * W ^ 2 + 3 * W + 1 := by positivity
  rw [chance, ← mul_div_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right many zeros]
  · linarith [mul_le_mul_of_nonneg_right few zeros, sq_nonneg W]

private theorem pr_solvable_mem_Icc {W : ℕ} (many : 0.082 * (2 * W + 1 : ℝ) ≤ Fintype.card (Triple n))
    (few : (Fintype.card (Triple n) : ℝ) ≤ W / 6) :
    ((unif (Fin n → Bounded W)).pr fun h => ∃ I, integerSum W n h I = 0) ∈ Set.Icc (1 / 17) (1 / 16) := by
  obtain ⟨above, below⟩ := expected_solutions W.cast_nonneg many few
  have upper := Law.pr_exists_le_card_mul_const _ fun I : Triple n => (pr_solution W I).le
  have lower := bonferroni _ (by unfold chance; positivity) (pr_solution (n := n) W) (pr_two_solutions_le W)
  refine ⟨le_trans ?_ lower, upper.trans below⟩
  generalize Fintype.card (Triple n) = M at few above below ⊢
  have sparse : M / (2 * W + 1 : ℝ) ≤ 1 / 12 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have pairs : (M : ℝ) ^ 2 * (chance W / (2 * W + 1)) ≤ 1 / 16 * (1 / 12) :=
    calc _ = M * chance W * (M / (2 * W + 1)) := by ring
      _ ≤ _ := mul_le_mul below sparse (by positivity) (by norm_num)
  linarith

theorem one_in_sixteen : OneInSixteen :=
  (Filter.eventually_ge_atTop 200).mono fun _ large =>
    pr_solvable_mem_Icc (card_triple_between large).1 (card_triple_between large).2

end AverageThreeSum
