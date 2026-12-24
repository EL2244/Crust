import AverageThreeSum.Definitions.Problems
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Basic

/-!
# Planted and uniform instances (Remarks 6.10 and 7.4)

Let `Z` be the number of solutions of an instance, and `μ` its mean for a uniform instance. An instance is planted
`Z / μ` times as often as it is drawn uniformly, and each of its solutions is equally likely to be the planted one. So
as long as `μ` is not large, an algorithm for any of the search problems also finds the planted solution. This holds for
lists and for graphs alike.
-/

noncomputable section
namespace AverageThreeSum
open Filter Finset Shared
open scoped BigOperators Classical

section
variable {X J Γ : Type} [AddCommGroup X] [AddCommGroup Γ] {sum : X → J → Γ}

/-- The sums are additive, and any one of them can be changed at will while any other stays fixed. So in a uniform
instance they are uniform and pairwise independent. -/
structure FreeSums (sum : X → J → Γ) : Prop where
  add : ∀ h h' j, sum (h + h') j = sum h j + sum h' j
  one : ∀ j σ, ∃ h, sum h j = σ
  two : ∀ j j', j ≠ j' → ∀ σ, ∃ h, sum h j = σ ∧ sum h j' = 0

variable (sum) in
/-- The number `Z` of solutions of an instance. -/
def solutions [Fintype J] (h : X) : ℕ := #{j | sum h j = 0}

variable (J Γ) in
/-- The mean number `μ` of solutions of a uniform instance. -/
def density [Fintype J] : ℝ := Fintype.card J / Nat.card Γ

theorem density_pos [Fintype J] [Nonempty J] [Finite Γ] : 0 < density J Γ :=
  div_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Nat.card_pos)

namespace FreeSums
variable [Finite X] [Finite Γ] (free : FreeSums sum)
include free

/-! ## The planted distribution -/

theorem law_sum (j : J) : (law fun h => sum h j) = unif Γ :=
  law_of_surjective (AddMonoidHom.mk' (sum · j) (free.add · · j)) (free.one j)

theorem pr_solution (j : J) : ((unif X).pr fun h => sum h j = 0) = 1 / Nat.card Γ :=
  (pr_unif_comp (free.law_sum j) (· = 0)).trans (mass_unif' 0)

theorem pr_two_solutions {j j' : J} (ne : j ≠ j') :
    ((unif X).pr fun h => sum h j = 0 ∧ sum h j' = 0) = 1 / Nat.card Γ * (1 / Nat.card Γ) := by
  have onto : Function.Surjective fun h => (sum h j, sum h j') := fun σ => by
    obtain ⟨h, first, zero⟩ := free.two j j' ne σ.1
    obtain ⟨h', second, zero'⟩ := free.two j' j ne.symm σ.2
    exact ⟨h + h', by simp [free.add, first, second, zero, zero']⟩
  have both : (law fun h => (sum h j, sum h j')) = unif (Γ × Γ) :=
    law_of_surjective (AddMonoidHom.mk' (fun h => (sum h j, sum h j')) (by simp [free.add])) onto
  rw [pr_unif_comp both fun σ => σ.1 = 0 ∧ σ.2 = 0, ← unif_prod_unif, ← mass_unif' 0]
  exact Law.pr_prod_and _ _ (· = 0) (· = 0)

theorem ex_planted (j : J) (φ : X → ℝ) :
    (planted sum j).ex φ = Nat.card Γ * (unif X).ex fun h => if sum h j = 0 then φ h else 0 := by
  rw [← Law.pr_mul_ex_cond, free.pr_solution, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.2 Nat.card_pos.ne'),
    one_mul, planted]

/-- Subtracting any instance with the same sum at `j` turns a uniform instance into a planted one. -/
theorem law_sub (j : J) (w : Γ → X) (same : ∀ σ, sum (w σ) j = σ) : (law fun h => h - w (sum h j)) = planted sum j := by
  have := Fintype.ofFinite Γ
  refine Law.ext' fun φ => ?_
  have each (σ : Γ) : ((unif X).ex fun h => if sum h j = σ then φ (h - w σ) else 0) =
      (unif X).ex fun h => if sum h j = 0 then φ h else 0 := by
    rw [← ex_unif_comp (law_add_right (w σ))]
    simp [free.add, same]
  calc _ = ∑ σ, (unif X).ex fun h => if sum h j = σ then φ (h - w σ) else 0 := by simp [← Law.ex_sum]
    _ = _ := by simp [each, free.ex_planted]

variable [Fintype J]

/-- All pairs of an instance and one of its solutions are planted equally often. -/
theorem expect_planted (φ : J → X → ℝ) :
    density J Γ * 𝔼 j, (planted sum j).ex (φ j) = (unif X).ex fun h => ∑ j with sum h j = 0, φ j h := by
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have : (0 : ℝ) < Nat.card Γ := Nat.cast_pos.2 Nat.card_pos
  simp only [sum_filter, Law.ex_sum, Fintype.expect_eq_sum_div_card, density, free.ex_planted, ← mul_sum]
  field_simp

/-- An algorithm finds a solution of a uniform instance `μ` times as often as it finds the planted solution. -/
theorem findsSolution_unif (A : X → Law (Option J)) :
    findsSolution sum (unif X) A = density J Γ * 𝔼 j, ((planted sum j).bind A).pr (· = some j) := by
  refine (Law.ex_congr _ fun h => ?_).trans (free.expect_planted fun j h => (A h).pr (· = some j)).symm
  simp only [Law.pr_eq, ← Law.ex_sum]
  exact Law.ex_congr _ fun answer => by cases answer <;> simp

/-! ## The number of solutions -/

theorem ex_solutions : ((unif X).ex fun h => solutions sum h) = density J Γ := by
  refine ((unif X).ex_card_filter univ fun j h => sum h j = 0).trans ?_
  simp only [free.pr_solution, sum_const, card_univ, nsmul_eq_mul, mul_one_div, density]

theorem ex_solutions_sq_le : ((unif X).ex fun h => (solutions sum h : ℝ) ^ 2) ≤ density J Γ * (1 + density J Γ) :=
  let chance : ℝ := 1 / Nat.card Γ
  calc _ = ∑ j, ∑ j', (unif X).pr fun h => sum h j = 0 ∧ sum h j' = 0 := by
        simp only [solutions, natCast_card_filter, sq, sum_mul_sum, Law.ex_sum, Law.pr_eq, ite_zero_mul_ite_zero,
          mul_one]
    _ ≤ ∑ j : J, ∑ j' : J, ((if j = j' then chance else 0) + chance * chance) := by
        refine sum_le_sum fun j _ => sum_le_sum fun j' _ => ?_
        split_ifs with same
        · simp only [same, and_self, free.pr_solution, chance, le_add_iff_nonneg_right, mul_self_nonneg]
        · rw [free.pr_two_solutions same, zero_add]
    _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, density, chance]
        ring

/-- A uniform instance has exactly one solution with probability at least `μ (1 - μ)`. -/
theorem le_pr_unique : density J Γ * (1 - density J Γ) ≤ (unif X).pr fun h => ∃! j, sum h j = 0 := by
  have parabola (Z : ℕ) : (2 * Z - Z ^ 2 : ℝ) ≤ if Z = 1 then 1 else 0 := by
    obtain rfl | rfl | two : Z = 0 ∨ Z = 1 ∨ 2 ≤ Z := by omega
    · norm_num
    · norm_num
    · rw [ite_eq_right (by omega), sub_nonpos, sq]
      exact_mod_cast Nat.mul_le_mul_right Z two
  have moments := (unif X).ex_mono fun h => parabola (solutions sum h)
  rw [Law.ex_sub, Law.ex_const_mul, free.ex_solutions, ← Law.pr_eq] at moments
  rw [Law.pr_congr (F := fun h => solutions sum h = 1) _ fun h => Fintype.existsUnique_iff_card_one _]
  linarith [free.ex_solutions_sq_le]

/-! ## Every search finds the planted solution -/

variable [Written X] [Written J] {A : X → Law (Option J)} {p μ : ℝ}

/-- **Remark 7.4, first case,** and the step for non-planted search in Lemma 6.9. -/
theorem recovery_of_search (sparse : density J Γ ≤ μ) (pos : 0 < p) (h : p ≤ (search sum).success A) :
    p / μ ≤ (plantedRecovery sum).success A := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact absurd h (by simpa [findsSolution] using pos)
  calc p / μ ≤ p / density J Γ := div_le_div_of_nonneg_left pos.le density_pos sparse
    _ ≤ _ := (div_le_iff₀' density_pos).2 (h.trans_eq (free.findsSolution_unif A))

/-- **Remark 7.4, second case.** -/
theorem recovery_of_uniqueSearch (sparse : density J Γ ≤ μ) (pos : 0 < p) (h : p ≤ (uniqueSearch sum).success A) :
    p * (1 - μ) ≤ (plantedRecovery sum).success A := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact absurd h (by simpa [findsSolution] using pos)
  have dense : 0 < density J Γ := density_pos
  refine le_of_mul_le_mul_left ?_ dense
  calc _ = density J Γ * (1 - μ) * p := by ring
    _ ≤ density J Γ * (1 - density J Γ) * p := by gcongr
    _ ≤ ((unif X).pr fun h => ∃! j, sum h j = 0) * (uniqueSearch sum).success A :=
        mul_le_mul free.le_pr_unique h pos.le (Law.pr_nonneg ..)
    _ ≤ findsSolution sum (unif X) A := by
        refine (Law.pr_mul_ex_cond ..).trans_le (Law.ex_mono _ fun h => ?_)
        split_ifs
        exacts [le_rfl, Law.pr_nonneg ..]
    _ = _ := free.findsSolution_unif A

/-- **Remark 6.10 and Remark 7.4, third case,** by the Cauchy-Schwarz inequality. -/
theorem recovery_of_plantedSearch (sparse : density J Γ ≤ μ) (pos : 0 < p) (h : p ≤ (plantedSearch sum).success A) :
    p ^ 2 / (1 + μ) ≤ (plantedRecovery sum).success A := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact absurd h (by simpa using pos)
  have dense : 0 < density J Γ := density_pos
  let succeeds (h : X) : ℝ := (A h).pr fun answer => ∃ j ∈ answer, sum h j = 0
  have weighted : density J Γ * p ≤ (unif X).ex fun h => solutions sum h * succeeds h :=
    calc _ ≤ density J Γ * (plantedSearch sum).success A := by gcongr
      _ = _ := (free.expect_planted fun _ => succeeds).trans (by simp [solutions])
  have moment : ((unif X).ex fun h => (solutions sum h : ℝ) ^ 2) ≤ density J Γ * (1 + μ) :=
    free.ex_solutions_sq_le.trans (by gcongr)
  have squares : ((unif X).ex fun h => succeeds h ^ 2) ≤ density J Γ * (plantedRecovery sum).success A :=
    le_of_le_of_eq (Law.ex_mono _ fun h => pow_le_of_le_one (Law.pr_nonneg ..) (Law.pr_le_one ..) two_ne_zero)
      (free.findsSolution_unif A)
  have := calc (density J Γ * p) ^ 2
    _ ≤ ((unif X).ex fun h => solutions sum h * succeeds h) ^ 2 := by gcongr
    _ ≤ ((unif X).ex fun h => (solutions sum h : ℝ) ^ 2) * (unif X).ex fun h => succeeds h ^ 2 := Law.ex_mul_sq_le ..
    _ ≤ density J Γ * (1 + μ) * (density J Γ * (plantedRecovery sum).success A) :=
        mul_le_mul moment squares (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (mul_nonneg dense.le (by linarith))
  exact (div_le_iff₀ (by linarith)).2 (le_of_mul_le_mul_left (by linarith) (pow_pos dense 2))

end FreeSums
end

/-! ## The same in exponents, for at most `n ^ k` candidates and a group of order at least `n ^ (k - o(1))` -/

variable {X J Γ : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)] {cost : Cost} {k : ℕ}
  {δ ϑ x x' : ℝ}

theorem eventually_density_le (few : ∀ n, Fintype.card (J n) ≤ n ^ k)
    (large : ExponentAtLeast (fun n => Nat.card (Γ n)) k) (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, density (J n) (Γ n) ≤ (n : ℝ) ^ δ := by
  filter_upwards [large δ pos, eventually_gt_atTop 0] with n large pos
  refine (div_le_iff₀ (Nat.cast_pos.2 Nat.card_pos)).2 ?_
  calc (Fintype.card (J n) : ℝ) ≤ n ^ k := by exact_mod_cast few n
    _ = (n : ℝ) ^ δ * (n : ℝ) ^ (k - δ) := by
        rw [← Real.rpow_add (Nat.cast_pos.2 pos), add_sub_cancel, Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ δ * Nat.card (Γ n) := by gcongr

variable [∀ n, AddCommGroup (X n)] [∀ n, Finite (X n)] [∀ n, Written (X n)] [∀ n, Written (J n)]
  {sum : ∀ n, X n → J n → Γ n}

theorem HasSolver.recovery_of_search (h : HasSolver cost (fun n => search (sum n)) ϑ fun n => (n : ℝ) ^ (-x))
    (free : ∀ n, FreeSums (sum n)) (few : ∀ n, Fintype.card (J n) ≤ n ^ k)
    (large : ExponentAtLeast (fun n => Nat.card (Γ n)) k) (lt : x < x') :
    HasSolver cost (fun n => plantedRecovery (sum n)) ϑ fun n => (n : ℝ) ^ (-x') := by
  obtain ⟨A, cheap, solves⟩ := h
  obtain ⟨δ, small, room⟩ := _root_.exists_between (sub_pos.2 lt)
  have absorbs : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-x') ≤ (n : ℝ) ^ (-x) / (n : ℝ) ^ δ := by growth
  refine ⟨A, cheap, ?_⟩
  filter_upwards [solves, eventually_density_le few large small, absorbs, eventually_gt_atTop 0]
    with n solves sparse absorbs pos
  exact absorbs.trans ((free n).recovery_of_search sparse (by positivity) solves)

theorem HasSolver.recovery_of_plantedSearch
    (h : HasSolver cost (fun n => plantedSearch (sum n)) ϑ fun n => (n : ℝ) ^ (-x))
    (free : ∀ n, FreeSums (sum n)) (few : ∀ n, Fintype.card (J n) ≤ n ^ k)
    (large : ExponentAtLeast (fun n => Nat.card (Γ n)) k) (lt : 2 * x < x') :
    HasSolver cost (fun n => plantedRecovery (sum n)) ϑ fun n => (n : ℝ) ^ (-x') := by
  obtain ⟨A, cheap, solves⟩ := h
  obtain ⟨δ, small, room⟩ := _root_.exists_between (sub_pos.2 lt)
  have absorbs : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-x') ≤ ((n : ℝ) ^ (-x)) ^ 2 / (1 + (n : ℝ) ^ δ) := by growth
  refine ⟨A, cheap, ?_⟩
  filter_upwards [solves, eventually_density_le few large small, absorbs, eventually_gt_atTop 0]
    with n solves sparse absorbs pos
  exact absorbs.trans ((free n).recovery_of_plantedSearch sparse (by positivity) solves)

theorem HasSolver.recovery_of_uniqueSearch
    (h : HasSolver cost (fun n => uniqueSearch (sum n)) ϑ fun n => (n : ℝ) ^ (-x))
    (free : ∀ n, FreeSums (sum n)) (sparse : ∀ᶠ n in atTop, 2 * Fintype.card (J n) ≤ Nat.card (Γ n)) (lt : x < x') :
    HasSolver cost (fun n => plantedRecovery (sum n)) ϑ fun n => (n : ℝ) ^ (-x') := by
  obtain ⟨A, cheap, solves⟩ := h
  have absorbs : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ (-x') ≤ (n : ℝ) ^ (-x) := by growth
  refine ⟨A, cheap, ?_⟩
  filter_upwards [solves, sparse, absorbs, eventually_gt_atTop 0] with n solves sparse absorbs pos
  have half : density (J n) (Γ n) ≤ 1 / 2 :=
    (div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) two_pos).2 (by rw [one_mul, mul_comm]; exact_mod_cast sparse)
  exact le_trans (by linarith) ((free n).recovery_of_uniqueSearch half (by positivity) solves)

end AverageThreeSum
