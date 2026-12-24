import Shared.Quantum.Queries.Hybrid
import Shared.Probability.Basic

/-! # The hybrid argument on average, and the optimality of Grover's search

The sample `ω` chooses everything classical: the oracles, the set on which they differ, the winning outputs, and the input
of the algorithm, which is why the algorithm is `A ω`. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
variable {Ω : Type*} {Q Out X Y : Type} [Fintype Q] [DecidableEq Q]

/-! ## Averaging square roots -/

/-- If `f` and `g` differ by at most `c √w` at each point, then their means differ by at most `c √(E w)`. -/
theorem abs_ex_sub_le_mul_sqrt (μ : Law Ω) {f g w : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ ω, 0 ≤ w ω)
    (h : ∀ ω, |f ω - g ω| ≤ c * √(w ω)) : |μ.ex f - μ.ex g| ≤ c * √(μ.ex w) := by
  refine (μ.abs_ex_sub_le h).trans ?_
  rw [μ.ex_const_mul]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.abs_le_sqrt ?_)) hc
  exact (μ.ex_sq_le _).trans (μ.ex_congr fun ω => Real.sq_sqrt (hw ω)).le

/-- The same for the square roots of `f` and `g`, by Minkowski's inequality. -/
theorem abs_sqrt_ex_sub_le_mul_sqrt (μ : Law Ω) {f g w : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ ω, 0 ≤ f ω)
    (hg : ∀ ω, 0 ≤ g ω) (hw : ∀ ω, 0 ≤ w ω) (h : ∀ ω, |√(f ω) - √(g ω)| ≤ c * √(w ω)) :
    |√(μ.ex f) - √(μ.ex g)| ≤ c * √(μ.ex w) := by
  have cross : (μ.ex fun ω => √(f ω) * √(g ω)) ≤ √(μ.ex f) * √(μ.ex g) := by
    rw [← Real.sqrt_mul (μ.ex_nonneg f hf)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    simpa only [Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] using μ.ex_mul_sq_le (fun ω => √(f ω)) fun ω => √(g ω)
  have mean : (μ.ex fun ω => f ω + g ω - 2 * (√(f ω) * √(g ω))) ≤ μ.ex fun ω => c ^ 2 * w ω := μ.ex_mono fun ω => by
    have := pow_le_pow_left₀ (abs_nonneg _) (h ω) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (hw ω)] at this
    linarith [Real.sq_sqrt (hf ω), Real.sq_sqrt (hg ω)]
  rw [μ.ex_sub, μ.ex_add, μ.ex_const_mul, μ.ex_const_mul] at mean
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.abs_le_sqrt (by linarith [Real.sq_sqrt (μ.ex_nonneg f hf), Real.sq_sqrt (μ.ex_nonneg g hg)])

/-! ## The hybrid argument on average -/

section Average
variable (μ : Law Ω) (A : Ω → QueryAlgorithm Q Out) {q : ℕ} (hq : ∀ ω, (A ω).queries ≤ q) {O O' : Ω → Op Q}
  {S : Ω → Q → Prop} (hO : ∀ ω, IsUnitary (O ω)) (hO' : ∀ ω, IsUnitary (O' ω)) (h : ∀ ω, AgreeOff (O ω) (O' ω) (S ω))
  (E : Ω → Out → Prop)
include hq hO hO' h

theorem abs_ex_prob_sub_le :
    |(μ.ex fun ω => (A ω).prob (O ω) (E ω)) - μ.ex fun ω => (A ω).prob (O' ω) (E ω)| ≤
      2 * √(q * μ.ex fun ω => (A ω).queryWeight (O ω) (S ω)) := by
  have hw ω := (A ω).queryWeight_nonneg (O ω) (S ω)
  rw [← μ.ex_const_mul]
  refine abs_ex_sub_le_mul_sqrt μ zero_le_two (fun ω => mul_nonneg q.cast_nonneg (hw ω)) fun ω => ?_
  refine ((A ω).abs_prob_sub_le (hO ω) (hO' ω) (h ω) _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hq ω)) (hw ω))

theorem abs_sqrt_ex_prob_sub_le :
    |√(μ.ex fun ω => (A ω).prob (O ω) (E ω)) - √(μ.ex fun ω => (A ω).prob (O' ω) (E ω))| ≤
      2 * √(q * μ.ex fun ω => (A ω).queryWeight (O ω) (S ω)) := by
  have hw ω := (A ω).queryWeight_nonneg (O ω) (S ω)
  rw [← μ.ex_const_mul]
  refine abs_sqrt_ex_sub_le_mul_sqrt μ zero_le_two (fun ω => (A ω).prob_nonneg _ _) (fun ω => (A ω).prob_nonneg _ _)
    (fun ω => mul_nonneg q.cast_nonneg (hw ω)) fun ω => ?_
  refine ((A ω).abs_sqrt_prob_sub_le (hO ω) (hO' ω) (h ω) _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hq ω)) (hw ω))

end Average

/-! ## Changing the oracle on a hidden set

Now the algorithm and the first oracle are fixed, and each query lies in the random set with probability at most `ε`. -/

namespace QueryAlgorithm
variable (A : QueryAlgorithm Q Out) (μ : Law Ω) {S : Ω → Q → Prop} {ε : ℝ} {O : Op Q} {O' : Ω → Op Q}

/-- A fixed state has little weight on a random set that contains no point often. -/
theorem _root_.Shared.Quantum.IsState.ex_outcomeProb_le {ι : Type} [Fintype ι] {ψ : Ket ι} (hψ : IsState ψ) (μ : Law Ω)
    {E : Ω → ι → Prop} (hε : ∀ i, μ.pr (E · i) ≤ ε) : (μ.ex fun ω => outcomeProb ψ (E ω)) ≤ ε := by
  classical
  calc (μ.ex fun ω => outcomeProb ψ (E ω)) = ∑ i, μ.pr (E · i) * ‖ψ i‖ ^ 2 := by
        simp only [outcomeProb_eq, μ.ex_sum, μ.pr_eq, ← μ.ex_mul_const, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ i, ε * ‖ψ i‖ ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hε i) (sq_nonneg _)
    _ = ε := by rw [← mul_sum, ← normSq, hψ.normSq_eq, mul_one]

theorem ex_queryWeight_le (hO : IsUnitary O) (hε : ∀ q, μ.pr (S · q) ≤ ε) :
    (μ.ex fun ω => A.queryWeight O (S ω)) ≤ A.queries * ε := by
  simp only [queryWeight, μ.ex_sum]
  exact (sum_le_sum fun t _ => (A.state_isState hO t).ex_outcomeProb_le μ fun z => hε z.1).trans (by simp)

/-- With an oracle that says nothing about the winning outputs, an algorithm can only guess. -/
theorem ex_prob_le_of_fixed (hO : IsUnitary O) {E : Ω → Out → Prop} (hε : ∀ o, μ.pr (E · o) ≤ ε) :
    (μ.ex fun ω => A.prob O (E ω)) ≤ ε := (A.state_isState hO _).ex_outcomeProb_le μ fun _ => hε _

theorem sqrt_ex_queryWeight_le (hO : IsUnitary O) (hε : ∀ q, μ.pr (S · q) ≤ ε) :
    2 * √(A.queries * μ.ex fun ω => A.queryWeight O (S ω)) ≤ 2 * A.queries * √ε := by
  have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (A.ex_queryWeight_le μ hO hε) A.queries.cast_nonneg)
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)] at this
  linarith

section Hidden
variable (hO : IsUnitary O) (hO' : ∀ ω, IsUnitary (O' ω)) (h : ∀ ω, AgreeOff O (O' ω) (S ω)) (hε : ∀ q, μ.pr (S · q) ≤ ε)
include hO hO' h hε

/-- The mean squared distance between the two runs is at most 4q²ε. -/
theorem ex_normSq_state_sub_le {t : ℕ} (ht : t ≤ A.queries) :
    (μ.ex fun ω => normSq (A.state O t - A.state (O' ω) t)) ≤ 4 * A.queries ^ 2 * ε := by
  refine (μ.ex_mono fun ω => A.normSq_state_sub_le hO (hO' ω) (h ω) ht).trans ?_
  rw [μ.ex_const_mul]
  exact (mul_le_mul_of_nonneg_left (A.ex_queryWeight_le μ hO hε) (by positivity)).trans_eq (by ring)

/-- The change is noticed with advantage at most 2q√ε. -/
theorem abs_ex_prob_sub_le_of_hidden (E : Ω → Out → Prop) :
    |(μ.ex fun ω => A.prob O (E ω)) - μ.ex fun ω => A.prob (O' ω) (E ω)| ≤ 2 * A.queries * √ε :=
  (abs_ex_prob_sub_le μ (fun _ => A) (fun _ => le_rfl) (fun _ => hO) hO' h E).trans (A.sqrt_ex_queryWeight_le μ hO hε)

theorem abs_sqrt_ex_prob_sub_le_of_hidden (E : Ω → Out → Prop) :
    |√(μ.ex fun ω => A.prob O (E ω)) - √(μ.ex fun ω => A.prob (O' ω) (E ω))| ≤ 2 * A.queries * √ε :=
  (abs_sqrt_ex_prob_sub_le μ (fun _ => A) (fun _ => le_rfl) (fun _ => hO) hO' h E).trans (A.sqrt_ex_queryWeight_le μ hO hε)

/-- **The lower bound for search.** If no fixed output wins with probability above `δ`, then the algorithm wins with
probability at most (√δ + 2q√ε)². -/
theorem ex_prob_le_of_hidden {E : Ω → Out → Prop} {δ : ℝ} (hδ : ∀ o, μ.pr (E · o) ≤ δ) :
    (μ.ex fun ω => A.prob (O' ω) (E ω)) ≤ (√δ + 2 * A.queries * √ε) ^ 2 := by
  have guess := Real.sqrt_le_sqrt (A.ex_prob_le_of_fixed μ hO hδ)
  have near := (abs_le.1 (A.abs_sqrt_ex_prob_sub_le_of_hidden μ hO hO' h hε E)).1
  rw [← Real.sq_sqrt (μ.ex_nonneg _ fun ω => A.prob_nonneg (O' ω) (E ω))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

end Hidden

/-! ## Searching a table -/

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- A random table equals the known table `H₀` outside its marked points, and each point is marked with probability at most
`ε`. Then `q` queries find a marked point with probability at most (2q + 1)²ε. -/
theorem search_le (A : QueryAlgorithm (X × Y) X) (μ : Law Ω) {H₀ : X → Y} {H : Ω → X → Y} {marked : Ω → X → Prop}
    (h : ∀ ω x, ¬marked ω x → H₀ x = H ω x) (hε : ∀ x, μ.pr (marked · x) ≤ ε) :
    (μ.ex fun ω => A.prob (standardOracle (H ω)) (marked ω)) ≤ (2 * A.queries + 1) ^ 2 * ε := by
  obtain ⟨z⟩ := A.start_isState.nonempty
  have hsq := Real.sq_sqrt ((μ.pr_nonneg _).trans (hε z.1.1))
  refine (A.ex_prob_le_of_hidden μ (isUnitary_standardOracle H₀) (fun ω => isUnitary_standardOracle (H ω))
    (fun ω => agreeOff_standardOracle (h ω)) (fun q => hε q.1) hε).trans_eq ?_
  linear_combination (2 * (A.queries : ℝ) + 1) ^ 2 * hsq

/-- Search does not parallelize (Zalka): `d` rounds of `p` queries succeed with probability at most (2d√p + 1)²ε. -/
theorem parallel_search_le {p : ℕ} (A : QueryAlgorithm (Fin p → X × Y) X) (μ : Law Ω) {H₀ : X → Y} {H : Ω → X → Y}
    {marked : Ω → X → Prop} (h : ∀ ω x, ¬marked ω x → H₀ x = H ω x) (hε : ∀ x, μ.pr (marked · x) ≤ ε) :
    (μ.ex fun ω => A.prob (parallel p (standardOracle (H ω))) (marked ω)) ≤ (2 * A.queries * √p + 1) ^ 2 * ε := by
  obtain ⟨z⟩ := A.start_isState.nonempty
  have hsq := Real.sq_sqrt ((μ.pr_nonneg _).trans (hε (A.output z)))
  have union (q : Fin p → X × Y) : (μ.pr fun ω => ∃ j, marked ω (q j).1) ≤ p * ε := by
    simpa using μ.pr_exists_le_card_mul_const (E := fun j ω => marked ω (q j).1) fun j => hε _
  refine (A.ex_prob_le_of_hidden μ ((isUnitary_standardOracle H₀).parallel p)
    (fun ω => (isUnitary_standardOracle (H ω)).parallel p) (fun ω => (agreeOff_standardOracle (h ω)).parallel p)
    union hε).trans_eq ?_
  rw [Real.sqrt_mul p.cast_nonneg]
  linear_combination (2 * (A.queries : ℝ) * √p + 1) ^ 2 * hsq

/-- Grover's search for one uniformly placed marked point is optimal. -/
theorem search_point_le [Nonempty X] (A : QueryAlgorithm (X × Y) X) (H₀ : X → Y) (y : X → Y) :
    ((unif X).ex fun x => A.prob (standardOracle (Function.update H₀ x (y x))) (· = x)) ≤
      (2 * A.queries + 1) ^ 2 / Fintype.card X := by
  rw [div_eq_mul_one_div]
  exact A.search_le (unif X) (H₀ := H₀) (fun x z hz => (Function.update_of_ne hz _ _).symm) fun x =>
    (((unif X).pr_congr fun _ => eq_comm).trans (pr_unif_eq x)).le

end QueryAlgorithm

end Shared.Quantum
