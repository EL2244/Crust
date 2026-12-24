import Shared.Probability.Concentration.Binomial
import Shared.LinearAlgebra.Estimates

/-!
# Random samples, and what they cost

A sample keeps each element of a set `A` with probability `p`. The set `A` may be chosen with hindsight, so a bound that
holds for every fixed set holds for the sample only at a cost. The paper measures the cost by a relative entropy. We get
the same, with a slightly better constant, from a union bound in which a set `S` has the weight `(p e⁻ˡ) ^ |S|`.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Finset Real

variable {X Ω : Type} [Fintype X] [DecidableEq X] {p p' : ℝ} {A S : Finset X}

/-- The random subset of `A` that contains each element independently with probability `p`. -/
def sample (p : ℝ) (A : Finset X) : Law (Finset X) := (randomSubset X p).map (A ∩ ·)

theorem subset_of_mem_support (h : S ∈ (sample p A).support) : S ⊆ A := by
  obtain ⟨T, -, rfl⟩ := Law.mem_support_map.1 h
  exact inter_subset_left

theorem pr_subset_sample (h0 : 0 ≤ p) (h1 : p ≤ 1) (sub : S ⊆ A) : (sample p A).pr (S ⊆ ·) = p ^ #S := by
  simpa only [sample, Law.pr_map, subset_inter_iff, sub, true_and] using pr_randomSubset_superset h0 h1 S

theorem pr_mem_sample (h0 : 0 ≤ p) (h1 : p ≤ 1) {x : X} (hx : x ∈ A) : (sample p A).pr (x ∈ ·) = p := by
  simpa using pr_subset_sample h0 h1 (singleton_subset_iff.2 hx)

theorem mass_sample_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset X) : (sample p A).mass S ≤ p ^ #S := by
  by_cases h : S ∈ (sample p A).support
  · exact (Law.mass_le_pr _ (E := (S ⊆ ·)) Subset.rfl).trans_eq (pr_subset_sample h0 h1 (subset_of_mem_support h))
  · rw [Law.mass_eq_zero h]
    positivity

/-- Sampling thins every count by the factor `p`. -/
theorem ex_count_sample (h0 : 0 ≤ p) (h1 : p ≤ 1) {I : Type} (s : Finset I) (f : I → X) (P : I → Prop) [DecidablePred P] :
    ((sample p A).ex fun S => #{i ∈ s | f i ∈ S ∧ P i}) = p * #{i ∈ s | f i ∈ A ∧ P i} := by
  rw [Law.ex_card_filter _ s fun i (S : Finset X) => f i ∈ S ∧ P i, ← sum_boole, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simpa [h.2] using pr_mem_sample h0 h1 h.1
  · rw [mul_zero, Law.pr_eq_zero_iff]
    exact fun S hS hi => h ⟨subset_of_mem_support hS hi.1, hi.2⟩

theorem ex_card_sample (h0 : 0 ≤ p) (h1 : p ≤ 1) : ((sample p A).ex fun S => #S) = p * #A := by
  simpa using ex_count_sample (A := A) h0 h1 univ id fun _ => True

/-- The exponential moment of a count, on the event that a given element is sampled. -/
theorem ex_exp_count_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {x : X} (hx : x ∈ A) {t : ℝ} (ht : 0 ≤ t) (P : X → Prop)
    [DecidablePred P] :
    ((sample p A).ex fun S => if x ∈ S then exp (t * #{y ∈ S | P y}) else 0) ≤
      p * exp (t + p * (exp t - 1) * #{y ∈ A | P y}) := by
  let f (y : X) (b : Bool) : ℝ := if b then exp (if P y then t else 0) else if y = x then 0 else 1
  have one_le := one_le_exp ht
  have factor (b : X → Bool) : (if x ∈ ({x ∈ A | b x = true} : Finset X) then exp (t * #{y ∈ {x ∈ A | b x = true} | P y})
      else 0) = ∏ y ∈ A, f y (b y) := by
    by_cases hb : b x = true
    · rw [ite_eq_left (mem_filter.2 ⟨hx, hb⟩), filter_filter, ← sum_boole, mul_sum, exp_sum]
      refine prod_congr rfl fun y _ => ?_
      by_cases hy : b y = true
      · simp [f, hy]
      · simp [f, hy, show y ≠ x from fun eq => hy (eq ▸ hb)]
    · rw [ite_eq_right (by simp [hb]), prod_eq_zero hx (by simp [f, hb])]
  have each (y : X) :
      (coin p).ex (f y) ≤ (if y = x then p * exp t else 1) * exp (p * (exp t - 1) * if P y then 1 else 0) := by
    have grow := add_one_le_exp (p * (exp t - 1))
    have pos := mul_nonneg h0 (sub_nonneg.2 one_le)
    rw [ex_coin h0 h1]
    by_cases hy : y = x <;> by_cases hP : P y <;>
      simp only [f, ite_eq_left, eq_true_intro, hP, ite_true, ite_false, Bool.false_eq_true, mul_zero, exp_zero, mul_one] <;>
      simp only [hy, ite_true, ite_false] <;> nlinarith
  simp only [sample, randomSubset, Law.ex_map, inter_filter, inter_univ]
  rw [Law.ex_congr _ factor, Law.ex_pi_prod_finset _ A f]
  refine (prod_le_prod₀ (fun y _ => Law.ex_nonneg _ _ fun b => ?_) fun y _ => each y).trans_eq ?_
  · simp only [f]
    split_ifs <;> positivity
  · rw [prod_mul_distrib, prod_ite_eq', ite_eq_left hx, ← exp_sum, ← mul_sum, sum_boole, exp_add, mul_assoc]

/-- What it costs to name a sample of a set of size `a`, at `l` for each element. The best `l` is `log (N / a)`. -/
def cost (N p l a : ℝ) : ℝ := p * (l * a + N * exp (-l))

/-- If `e ^ g` has mean at most 1 for every fixed set, then so has `e ^ (g - cost)` for a sample of a set that is chosen
with hindsight. -/
theorem ex_exp_sample_le_one (μ : Law Ω) (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : ℝ) (A : Ω → Finset X) (g : Ω → Finset X → ℝ)
    (fixed : ∀ S, (μ.ex fun ω => exp (g ω S)) ≤ 1) :
    (μ.ex fun ω => exp ((sample p (A ω)).ex (g ω) - cost (Fintype.card X) p l #(A ω))) ≤ 1 := by
  set c := Fintype.card X * (p * exp (-l)) with hc
  have each (ω : Ω) : exp ((sample p (A ω)).ex (g ω) - cost (Fintype.card X) p l #(A ω)) ≤
      ∑ S : Finset X, exp (-c) * (p * exp (-l)) ^ #S * exp (g ω S) := by
    set m := (sample p (A ω)).ex (g ω) - cost (Fintype.card X) p l #(A ω) with hm
    calc exp m = (sample p (A ω)).ex fun S => exp m * (g ω S - l * #S - c - m + 1) := by
          simp only [Law.ex_const_mul, Law.ex_add, Law.ex_sub, Law.ex_const, ex_card_sample h0 h1]
          refine (mul_one _).symm.trans (congrArg _ ?_)
          rw [hm, hc, cost]
          ring
      _ ≤ (sample p (A ω)).ex fun S => exp m * exp (g ω S - l * #S - c - m) :=
          Law.ex_mono _ fun S => mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
      _ ≤ _ := by
          rw [Law.ex_eq_sum_mass]
          refine sum_le_sum fun S _ => (mul_le_mul_of_nonneg_right (mass_sample_le h0 h1 S) (by positivity)).trans_eq ?_
          rw [← exp_add, show m + (g ω S - l * #S - c - m) = -c + #S * -l + g ω S by ring, exp_add, exp_add, exp_nat_mul]
          ring
  have total : ∑ S : Finset X, (p * exp (-l)) ^ #S ≤ exp c := by
    have := Fintype.sum_pow_mul_eq_add_pow X (p * exp (-l)) 1
    simp only [one_pow, mul_one] at this
    rw [this, add_comm]
    exact one_add_pow_le_exp_mul (le_trans (by norm_num) (mul_nonneg h0 (exp_pos _).le)) _
  calc _ ≤ ∑ S : Finset X, exp (-c) * (p * exp (-l)) ^ #S := by
        refine (μ.ex_mono each).trans ?_
        rw [Law.ex_sum]
        exact sum_le_sum fun S _ => (μ.ex_const_mul _ _).trans_le (mul_le_of_le_one_right (by positivity) (fixed S))
    _ ≤ exp (-c) * exp c := by rw [← mul_sum]; gcongr
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

end OneKey.ThreeRounds
