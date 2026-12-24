import SecretSBoxes.LowDegree.ExponentialMoments
import Shared.LinearAlgebra.Estimates

/-!
# Talagrand's inequality

Let `Z` be the largest of many sums, each of independent terms with mean zero and size at most one. If each sum has
variance at most `v`, then `E exp Z ≤ exp (6 E Z + 2 v)`, however many sums and terms there are.

The paper cites the sharp form of Klein and Rio. We can afford the factor 6, and with it the proof is a short induction.
The point is to add an arbitrary offset `b j` to sum number `j`. Then, while we look at one variable, the offsets can
stand for all the others.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Real

variable {α ι J : Type} [Finite J] [Nonempty J] (μ : Law α)

/-- What a term `h` on the left side of the inequality becomes on the right. -/
def inflate (h : α → ℝ) (x : α) : ℝ := 6 * h x + 2 * μ.ex fun y => h y ^ 2

/-- The case of one variable. Compare the maximum with the candidate `j₀` that has the largest offset. The left side is
governed by the variance of that candidate and by the mean gain of the maximum over it, and the right side covers
both. -/
theorem talagrand_one (b : J → ℝ) {h : J → α → ℝ} (bounded : ∀ j x, |h j x| ≤ 1) (centered : ∀ j, μ.ex (h j) = 0) :
    (μ.ex fun x => exp (⨆ j, b j + h j x)) ≤ exp (μ.ex fun x => ⨆ j, b j + inflate μ (h j) x) := by
  obtain ⟨j₀, largest⟩ := Finite.exists_max b
  choose best attains using fun x => exists_eq_ciSup_of_finite (f := fun j => b j + h j x)
  let gain (x : α) : ℝ := b (best x) + h (best x) x - (b j₀ + h j₀ x)
  have gain_nonneg (x : α) : 0 ≤ gain x :=
    sub_nonneg.2 ((Finite.le_ciSup (fun j => b j + h j x) j₀).trans (attains x).ge)
  have left (x : α) : exp ((⨆ j, b j + h j x) - b j₀) ≤ 1 + h j₀ x + (h j₀ x ^ 2 + 3 * gain x) := by
    have small : h j₀ x + gain x ≤ 1 := by
      simp only [gain]
      linarith [largest (best x), (abs_le.1 (bounded (best x) x)).2]
    rw [← attains x, show b (best x) + h (best x) x - b j₀ = h j₀ x + gain x by simp only [gain]; ring]
    refine (exp_le_one_add_add_sq small).trans ?_
    nlinarith [gain_nonneg x, (abs_le.1 (bounded j₀ x)).2]
  have right (x : α) :
      b j₀ + 6 * h j₀ x + ((μ.ex fun y => h j₀ y ^ 2) + 3 * gain x) ≤ ⨆ j, b j + inflate μ (h j) x := by
    -- The maximum is at least the average of two candidates.
    have first := Finite.le_ciSup (fun j => b j + inflate μ (h j) x) j₀
    have second := Finite.le_ciSup (fun j => b j + inflate μ (h j) x) (best x)
    simp only [inflate, gain] at first second ⊢
    linarith [largest (best x), μ.ex_nonneg (fun y => h (best x) y ^ 2) fun _ => sq_nonneg _]
  replace left := μ.ex_mono left
  replace right := μ.ex_mono right
  simp only [exp_sub, μ.ex_div_const, μ.ex_add, μ.ex_const, μ.ex_const_mul, centered, mul_zero, add_zero] at left right
  calc (μ.ex fun x => exp (⨆ j, b j + h j x))
      ≤ exp (b j₀ + ((μ.ex fun y => h j₀ y ^ 2) + 3 * μ.ex gain)) := by
        rw [exp_add, ← div_le_iff₀' (exp_pos _)]
        exact left.trans (add_comm (1 : ℝ) _ ▸ add_one_le_exp _)
    _ ≤ _ := exp_le_exp.2 right

variable [Fintype ι]

omit [Finite J] [Nonempty J] in
/-- Draw the variable `i` first, and count its terms as part of the offsets. -/
theorem ex_sum_insert [DecidableEq ι] {i : ι} {s : Finset ι} (new : i ∉ s) (Φ : (J → ℝ) → ℝ) (b : J → ℝ)
    (h : J → ι → α → ℝ) :
    ((μ.iid ι).ex fun x => Φ fun j => b j + ∑ k ∈ insert i s, h j k (x k)) =
      μ.ex fun a => (μ.iid ι).ex fun x => Φ fun j => b j + h j i a + ∑ k ∈ s, h j k (x k) := by
  rw [Law.ex_pi_update _ i, Law.ex_comm]
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun x => congrArg Φ (funext fun j => ?_)
  rw [Finset.sum_insert new, Function.update_self, add_assoc,
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk new)]]

variable {h : J → ι → α → ℝ} (bounded : ∀ j i x, |h j i x| ≤ 1) (centered : ∀ j i, μ.ex (h j i) = 0)
include bounded centered

/-- The inequality with offsets, by induction on the set of variables. -/
theorem talagrand_offsets (s : Finset ι) (b : J → ℝ) :
    ((μ.iid ι).ex fun x => exp (⨆ j, b j + ∑ i ∈ s, h j i (x i))) ≤
      exp ((μ.iid ι).ex fun x => ⨆ j, b j + ∑ i ∈ s, inflate μ (h j i) (x i)) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp only [Finset.sum_empty, Law.ex_const, le_refl]
  | insert i s new others =>
    rw [ex_sum_insert μ new (fun f => exp (⨆ j, f j)),
      ex_sum_insert μ new (fun f => ⨆ j, f j) b fun j i => inflate μ (h j i)]
    refine (μ.ex_mono fun a => others fun j => b j + h j i a).trans ?_
    rw [μ.ex_comm]
    refine ex_exp_ex_le _ fun x => ?_
    simp only [add_right_comm _ _ (∑ k ∈ s, _)]
    exact talagrand_one μ _ (bounded · i) (centered · i)

/-- **Talagrand's inequality**, up to constant factors. -/
theorem talagrand {v : ℝ} (variance : ∀ j, (∑ i, μ.ex fun a => h j i a ^ 2) ≤ v) :
    ((μ.iid ι).ex fun x => exp (⨆ j, ∑ i, h j i (x i))) ≤
      exp (6 * ((μ.iid ι).ex fun x => ⨆ j, ∑ i, h j i (x i)) + 2 * v) := by
  have offsets := talagrand_offsets μ bounded centered Finset.univ fun _ => 0
  simp only [zero_add, inflate, Finset.sum_add_distrib, ← Finset.mul_sum] at offsets
  refine offsets.trans (exp_le_exp.2 ?_)
  rw [← Law.ex_const_mul, ← (μ.iid ι).ex_const (2 * v), ← Law.ex_add]
  refine Law.ex_mono _ fun x => ciSup_le fun j => ?_
  linarith [variance j, Finite.le_ciSup (fun j => ∑ i, h j i (x i)) j]

end SecretSBoxes.LowDegree
