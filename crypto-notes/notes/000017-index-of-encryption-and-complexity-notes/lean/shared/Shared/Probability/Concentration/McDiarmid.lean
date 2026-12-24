import Shared.Probability.Concentration.Hoeffding

/-! # McDiarmid's inequality of bounded differences -/

noncomputable section

open Real Finset Function

namespace Law

variable {α β ι : Type*} {A : ι → Type*} {t : ℝ}

/-- In a two-step experiment, the variance proxies of the steps add. -/
protected theorem SubGaussian.bind {μ : Law α} {f : α → Law β} {Z : β → ℝ} {v w : ℝ}
    (outer : μ.SubGaussian (fun a => (f a).ex Z) v) (inner : ∀ a ∈ μ.support, (f a).SubGaussian Z w) :
    (μ.bind f).SubGaussian Z (v + w) := fun l =>
  calc ((μ.bind f).ex fun b => exp (l * (Z b - (μ.bind f).ex Z)))
      = μ.ex fun a => exp (l * ((f a).ex Z - (μ.bind f).ex Z)) * (f a).ex fun b => exp (l * (Z b - (f a).ex Z)) :=
        μ.ex_congr fun a => by
          rw [← ex_const_mul]
          exact ex_congr _ fun b => by rw [← exp_add]; exact congrArg exp (by ring)
    _ ≤ μ.ex fun a => exp (l * ((f a).ex Z - (μ.bind f).ex Z)) * exp (w * l ^ 2 / 2) :=
        μ.ex_mono_support fun a ha => mul_le_mul_of_nonneg_left (inner a ha l) (exp_pos _).le
    _ ≤ exp (v * l ^ 2 / 2) * exp (w * l ^ 2 / 2) :=
        (ex_mul_const _ _ _).trans_le (mul_le_mul_of_nonneg_right (outer l) (exp_pos _).le)
    _ = _ := by rw [← exp_add, add_mul, add_div]

variable [Fintype ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) {c : ι → ℝ}

/-- A function that changes by at most `c i` when coordinate `i` changes is sub-Gaussian. -/
theorem subGaussian_of_bounded_differences (h : ∀ i x a, |f (update x i a) - f x| ≤ c i) :
    (pi μ).SubGaussian f ((∑ i, c i ^ 2) / 4) := by
  suffices ∀ S : Finset ι, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) → (pi μ).SubGaussian f ((∑ i ∈ S, c i ^ 2) / 4) from
    this univ fun x y e => congrArg f (funext fun i => e i (mem_univ i))
  intro S
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro const
    simpa using subGaussian_of_sub_le (μ := pi μ) (X := f) (c := 0) fun x _ y _ => sub_nonpos.2 (const x y (by simp)).le
  | insert i S hi ih =>
    intro dep
    have outer := ih (fun x => (μ i).ex fun a => f (update x i a)) (fun j x b => (μ i).abs_ex_sub_le_const fun a => by
      by_cases e : j = i
      · subst e
        rw [update_idem, sub_self, abs_zero]
        exact (abs_nonneg _).trans (h j x a)
      · rw [update_comm e]
        exact h j _ b) fun x y e => ex_congr _ fun a => dep _ _ fun j hj => by
      by_cases ji : j = i
      · subst ji
        simp
      · simp only [update_of_ne ji, e j ((mem_insert.1 hj).resolve_left ji)]
    have both := SubGaussian.bind (f := fun x => (μ i).map (update x i)) (Z := f) outer fun x _ =>
      subGaussian_of_sub_le (μ := μ i) (X := fun a => f (update x i a)) (c := c i) fun a _ b _ => by
        simpa only [update_idem] using (abs_le.1 (h i (update x i b) a)).2
    rwa [pi_resample_one, ← add_div, add_comm, ← sum_insert (f := fun i => c i ^ 2) hi] at both

/-- **McDiarmid's inequality**, upper tail. -/
theorem mcdiarmid_upper (h : ∀ i x a, |f (update x i a) - f x| ≤ c i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => (pi μ).ex f + t ≤ f x) ≤ exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  simpa only [hoeffding_exponent] using (subGaussian_of_bounded_differences μ f h).upper ht
/-- **McDiarmid's inequality**, lower tail. -/
theorem mcdiarmid_lower (h : ∀ i x a, |f (update x i a) - f x| ≤ c i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => f x ≤ (pi μ).ex f - t) ≤ exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  simpa only [hoeffding_exponent] using (subGaussian_of_bounded_differences μ f h).lower ht
/-- **McDiarmid's inequality**, both tails. -/
theorem mcdiarmid_abs (h : ∀ i x a, |f (update x i a) - f x| ≤ c i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => t ≤ |f x - (pi μ).ex f|) ≤ 2 * exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  simpa only [hoeffding_exponent] using (subGaussian_of_bounded_differences μ f h).abs ht

end Law
