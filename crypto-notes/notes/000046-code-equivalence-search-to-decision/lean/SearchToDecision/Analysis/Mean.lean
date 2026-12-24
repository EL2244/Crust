import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev

/-!
# Uniform means

Nearly every expectation in the proof is over a uniform element of a finite type. This file has the notation for such means,
and the changes of variable that are used throughout. A mean is the expectation under the law `unif`, so that one set of rules
serves for it, for probabilities and variances, and for the outputs of randomized circuits.
-/

-- When the size of a factor is left to inference, `A * B` is to be the product of `Matrix`, not that of `CStarMatrix`.
attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

noncomputable section
namespace SearchToDecision

/-- `𝔼 x : Ω, f x` is the mean of `f` over a uniform element of `Ω`. -/
scoped syntax "𝔼 " Lean.binderIdent (" : " term)? ", " term:67 : term

/-- `ℙ[x : Ω, E x]` is the probability of `E` for a uniform element of `Ω`. -/
scoped syntax "ℙ[" Lean.binderIdent (" : " term)? ", " term "]" : term

macro_rules
  | `(𝔼 $x:ident : $t, $f) => `(Law.ex (unif $t) fun $x : $t => $f)
  | `(𝔼 $x:ident, $f) => `(Law.ex (unif _) fun $x => $f)
  | `(𝔼 _ : $t, $f) => `(Law.ex (unif $t) fun _ : $t => $f)
  | `(ℙ[$x:ident : $t, $E]) => `(Law.pr (unif $t) fun $x : $t => $E)
  | `(ℙ[$x:ident, $E]) => `(Law.pr (unif _) fun $x => $E)

/-- Prints uniform means in the notation above. -/
@[scoped app_unexpander Law.ex] def printMean : Lean.PrettyPrinter.Unexpander
  | `($_ $μ fun $x:ident => $f) => do
    let `(unif $t) := μ | throw ()
    `(𝔼 $x:ident : $t, $f)
  | _ => throw ()

/-- The variance of a function of a uniform element. -/
scoped notation "Var" => Law.variance (unif _)

variable {Ω Ω' α β : Type*} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

/-- The notation `𝔼` means the same as in Mathlib. -/
theorem mean_eq_expect [Fintype Ω] (f : Ω → ℝ) : 𝔼 x, f x = Finset.univ.expect f := by
  rw [ex_unif, Fintype.expect_eq_sum_div_card]

/-! ## Changes of variable -/

theorem mean_bijective {e : Ω' → Ω} (he : e.Bijective) (f : Ω → ℝ) : 𝔼 x, f (e x) = 𝔼 x, f x :=
  ex_unif_comp (law_bijective he) f

/-- A map of a finite type to itself that can be undone preserves means. -/
theorem mean_of_leftInverse (e undo : Ω → Ω) (h : ∀ x, undo (e x) = x) (f : Ω → ℝ) : 𝔼 x, f (e x) = 𝔼 x, f x :=
  mean_bijective (Finite.injective_iff_bijective.1 (Function.LeftInverse.injective h)) f

theorem mean_add_right [AddGroup Ω] (c : Ω) (f : Ω → ℝ) : 𝔼 x : Ω, f (x + c) = 𝔼 x, f x :=
  ex_unif_comp (law_add_right c) f

theorem mean_add_left [AddGroup Ω] (c : Ω) (f : Ω → ℝ) : 𝔼 x : Ω, f (c + x) = 𝔼 x, f x :=
  ex_unif_comp (law_add_left c) f

theorem mean_sub_right [AddGroup Ω] (c : Ω) (f : Ω → ℝ) : 𝔼 x : Ω, f (x - c) = 𝔼 x, f x := by
  simpa only [sub_eq_add_neg] using mean_add_right (-c) f

theorem mean_neg [AddGroup Ω] (f : Ω → ℝ) : 𝔼 x : Ω, f (-x) = 𝔼 x, f x :=
  mean_of_leftInverse _ Neg.neg neg_neg f

theorem mean_mul_right [Group Ω] (c : Ω) (f : Ω → ℝ) : 𝔼 x : Ω, f (x * c) = 𝔼 x, f x :=
  ex_unif_comp (law_mul_right c) f

theorem mean_mul_left [Group Ω] (c : Ω) (f : Ω → ℝ) : 𝔼 x : Ω, f (c * x) = 𝔼 x, f x :=
  ex_unif_comp (law_mul_left c) f

/-- The image of a uniform element under a surjective homomorphism is uniform. -/
theorem mean_surjective [AddGroup Ω] [AddGroup Ω'] (e : Ω' → Ω) (add : ∀ x y, e (x + y) = e x + e y)
    (onto : e.Surjective) (f : Ω → ℝ) : 𝔼 x, f (e x) = 𝔼 x, f x :=
  ex_unif_comp (law_of_surjective (AddMonoidHom.mk' e add) onto) f

/-! ## Projections -/

/-- Averaging over the orbits of a group is an orthogonal projection. -/
theorem mean_sq_orbit_mean {Ω G : Type} [Finite Ω] [Nonempty Ω] [AddGroup G] [Finite G] (act : Ω → G → Ω)
    (zero : ∀ x, act x 0 = x) (add : ∀ x g h, act (act x g) h = act x (g + h)) (f : Ω → ℝ) :
    𝔼 x, (𝔼 g, f (act x g)) ^ 2 = 𝔼 x, f x * (𝔼 g, f (act x g)) := by
  have constant (x g) : 𝔼 h, f (act (act x g) h) = 𝔼 h, f (act x h) := by
    simpa only [add] using mean_add_left g fun h => f (act x h)
  have preserves (g) := mean_of_leftInverse (act · g) (act · (-g)) (fun x => by rw [add, add_neg_cancel, zero])
    fun x => f x * (𝔼 h, f (act x h))
  calc _ = 𝔼 x, 𝔼 g, f (act x g) * (𝔼 h, f (act (act x g) h)) := by simp only [constant, Law.ex_mul_const, sq]
    _ = _ := (Law.ex_comm ..).trans ((Law.ex_congr _ preserves).trans (Law.ex_const ..))

/-- In particular, so is averaging over a subgroup. -/
theorem mean_sq_shift {Ω G : Type} [AddCommGroup Ω] [Finite Ω] [AddCommGroup G] [Finite G] (shift : G → Ω)
    (additive : ∀ w w', shift (w + w') = shift w + shift w') (f : Ω → ℝ) :
    𝔼 x, (𝔼 w, f (x + shift w)) ^ 2 = 𝔼 w, 𝔼 x, f x * f (x + shift w) := by
  have zero : shift 0 = 0 := map_zero (AddMonoidHom.mk' shift additive)
  rw [mean_sq_orbit_mean (fun x w => x + shift w) (by simp [zero]) (by simp [additive, add_assoc]), Law.ex_comm (unif G)]
  simp only [Law.ex_const_mul]

/-! ## Estimates -/

/-- Two functions that differ only on a rare event have nearly the same mean. -/
theorem abs_ex_sub_le_of_eq_off (μ : Law α) {f g : α → ℝ} {bad : α → Prop} {C : ℝ} (bound : ∀ a, |f a - g a| ≤ C)
    (same : ∀ a, ¬bad a → f a = g a) : |μ.ex f - μ.ex g| ≤ C * μ.pr bad := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine μ.abs_ex_sub_le fun a => ?_
  by_cases h : bad a
  · simpa [h] using bound a
  · simp [h, same a h]

/-- The variance of an average of functions is at most the average of their variances. -/
theorem variance_ex_le (μ : Law α) (ν : Law β) (f : β → α → ℝ) :
    (μ.variance fun a => ν.ex fun b => f b a) ≤ ν.ex fun b => μ.variance (f b) := by
  simp only [Law.variance]
  rw [ν.ex_comm μ, μ.ex_comm ν fun a b => f b a]
  refine μ.ex_mono fun a => ?_
  rw [← Law.ex_sub]
  exact ν.ex_sq_le _

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by grw [abs_mul, ha, hb, mul_one]

theorem abs_sub_le_two {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 2 := (abs_sub a b).trans (by linarith)

theorem sq_le_sq_add_abs_sub {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) : a ^ 2 ≤ b ^ 2 + 2 * |a - b| := by
  have : a * (a - b) ≤ |a - b| := by grw [le_abs_self (a * _), abs_mul, ha, one_mul]
  nlinarith [sq_nonneg (a - b)]

theorem ex_sq_le_one (μ : Law α) {f : α → ℝ} (bound : ∀ a, |f a| ≤ 1) : (μ.ex fun a => f a ^ 2) ≤ 1 :=
  μ.ex_le_const fun a => (sq_le_one_iff_abs_le_one _).2 (bound a)

theorem variance_le_one (μ : Law α) {f : α → ℝ} (bound : ∀ a, |f a| ≤ 1) : μ.variance f ≤ 1 :=
  μ.ex_sub_ex_sq_le bound

end SearchToDecision
