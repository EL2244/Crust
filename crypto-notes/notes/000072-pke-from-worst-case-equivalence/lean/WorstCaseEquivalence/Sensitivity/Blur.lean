import Shared.Probability.Basic

/-!
# Blurring a function on a grid

The paper blurs with a Gaussian, and reads derivatives off the Gaussian's density. Here the noise is a sum of points that are
uniform in a cube. The derivative of a mean over a cube is the difference between the means over two opposite faces, so it
too can be estimated by sampling, and everything stays finite.
-/

noncomputable section
namespace WorstCaseEquivalence.Grid
open Function

variable {ι : Type} [Fintype ι]

/-! ## Noise -/

/-- A uniform integer from `0` to `w`. -/
def upTo (w : ℕ) : Law ℤ := law fun s : Fin (w + 1) => (s.val : ℤ)

theorem ex_upTo (w : ℕ) (φ : ℤ → ℝ) : (upTo w).ex φ = (∑ s ∈ Finset.range (w + 1), φ s) / (w + 1) := by
  rw [upTo, ex_law, ex_unif, Fin.sum_univ_eq_sum_range fun s => φ s]
  simp

variable (ι) in
/-- A uniform point of the cube of width `w`. -/
def cube (w : ℕ) : Law (ι → ℤ) := (upTo w).iid ι

variable (ι) in
/-- The sum of `k` independent points of that cube. -/
def noise (w k : ℕ) : Law (ι → ℤ) := ((cube ι w).iid (Fin k)).map fun z p => ∑ i, z i p

theorem abs_le_of_mem_noise {w k : ℕ} {z : ι → ℤ} (h : z ∈ (noise ι w k).support) (p : ι) : |z p| ≤ k * w := by
  obtain ⟨z, hz, rfl⟩ := Law.mem_support_map.1 h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (w : ℤ) fun i _ => ?_).trans (by simp))
  obtain ⟨s, hs⟩ := mem_support_law.1 (Law.mem_support_pi.1 (Law.mem_support_pi.1 hz i) p)
  exact abs_le.2 (by omega)

/-- The mean of `f` over the cube at `x`. -/
def blur (w : ℕ) (f : (ι → ℤ) → ℝ) (x : ι → ℤ) : ℝ := (cube ι w).ex fun z => f (x + z)

variable {w : ℕ} {f : (ι → ℤ) → ℝ} {ω ℓ : ℝ}

theorem iterate_blur (k : ℕ) (x : ι → ℤ) : (blur w)^[k] f x = (noise ι w k).ex fun z => f (x + z) := by
  induction k generalizing x with
  | zero => simp [noise, ← Pi.zero_def]
  | succ k ih =>
    rw [iterate_succ_apply', blur, noise, Law.iid, Law.pi_finCons]
    simp only [ih, noise, Law.ex_map, Law.ex_bind, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]
    rfl

theorem abs_iterate_blur_sub_le (h : ∀ x y, |f x - f y| ≤ ω) (k : ℕ) (x y : ι → ℤ) :
    |(blur w)^[k] f x - (blur w)^[k] f y| ≤ ω := by
  rw [iterate_blur, iterate_blur]
  exact Law.abs_ex_sub_le_const _ fun _ => h _ _

theorem periodic_iterate_blur {t : ι → ℤ} (h : Periodic f t) (k : ℕ) : Periodic ((blur w)^[k] f) t := fun x => by
  simp only [iterate_blur, add_right_comm x t, h _]

/-! ## Steps on the grid -/

/-- The number of steps in a displacement. -/
def steps (y : ι → ℤ) : ℝ := ∑ p, |(y p : ℝ)|

theorem steps_nonneg (y : ι → ℤ) : 0 ≤ steps y := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem steps_add_le (y y' : ι → ℤ) : steps (y + y') ≤ steps y + steps y' := by
  rw [steps, steps, steps, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by simpa using abs_add_le (y p : ℝ) (y' p)

variable [DecidableEq ι]

theorem steps_single (p : ι) (s : ℤ) : steps (Pi.single p s) = |(s : ℝ)| :=
  (Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun q _ h => by simp [h]).trans (by simp)

/-- Every displacement is put together from its steps. -/
theorem steps_induction {P : (ι → ℤ) → ℝ → Prop} (zero : P 0 0) (forward : ∀ p, P (Pi.single p 1) 1)
    (back : ∀ p, P (Pi.single p (-1)) 1) (add : ∀ y y' N N', P y N → P y' N' → P (y + y') (N + N')) (y : ι → ℤ) :
    P y (steps y) := by
  have multiple (p : ι) (s : ℤ) (h : P (Pi.single p s) 1) (k : ℕ) : P (Pi.single p (k * s)) k := by
    induction k with
    | zero => simpa using zero
    | succ k ih => simpa [add_mul, Pi.single_add] using add _ _ _ _ ih h
  have axis (p : ι) (s : ℤ) : P (Pi.single p s) |(s : ℝ)| := by
    obtain ⟨k, rfl | rfl⟩ := s.eq_nat_or_neg
    · simpa using multiple p 1 (forward p) k
    · simpa using multiple p (-1) (back p) k
  have sum (S : Finset ι) : P (∑ p ∈ S, Pi.single p (y p)) (∑ p ∈ S, |(y p : ℝ)|) := by
    induction S using Finset.induction with
    | empty => exact zero
    | insert p S hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp]
      exact add _ _ _ _ (axis _ _) ih
  simpa only [Finset.univ_sum_single, steps] using sum Finset.univ

theorem abs_sub_le_mul_steps (h : ∀ x p, |f (x + Pi.single p 1) - f x| ≤ ℓ) (x y : ι → ℤ) : |f (x + y) - f x| ≤ ℓ * steps y := by
  refine steps_induction (P := fun y N => ∀ x, |f (x + y) - f x| ≤ ℓ * N) (by simp) (fun p x => by simpa using h x p)
    (fun p x => ?_) (fun y y' N N' hy hy' x => ?_) y x
  · have := h (x + Pi.single p (-1)) p
    rwa [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero, abs_sub_comm, ← mul_one ℓ] at this
  · rw [← add_assoc]
    linarith [hy x, hy' (x + y), abs_sub_le (f (x + y + y')) (f (x + y)) (f x)]

/-- Taylor's formula on the grid. -/
theorem taylor (h : ∀ x y y', |f (x + y + y') - f (x + y) - (f (x + y') - f x)| ≤ ℓ * steps y * steps y') (hℓ : 0 ≤ ℓ)
    (x y : ι → ℤ) : |f (x + y) - f x - ∑ p, y p * (f (x + Pi.single p 1) - f x)| ≤ ℓ * steps y ^ 2 := by
  refine (steps_induction (P := fun y N => steps y ≤ N ∧
    |f (x + y) - f x - ∑ p, y p * (f (x + Pi.single p 1) - f x)| ≤ ℓ * N ^ 2) (by simp [steps]) (fun p => ?_) (fun p => ?_)
    (fun y y' N N' ⟨le, hy⟩ ⟨le', hy'⟩ => ⟨(steps_add_le y y').trans (add_le_add le le'), ?_⟩) y).2
  · simpa [steps_single, Pi.single_apply] using hℓ
  · have := h x (Pi.single p (-1)) (Pi.single p 1)
    simp [add_assoc, ← Pi.single_add, steps_single, Pi.single_apply, abs_le] at this ⊢
    constructor <;> linarith
  · have cross : ℓ * steps y * steps y' ≤ ℓ * N * N' :=
      mul_le_mul (mul_le_mul_of_nonneg_left le hℓ) le' (steps_nonneg y') (mul_nonneg hℓ ((steps_nonneg y).trans le))
    have := abs_le.1 ((h x y y').trans cross)
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, ← add_assoc]
    rw [abs_le] at hy hy' ⊢
    constructor <;> linarith

/-! ## The gradient of a blurred function -/

/-- The derivative of `blur w f` along the axis `p`, per width of the cube. It is the difference between the means of `f`
over two opposite faces. -/
def slope (w : ℕ) (f : (ι → ℤ) → ℝ) (x : ι → ℤ) (p : ι) : ℝ :=
  (cube ι w).ex fun z => f (x + update z p (w + 1)) - f (x + update z p 0)

theorem blur_step (x : ι → ℤ) (p : ι) : blur w f (x + Pi.single p 1) - blur w f x = slope w f x p / (w + 1) := by
  rw [blur, blur, slope, ← Law.ex_sub, ← Law.ex_div_const, cube, Law.ex_pi_update _ p]
  refine Law.ex_congr _ fun z => ?_
  have step (s : ℤ) : x + Pi.single p 1 + update z p s = x + update z p (s + 1) := funext fun q => by
    by_cases h : q = p
    · subst h; simp; ring
    · simp [h]
  rw [ex_upTo]
  congr 1
  simpa [step] using Finset.sum_range_sub (fun s : ℕ => f (x + update z p s)) (w + 1)

theorem abs_slope_le (h : ∀ x y, |f x - f y| ≤ ω) (x : ι → ℤ) (p : ι) : |slope w f x p| ≤ ω :=
  Law.abs_ex_le_const _ fun _ => h _ _

/-- A blurred function changes little over a small fraction of the width. -/
theorem abs_blur_sub_le (h : ∀ x y, |f x - f y| ≤ ω) (x y : ι → ℤ) :
    |blur w f (x + y) - blur w f x| ≤ ω / (w + 1) * steps y := by
  refine abs_sub_le_mul_steps (fun x p => ?_) x y
  rw [blur_step, abs_div, abs_of_pos (a := (w + 1 : ℝ)) (by positivity)]
  exact div_le_div_of_nonneg_right (abs_slope_le h x p) (by positivity)

/-- A function that is blurred twice is nearly linear over a small fraction of the width. -/
theorem taylor_blur (h : ∀ x y, |f x - f y| ≤ 1) (x y : ι → ℤ) :
    |blur w (blur w f) (x + y) - blur w (blur w f) x - ∑ p, y p * (slope w (blur w f) x p / (w + 1))| ≤
      2 * (steps y / (w + 1)) ^ 2 := by
  simp only [← blur_step]
  refine (taylor (ℓ := 2 / (w + 1) ^ 2) (fun x y y' => ?_) (by positivity) x y).trans_eq (by rw [div_pow]; ring)
  have := abs_blur_sub_le (w := w) (f := fun x => blur w f (x + y') - blur w f x)
    (fun a b => (abs_sub _ _).trans (add_le_add (abs_blur_sub_le h a y') (abs_blur_sub_le h b y'))) x y
  have difference (g : (ι → ℤ) → ℝ) (x) : blur w (fun x => g (x + y') - g x) x = blur w g (x + y') - blur w g x := by
    simp only [blur, Law.ex_sub, add_right_comm x y']
  rw [difference, difference] at this
  exact this.trans_eq (by field_simp; ring)

end WorstCaseEquivalence.Grid
