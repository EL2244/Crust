import StatisticalDifference.Constant.Density

/-!
# Functions of several biases (Lemma 4.2)

A random mixture of several bits has a bias that is an affine form in their biases. By the case of one variable, `φ` of such
forms gives all their even powers. Differentiating a power with respect to the form splits off one factor at a time, which gives
every polynomial.
-/

noncomputable section
namespace StatisticalDifference
open Finset

variable {κ : Type}

/-- **Weierstrass's theorem** in several variables: the coordinates separate points, so the Stone–Weierstrass theorem applies. -/
theorem exists_mvPolynomial_near {K : Set (κ → ℝ)} {f : (κ → ℝ) → ℝ} {ε : ℝ} (compact : IsCompact K) (hf : ContinuousOn f K)
    (pos : 0 < ε) : ∃ p : MvPolynomial κ ℝ, ∀ x ∈ K, |p.eval x - f x| < ε := by
  have := isCompact_iff_compactSpace.1 compact
  let coordinate (a : κ) : C(K, ℝ) := (ContinuousMap.eval a).restrict K
  have separates : (MvPolynomial.aeval (R := ℝ) coordinate).range.SeparatesPoints := fun x y ne =>
    let ⟨a, differ⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne)
    ⟨_, ⟨coordinate a, ⟨.X a, by simp⟩, rfl⟩, differ⟩
  obtain ⟨⟨_, p, rfl⟩, close⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ separates _ hf.domRestrict ε pos
  refine ⟨p, fun x hx => ?_⟩
  have value : p.aeval coordinate ⟨x, hx⟩ = p.eval x := p.comp_aeval_apply coordinate (ContinuousMap.evalAlgHom ℝ ℝ (⟨x, hx⟩ : K))
  exact value ▸ close ⟨x, hx⟩

open Polynomial in
/-- A subspace that contains the values of a polynomial at all natural numbers contains its coefficients. -/
theorem coeff_mem_of_values_mem {V : Type} [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V} {s : Finset ℕ} (c : ℕ → V)
    (h : ∀ t : ℕ, ∑ i ∈ s, (t : ℝ) ^ i • c i ∈ S) {i : ℕ} (hi : i ∈ s) : c i ∈ S := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).1 fun L vanishes => ?_
  have zero : ∑ i ∈ s, monomial i (L (c i)) = 0 :=
    eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective fun t => by
      simpa [eval_finsetSum, mul_comm] using (Submodule.mem_dualAnnihilator L).1 vanishes _ (h t)
  simpa [coeff_monomial, hi] using congrArg (coeff · i) zero

theorem mem_cube {x : κ → ℝ} : x ∈ Set.Icc (-1) 1 ↔ ∀ a, |x a| ≤ 1 := by simp [Pi.le_def, abs_le, forall_and]

variable [Fintype κ]

/-- The affine form with the integer coefficients `z`. -/
def affine (z : ℤ × (κ → ℤ)) (x : κ → ℝ) : ℝ := z.1 + ∑ a, z.2 a * x a

/-- The paper's set `Λ`: affine forms whose coefficients are dyadic, and add up to at most 1 in absolute value. -/
structure Mixture (κ : Type) [Fintype κ] where
  numerators : ℤ × (κ → ℤ)
  exponent : ℕ
  le : |(numerators.1 : ℝ)| + ∑ a, |(numerators.2 a : ℝ)| ≤ 2 ^ exponent

/-- The bias `A_λ(x)` of the mixture of bits whose biases are `x`. -/
def Mixture.form (m : Mixture κ) (x : κ → ℝ) : ℝ := affine m.numerators x / 2 ^ m.exponent

theorem Mixture.abs_form_le (m : Mixture κ) {x : κ → ℝ} (hx : x ∈ Set.Icc (-1) 1) : |m.form x| ≤ 1 := by
  have pos : (0 : ℝ) < 2 ^ m.exponent := by positivity
  rw [form, abs_div, abs_of_pos pos, div_le_one pos]
  refine (abs_add_le ..).trans (le_trans (add_le_add le_rfl ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_))) m.le)
  exact (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (mem_cube.1 hx a))

/-- A mixture with added noise is a mixture. -/
def Mixture.noisy (m : Mixture κ) (l : NoiseLevel) : Mixture κ where
  numerators := (l.numerator * m.numerators.1, fun a => l.numerator * m.numerators.2 a)
  exponent := l.exponent + m.exponent
  le := by
    simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, ← mul_sum, ← mul_add, pow_add]
    exact (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast l.le) (by positivity))

theorem Mixture.form_noisy (m : Mixture κ) (l : NoiseLevel) (x : κ → ℝ) : (m.noisy l).form x = l.val * m.form x := by
  simp only [noisy, form, affine, NoiseLevel.val, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sum, ← mul_add, pow_add,
    div_mul_div_comm]

variable (κ) in
/-- The paper's `𝓕`: the uniform limits on the cube `[-1, 1]^κ` of linear combinations of the functions `φ (A_λ x)`. -/
abbrev mixtureSpan : Submodule ℝ ((κ → ℝ) → ℝ) := closedSpan (Set.Icc (-1) 1) fun (m : Mixture κ) x => φ (m.form x)

theorem even_pow_mem_mixtureSpan (z : ℤ × (κ → ℤ)) {k : ℕ} (h : k ≠ 0) : affine z ^ (2 * k) ∈ mixtureSpan κ := by
  obtain ⟨t, large⟩ := pow_unbounded_of_one_lt (|(z.1 : ℝ)| + ∑ a, |(z.2 a : ℝ)|) one_lt_two
  let m : Mixture κ := ⟨z, t, large.le⟩
  have power : (· ^ (2 * k)) ∘ m.form ∈ mixtureSpan κ :=
    comp_mem_closedSpan (even_pow_mem_informationSpan h) (fun _ hx => abs_le.1 (m.abs_form_le hx)) fun l => by
      simp only [Function.comp_def, ← m.form_noisy l]
      exact self_mem_closedSpan (m.noisy l)
  convert (mixtureSpan κ).smul_mem ((2 ^ t) ^ (2 * k)) power using 1
  ext x
  simp [m, Mixture.form, ← mul_pow, mul_div_cancel₀]

/-- One factor of a power can be replaced by any other form: take the coefficient of `t` in `(t z' + z) ^ (n + 1)`. -/
theorem pow_mul_mem_mixtureSpan {f : (κ → ℝ) → ℝ} {n : ℕ} (h : ∀ z, affine z ^ (n + 1) * f ∈ mixtureSpan κ)
    (z z' : ℤ × (κ → ℤ)) : affine z ^ n * (f * affine z') ∈ mixtureSpan κ := by
  have linear := coeff_mem_of_values_mem (S := mixtureSpan κ) (s := range (n + 2))
    (fun i => affine z' ^ i * affine z ^ (n + 1 - i) * (n + 1).choose i * f) (fun t => by
      have sum : affine (t • z' + z) = (t : ℝ) • affine z' + affine z := by
        ext x
        simp [affine, add_mul, sum_add_distrib, mul_assoc, mul_add, mul_sum, add_add_add_comm]
      simpa only [sum, add_pow, sum_mul, smul_pow, smul_mul_assoc] using h (t • z' + z)) (i := 1) (by simp)
  rw [← (mixtureSpan κ).smul_mem_iff (n.cast_add_one_ne_zero (R := ℝ))]
  convert linear using 1
  ext x
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, smul_eq_mul, Nat.add_sub_cancel, Nat.choose_one_right]
  push_cast
  ring

/-- Replacing factors by the constant 1 gives all the lower powers. -/
theorem pow_mem_mixtureSpan (n : ℕ) (z : ℤ × (κ → ℤ)) : affine z ^ n ∈ mixtureSpan κ := by
  refine Nat.decreasingInduction (motive := fun n _ => ∀ z, affine z ^ n ∈ mixtureSpan κ) (fun k _ ih z => ?_)
    (even_pow_mem_mixtureSpan · n.succ_ne_zero) (by omega : n ≤ 2 * (n + 1)) z
  have one : affine (κ := κ) (1, 0) = 1 := funext fun x => by simp [affine]
  simpa only [one, mul_one] using pow_mul_mem_mixtureSpan (f := 1) (n := k) (by simpa only [mul_one] using ih) z (1, 0)

/-- Replacing them by coordinates gives every polynomial. -/
theorem eval_mem_mixtureSpan (p : MvPolynomial κ ℝ) : (p.eval ·) ∈ mixtureSpan κ := by
  classical
  suffices ∀ (n : ℕ) z, affine z ^ n * (p.eval ·) ∈ mixtureSpan κ by simpa using this 0 0
  induction p using MvPolynomial.induction_on with intro n z
  | C c =>
    convert (mixtureSpan κ).smul_mem c (pow_mem_mixtureSpan n z) using 1
    ext x
    simp [mul_comm]
  | add p q hp hq =>
    convert add_mem (hp n z) (hq n z) using 1
    ext x
    simp [mul_add]
  | mul_X p a ih =>
    convert pow_mul_mem_mixtureSpan (ih (n + 1)) z (0, Pi.single a 1) using 2
    ext x
    simp [affine, Pi.single_apply]

/-- **Lemma 4.2.** Every continuous function on the cube is a uniform limit of combinations of the functions `φ (A_λ x)`. -/
theorem mem_mixtureSpan_of_continuous {f : (κ → ℝ) → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) : f ∈ mixtureSpan κ :=
  mem_closedSpan_of_limit fun _ pos =>
    let ⟨p, close⟩ := exists_mvPolynomial_near isCompact_Icc hf pos
    ⟨_, eval_mem_mixtureSpan p, fun x hx => (close x hx).le⟩

end StatisticalDifference
