import Mathlib
import Shared.Algebra.Codes.Basic
import Shared.Algebra.Codes.Volume
import Shared.Algebra.Polynomial.Taylor
import Shared.Probability.Fourier.Definitions

/-! # Krawtchouk polynomials, Delsarte's inequalities and the MacWilliams identities

Everything is binary, and everything follows from one fact: `K_k(|x|)` is the sum of `(-1) ^ ⟨x, y⟩` over the words `y` of
weight `k`. -/

noncomputable section

open Finset Polynomial

namespace Code

/-- The Krawtchouk polynomial of degree `k` for length `n`, at an integer `w ≤ n`. -/
def krawtchouk (n k w : ℕ) : ℝ := ∑ j ∈ range (k + 1), (-1) ^ j * w.choose j * (n - w).choose (k - j)

/-- `K_k(w)` is the coefficient of `X ^ k` in `(1 - X) ^ w (1 + X) ^ (n - w)`. -/
theorem krawtchouk_eq_coeff (n k w : ℕ) : krawtchouk n k w = ((1 - X : ℝ[X]) ^ w * (1 + X) ^ (n - w)).coeff k := by
  have minus (j : ℕ) : ((1 - X : ℝ[X]) ^ w).coeff j = (-1) ^ j * w.choose j := by
    induction w generalizing j with
    | zero => cases j <;> simp [coeff_one]
    | succ w ih =>
      rw [pow_succ, mul_sub, mul_one, coeff_sub]
      cases j with
      | zero => simp [ih]
      | succ j => rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [add_comm (1 : ℝ[X]) X]
  exact sum_congr rfl fun j _ => by rw [minus, coeff_X_add_one_pow]

@[simp] theorem krawtchouk_zero_left (n w : ℕ) : krawtchouk n 0 w = 1 := by simp [krawtchouk]

@[simp] theorem krawtchouk_zero_right (n k : ℕ) : krawtchouk n k 0 = n.choose k := by
  rw [krawtchouk_eq_coeff, pow_zero, one_mul, add_comm, coeff_X_add_one_pow, Nat.sub_zero]

theorem krawtchouk_one {n w : ℕ} (h : w ≤ n) : krawtchouk n 1 w = n - 2 * w := by
  simp [krawtchouk, sum_range_succ, Nat.cast_sub h]; ring

/-- The three-term recurrence in the degree. -/
theorem krawtchouk_add_two {n w : ℕ} (h : w ≤ n) (k : ℕ) :
    (k + 2) * krawtchouk n (k + 2) w = (n - 2 * w) * krawtchouk n (k + 1) w - (n - k) * krawtchouk n k w := by
  have pow (p : ℝ[X]) (m : ℕ) : derivative (p ^ m) * p = C (m : ℝ) * p ^ m * derivative p := by
    cases m with
    | zero => simp
    | succ m => rw [derivative_pow, Nat.add_sub_cancel]; ring
  have h1 := pow (1 - X) w
  have h2 := pow (1 + X) (n - w)
  simp only [derivative_sub, derivative_add, derivative_one, derivative_X, Nat.cast_sub h, C_sub] at h1 h2
  simp only [krawtchouk_eq_coeff]
  have ode : ∀ G : ℝ[X], G = (1 - X) ^ w * (1 + X) ^ (n - w) →
      derivative G = derivative (G * X) * X - G * X + C ((n : ℝ) - w - w) * G - C (n : ℝ) * G * X := by
    rintro _ rfl
    simp only [derivative_mul, derivative_X, C_sub]
    linear_combination (1 + X) * (1 + X) ^ (n - w) * h1 + (1 - X) * (1 - X) ^ w * h2
  generalize (1 - X : ℝ[X]) ^ w * (1 + X) ^ (n - w) = G at ode ⊢
  have := congrArg (coeff · (k + 1)) (ode G rfl)
  simp only [coeff_sub, coeff_add, coeff_mul_X, coeff_C_mul, coeff_derivative, Nat.cast_add, Nat.cast_one] at this
  linarith

variable {ι : Type*} [Fintype ι]

private theorem sign_zero : bitSign (0 : ZMod 2) = 1 := ite_eq_right (by decide)

private theorem sign_one : bitSign (1 : ZMod 2) = -1 := ite_eq_left (by decide)

private theorem bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem sign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  rcases bit_cases a with rfl | rfl
  · rw [zero_add, sign_zero, one_mul]
  rcases bit_cases b with rfl | rfl
  · rw [add_zero, sign_zero, mul_one]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, sign_zero, sign_one]; norm_num

/-- There are words of every weight up to the length. -/
theorem exists_hammingNorm_eq {w : ℕ} (h : w ≤ Fintype.card ι) : ∃ x : ι → ZMod 2, hammingNorm x = w := by
  classical
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset ι)) h
  exact ⟨fun i => if i ∈ S then 1 else 0, by simp [hammingNorm]⟩

variable [DecidableEq ι]

/-- The Fourier transform of a sphere. -/
theorem sum_sphere_bitSign (x : ι → ZMod 2) (k : ℕ) :
    ∑ y : ι → ZMod 2 with hammingNorm y = k, bitSign (x ⬝ᵥ y) = krawtchouk (Fintype.card ι) k (hammingNorm x) := by
  have sign_sum (f : ι → ZMod 2) (s : Finset ι) : bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
    induction s using Finset.induction_on with
    | empty => exact sign_zero
    | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sign_add, ih]
  have one (i : ι) : ∑ b : ZMod 2, C (bitSign (x i * b)) * X ^ (if b = 0 then 0 else 1) = if x i = 0 then 1 + X else 1 - X := by
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
    rcases bit_cases (x i) with h | h <;> simp [h, sign_zero, sign_one, sub_eq_add_neg]
  have all : ∑ y : ι → ZMod 2, C (bitSign (x ⬝ᵥ y)) * X ^ hammingNorm y =
      (1 - X) ^ hammingNorm x * (1 + X) ^ (Fintype.card ι - hammingNorm x) := by
    have := prod_univ_sum (fun _ : ι => (univ : Finset (ZMod 2))) fun i b => C (bitSign (x i * b)) * X ^ (if b = 0 then 0 else 1)
    simp only [one] at this
    rw [prod_ite, prod_const, prod_const, Fintype.piFinset_univ] at this
    rw [← card_zero_add_hammingNorm x, Nat.add_sub_cancel, mul_comm]
    refine Eq.trans (sum_congr rfl fun y _ => ?_) this.symm
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← hammingNorm_eq_sum, dotProduct, sign_sum, map_prod]
  rw [krawtchouk_eq_coeff, ← all, ← lcoeff_apply, map_sum, sum_filter]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, eq_comm (a := k)]

/-- A sum over all words of a function of the weight. -/
theorem sum_comp_hammingNorm (f : ℕ → ℝ) :
    ∑ x : ι → ZMod 2, f (hammingNorm x) = ∑ w ∈ range (Fintype.card ι + 1), (Fintype.card ι).choose w * f w := by
  rw [← sum_fiberwise_of_maps_to (g := fun x : ι → ZMod 2 => hammingNorm x) (t := range (Fintype.card ι + 1))
    fun x _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun x hx => congrArg f (mem_filter.1 hx).2, sum_const, card_hammingNorm_eq]
  simp

/-- Reciprocity between the degree and the argument. -/
theorem choose_mul_krawtchouk (n k w : ℕ) : n.choose w * krawtchouk n k w = n.choose k * krawtchouk n w k := by
  have key (k w : ℕ) : n.choose w * krawtchouk n k w =
      ∑ x : Fin n → ZMod 2 with hammingNorm x = w, ∑ y : Fin n → ZMod 2 with hammingNorm y = k, bitSign (x ⬝ᵥ y) := by
    rw [sum_congr rfl fun x hx => (sum_sphere_bitSign x k).trans (congrArg _ (mem_filter.1 hx).2), sum_const,
      card_hammingNorm_eq]
    simp
  rw [key, key, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [dotProduct_comm]

omit [DecidableEq ι] in
open Classical in
/-- A character sums to zero over a linear code, unless it belongs to the dual. -/
theorem _root_.LinearCode.sum_bitSign (D : LinearCode (ZMod 2) ι) [Fintype D] (y : ι → ZMod 2) :
    ∑ c : D, bitSign (c.1 ⬝ᵥ y) = if y ∈ D.dual then (Fintype.card D : ℝ) else 0 := by
  split_ifs with h
  · simp [fun c : D => h c.1 c.2, sign_zero]
  obtain ⟨c, hc, h1⟩ : ∃ c ∈ D, c ⬝ᵥ y ≠ 0 := by simpa [LinearCode.mem_dual] using h
  have := Equiv.sum_comp (Equiv.addLeft (⟨c, hc⟩ : D)) fun c : D => bitSign (c.1 ⬝ᵥ y)
  simp only [Equiv.coe_addLeft, Submodule.coe_add, add_dotProduct, sign_add, (bit_cases _).resolve_left h1, sign_one,
    ← mul_sum] at this
  linarith

/-- Orthogonality with respect to the binomial weights. -/
theorem sum_choose_mul_krawtchouk_mul (n k l : ℕ) :
    ∑ w ∈ range (n + 1), n.choose w * (krawtchouk n k w * krawtchouk n l w) = if k = l then 2 ^ n * (n.choose k : ℝ) else 0 := by
  have chars (y z : Fin n → ZMod 2) : ∑ x, bitSign (x ⬝ᵥ y) * bitSign (x ⬝ᵥ z) = if y = z then (2 : ℝ) ^ n else 0 := by
    simp only [← sign_add, ← dotProduct_add]
    split_ifs with h
    · simp [h, show z + z = 0 from _root_.funext fun i => (by decide : ∀ a : ZMod 2, a + a = 0) _, sign_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have h1 : Pi.single i 1 ⬝ᵥ (y + z) = 1 := by
      rw [single_dotProduct, one_mul]; exact (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi
    have := Equiv.sum_comp (Equiv.addLeft (Pi.single i 1 : Fin n → ZMod 2)) fun x => bitSign (x ⬝ᵥ (y + z))
    simp only [Equiv.coe_addLeft, add_dotProduct, sign_add, h1, sign_one, ← mul_sum] at this
    linarith
  have := sum_comp_hammingNorm (ι := Fin n) fun w => krawtchouk (Fintype.card (Fin n)) k w * krawtchouk (Fintype.card (Fin n)) l w
  simp only [← sum_sphere_bitSign, sum_mul_sum] at this
  rw [Fintype.card_fin] at this
  rw [← this, sum_comm, sum_congr rfl (g := fun _ => if k = l then (2 : ℝ) ^ n else 0) fun y hy => by
    rw [sum_comm]; simp [chars, (mem_filter.1 hy).2], sum_const, card_hammingNorm_eq]
  simp [mul_comm]

/-- **Delsarte's inequalities**: the distances within any set of binary words have nonnegative Krawtchouk sums. -/
theorem delsarte (S : Finset (ι → ZMod 2)) (k : ℕ) : 0 ≤ ∑ x ∈ S, ∑ x' ∈ S, krawtchouk (Fintype.card ι) k (hammingDist x x') := by
  have sub (x x' : ι → ZMod 2) : x - x' = x + x' := _root_.funext fun i => (by decide : ∀ a b : ZMod 2, a - b = a + b) _ _
  simp only [hammingDist_eq_hammingNorm_sub, ← sum_sphere_bitSign, sub, add_dotProduct, sign_add]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  exact sum_nonneg fun y _ => by rw [← sum_mul_sum]; exact mul_self_nonneg _

open Classical in
/-- **The MacWilliams identities**: the weights of a binary linear code determine the number of dual words of weight `k`. -/
theorem _root_.LinearCode.macWilliams (D : LinearCode (ZMod 2) ι) [Fintype D] (k : ℕ) :
    ∑ c : D, krawtchouk (Fintype.card ι) k (hammingNorm c.1) =
      Fintype.card D * #{y : ι → ZMod 2 | hammingNorm y = k ∧ y ∈ D.dual} := by
  simp only [← sum_sphere_bitSign]
  rw [sum_comm]
  simp only [LinearCode.sum_bitSign]
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]

end Code
