import Shared.LinearAlgebra.MatrixMultiplication

/-!
# Bilinear algorithms for the product of matrices (Section 8.3)

For every exponent `w` above `ω` there is an algorithm with integer coefficients that computes a multiple `Δ` of the
product of two `m × m` matrices with `m ^ w` multiplications. Applied recursively `h` times, it computes `Δ ^ h` times
the product of two matrices whose rows and columns are numbered by strings of `h` digits.

This file has the algebra, starting from the definition of `ω` by the rank of tensors. `MatrixProduct` has the cost.
-/

noncomputable section
namespace MerklePuzzles
open Shared Finset

/-- An algorithm with `R` multiplications for `Δ` times the product of two `m × m` matrices. It multiplies the linear
forms `a s` and `b s` of the two matrices, and adds the result to the output with the coefficients `c s`. -/
structure Bilinear (m R : ℕ) where
  Δ : ℕ
  pos : 0 < Δ
  (a b c : Fin R → Fin m × Fin m → ℤ)
  spec : ∀ x y z, ∑ s, a s x * b s y * c s z = if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then (Δ : ℤ) else 0

/-! ## From `ω` to an algorithm -/

/-- A rational algorithm gives an integral one, for a multiple of the product. -/
theorem Bilinear.of_rank_le {m R : ℕ} (le : matMulRank ℚ m m m ≤ R) : Nonempty (Bilinear m R) := by
  obtain ⟨a, b, c, h⟩ : ∃ a b c : Matrix (Fin R) (Fin m × Fin m) ℚ,
    ∀ x y z, matMulTensor ℚ m m m x y z = ∑ s, a s x * b s y * c s z := tensorRank_le_iff.1 le
  have num (A : Matrix (Fin R) (Fin m × Fin m) ℚ) (s x) : (A.num s x : ℚ) = A s x * A.den :=
    (div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den s x)
  refine ⟨a.den * b.den * c.den, Nat.pos_of_ne_zero (by simp [Matrix.den_ne_zero]), a.num, b.num, c.num,
    fun x y z => Int.cast_injective (α := ℚ) ?_⟩
  calc _ = a.den * b.den * c.den * matMulTensor ℚ m m m x y z := by
        rw [h, mul_sum, Int.cast_sum]
        exact sum_congr rfl fun s _ => by push_cast; rw [num, num, num]; ring
    _ = _ := by unfold matMulTensor; split_ifs <;> simp

/-- **Every exponent above `ω` is reached by one fixed algorithm.** -/
theorem exists_bilinear {w : ℝ} (above : matMulExponent ℚ < w) :
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (Bilinear m ⌊(m : ℝ) ^ w⌋₊) := by
  -- The rank is at most `C m ^ τ` for some `τ < w`. Take `m` large enough to absorb `C`.
  obtain ⟨τ, above, lt⟩ := _root_.exists_between above
  obtain ⟨C, -, bound⟩ := exists_matMulRank_le_of_lt ℚ above
  have large : ∀ᶠ m : ℕ in .atTop, C ≤ (m : ℝ) ^ (w - τ) :=
    ((tendsto_rpow_atTop (sub_pos.2 lt)).eventually_ge_atTop C).natCast_atTop
  obtain ⟨m, absorbs, two⟩ := (large.and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨m, two, Bilinear.of_rank_le (Nat.le_floor ?_)⟩
  calc _ ≤ C * (m : ℝ) ^ τ := bound m
    _ ≤ (m : ℝ) ^ (w - τ) * (m : ℝ) ^ τ := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

/-! ## Recursion -/

variable {K α γ : Type} [CommRing K] [Fintype α] {h : ℕ}

/-- Apply the matrix `M` to each of the `h` digits of the index of `f`. This is the `h`-th Kronecker power of `M`. -/
def kronecker (M : γ → α → ℤ) (f : (Fin h → α) → K) (z : Fin h → γ) : K := ∑ x, (∏ i, (M (z i) (x i) : K)) * f x

/-- A matrix, with the digits of its rows and columns interleaved. -/
def byDigits {m : ℕ} (Y : (Fin h → Fin m) → (Fin h → Fin m) → K) (x : Fin h → Fin m × Fin m) : K :=
  Y (fun i => (x i).1) fun i => (x i).2

/-- **The recursion, unrolled:** apply the Kronecker powers of `a` and `b`, multiply, and apply that of `c`. -/
theorem Bilinear.recursion {m R : ℕ} (A : Bilinear m R) (Y Y' : (Fin h → Fin m) → (Fin h → Fin m) → K)
    (u v : Fin h → Fin m) :
    kronecker (fun z s => A.c s z) (fun s => kronecker A.a (byDigits Y) s * kronecker A.b (byDigits Y') s)
      (fun i => (v i, u i)) = (A.Δ : K) ^ h * ∑ z, Y u z * Y' z v := by
  calc _ = ∑ p : (Fin h → Fin m × Fin m) × (Fin h → Fin m × Fin m),
        (∏ i, ((∑ s, A.a s (p.1 i) * A.b s (p.2 i) * A.c s (v i, u i) : ℤ) : K)) *
          (byDigits Y p.1 * byDigits Y' p.2) := by
        simp only [Int.cast_sum, Int.cast_mul, prod_univ_sum, Fintype.piFinset_univ, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        simp only [kronecker]
        rw [sum_mul_sum, ← Fintype.sum_prod_type', mul_sum]
        exact sum_congr rfl fun p _ => by simp only [prod_mul_distrib]; ring
    _ = _ := by
        -- Only the pairs of entries `(u, z)` and `(z, v)` survive.
        rw [mul_sum]
        refine (Fintype.sum_of_injective (fun z : Fin h → Fin m => (fun i => (u i, z i), fun i => (z i, v i)))
          (fun z z' e => funext fun i => congrArg (fun p => (p.1 i).2) e) _ _ (fun p other => ?_)
          fun z => by simp [A.spec, byDigits]).symm
        obtain ⟨i, hi⟩ : ∃ i, ¬ ((p.1 i).2 = (p.2 i).1 ∧ (p.2 i).2 = v i ∧ u i = (p.1 i).1) := not_forall.1 fun all =>
          other ⟨fun i => (p.1 i).2, Prod.ext (funext fun i => Prod.ext (all i).2.2 rfl)
            (funext fun i => Prod.ext (all i).1 (all i).2.1.symm)⟩
        rw [prod_eq_zero (mem_univ i) (by rw [A.spec, ite_eq_right hi, Int.cast_zero]), zero_mul]

/-! ## A Kronecker power, one digit at a time -/

variable [DecidableEq α] (M : γ → α → ℤ) (π : γ → α) (f : (Fin h → α) → K)

/-- Apply `M` to the first `t` digits only. The other digits are also held in `γ`, and are read through `π`. -/
def partialKronecker (t : ℕ) (z : Fin h → γ) : K :=
  ∑ x, (∏ i : Fin h, if i < t then (M (z i) (x i) : K) else if π (z i) = x i then 1 else 0) * f x

theorem partialKronecker_zero (z : Fin h → γ) : partialKronecker M π f 0 z = f fun i => π (z i) := by
  rw [partialKronecker, Fintype.sum_eq_single fun i => π (z i)]
  · simp
  · intro x ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    rw [prod_eq_zero (mem_univ i) (by simp [hi.symm]), zero_mul]

theorem partialKronecker_last : partialKronecker M π f h = kronecker M f := by
  funext z
  simp only [partialKronecker, kronecker, Fin.is_lt, ite_true]

/-- Each entry of the next stage is a combination of constantly many entries of this one. -/
theorem partialKronecker_succ {ι : α → γ} (inverse : ∀ a, π (ι a) = a) (t : Fin h) (z : Fin h → γ) :
    partialKronecker M π f (t + 1) z =
      ∑ a, (M (z t) a : K) * partialKronecker M π f t fun i => if i = t then ι a else z i := by
  simp only [partialKronecker, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (x t) fun a ne => by
      rw [prod_eq_zero (mem_univ t) (by simp [inverse, ne]), zero_mul, mul_zero],
    ← mul_prod_erase _ _ (mem_univ t), ← mul_prod_erase univ _ (mem_univ t)]
  simp only [Nat.lt_succ_self, ite_true, lt_irrefl, ite_false, inverse, one_mul, mul_assoc]
  congr 2
  refine prod_congr rfl fun i other => ?_
  have ne := ne_of_mem_erase other
  simp only [ite_false, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, ne, or_false]

end MerklePuzzles
