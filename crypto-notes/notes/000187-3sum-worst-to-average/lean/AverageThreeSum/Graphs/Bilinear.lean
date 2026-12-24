import AverageThreeSum.Statements
import MerklePuzzles.Graphs.Bilinear
import Shared.LinearAlgebra.Exponents
import Shared.LinearAlgebra.MatrixMultiplication

/-!
# Bilinear algorithms for thin products

The paper defines `α₀` by circuits. Our hypothesis `ThinProducts α` only bounds the rank of a tensor, so the algorithm
has to be derived from it. We take a bilinear algorithm for one size, and apply it recursively. The companion note 000076 does
this for square matrices, and here it is done for rectangular ones. This file has the algebra, and `Products` the cost.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Shared Filter Finset

variable {α w : ℝ} {m l R : ℕ}

/-- An algorithm with integer coefficients and `R` multiplications for `Δ` times the product of an `m × l` and an
`l × m` matrix. It multiplies the linear forms `a s` and `b s` of the two factors, and adds the result to the output
with the coefficients `c s`. -/
structure ThinBilinear (m l R : ℕ) where
  Δ : ℕ
  pos : 0 < Δ
  a : Fin R → Fin m × Fin l → ℤ
  b : Fin R → Fin l × Fin m → ℤ
  c : Fin R → Fin m × Fin m → ℤ
  spec : ∀ x y z, ∑ s, a s x * b s y * c s z = if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then (Δ : ℤ) else 0
  /-- There is a multiplication for each entry of a factor, -/
  factor_le : m * l ≤ R
  /-- and for each entry of the result. -/
  result_le : m * m ≤ R

/-- The rank is attained over the rationals, and the factor `Δ` comes from clearing the denominators. -/
theorem nonempty_thinBilinear (rows : 0 < m) (columns : 0 < l) : Nonempty (ThinBilinear m l (matMulRank ℚ m l m)) := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank (matMulTensor ℚ m l m)
  have cleared {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ) :
      ∃ δ > 0, ∃ A' : I → J → ℤ, ∀ s x, A' s x = A s x * (δ : ℕ) :=
    ⟨A.den, A.den_ne_zero.pos, A.num, fun s x => (div_eq_iff (by simp [A.den_ne_zero])).1 (A.num_div_den s x)⟩
  obtain ⟨δa, _, a', ha⟩ := cleared a
  obtain ⟨δb, _, b', hb⟩ := cleared b
  obtain ⟨δc, _, c', hc⟩ := cleared c
  refine ⟨δa * δb * δc, by positivity, a', b', c', fun x y z => Int.cast_injective (α := ℚ) ?_,
    mul_le_matMulRank ℚ m l rows, (mul_le_matMulRank ℚ m m columns).trans (matMulRank_rotate ℚ m m l).ge⟩
  calc _ = δa * δb * δc * matMulTensor ℚ m l m x y z := by
        rw [h x y z, mul_sum, Int.cast_sum]
        exact sum_congr rfl fun s _ => by push_cast; rw [ha, hb, hc]; ring
    _ = _ := by unfold matMulTensor; split_ifs <;> simp

/-- For every `w > 2`, some product with an inner dimension `l ≥ m ^ α` takes at most `m ^ w` multiplications. -/
theorem ThinProducts.exists_algorithm (h : ThinProducts α) (nonneg : 0 ≤ α) (lt : 2 < w) :
    ∃ (m l R : ℕ) (_ : ThinBilinear m l R), 2 ≤ m ∧ 2 ≤ l ∧ (m : ℝ) ^ α ≤ l ∧ (R : ℝ) ≤ (m : ℝ) ^ w := by
  obtain ⟨m, two, rank⟩ := ((eventually_ge_atTop 2).and ((ExponentAtMost.const_mul 2 h).eventually_le lt)).exists
  have one : 1 ≤ ⌊(m : ℝ) ^ α⌋₊ := Nat.floor_pos.2 (Real.one_le_rpow (Nat.one_le_cast.2 (by omega)) nonneg)
  -- Doubling the inner dimension makes up for the rounding.
  have doubled :=
    (matMulRank_mul_le ℚ 1 2 1 m ⌊(m : ℝ) ^ α⌋₊ m).trans (Nat.mul_le_mul_right _ (matMulRank_le ℚ 1 2 1))
  rw [Nat.one_mul m] at doubled
  obtain ⟨A⟩ := nonempty_thinBilinear (m := m) (l := 2 * ⌊(m : ℝ) ^ α⌋₊) (by omega) (by omega)
  exact ⟨_, _, _, A, two, by omega, (Nat.lt_of_floor_lt (by omega)).le, (Nat.cast_le.2 doubled).trans rank⟩

/-- The factors have to be read, so they cannot be larger than the result. -/
theorem ThinProducts.le_one (h : ThinProducts α) : α ≤ 1 := by
  refine not_lt.1 fun wide => ?_
  obtain ⟨m, l, R, A, two, -, inner, rank⟩ := h.exists_algorithm (w := (3 + α) / 2) (by linarith) (by linarith)
  have base : (1 : ℝ) < m := Nat.one_lt_cast.2 two
  have := calc (m : ℝ) ^ (1 + α) = m * (m : ℝ) ^ α := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ m * l := by gcongr
    _ ≤ R := by exact_mod_cast A.factor_le
    _ ≤ (m : ℝ) ^ ((3 + α) / 2) := rank
  linarith [(Real.rpow_le_rpow_left_iff base).1 this]

variable {K : Type} [CommRing K] {d : ℕ}

/-- A matrix whose rows and columns are numbered by strings of `d` digits, with these digits interleaved. -/
def interleaved (Y : (Fin d → Fin m) → (Fin d → Fin l) → K) (x : Fin d → Fin m × Fin l) : K :=
  Y (fun i => (x i).1) fun i => (x i).2

/-- Recursion to the depth `d` encodes both factors, multiplies `R ^ d` pairs of numbers, and decodes. Each of the three
linear maps is a Kronecker power. -/
theorem ThinBilinear.recursion (A : ThinBilinear m l R) (Y : (Fin d → Fin m) → (Fin d → Fin l) → K)
    (Y' : (Fin d → Fin l) → (Fin d → Fin m) → K) (u v : Fin d → Fin m) :
    kronecker (fun z s => A.c s z) (fun s => kronecker A.a (interleaved Y) s * kronecker A.b (interleaved Y') s)
      (fun i => (v i, u i)) = (A.Δ : K) ^ d * ∑ z, Y u z * Y' z v :=
  -- The coefficient of a product of two entries has one factor for each digit.
  calc _ = ∑ p : (Fin d → Fin m × Fin l) × (Fin d → Fin l × Fin m),
        (∏ i, ((∑ s, A.a s (p.1 i) * A.b s (p.2 i) * A.c s (v i, u i) : ℤ) : K)) *
          (interleaved Y p.1 * interleaved Y' p.2) := by
        simp only [Int.cast_sum, Int.cast_mul, prod_univ_sum, Fintype.piFinset_univ, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        simp only [kronecker]
        rw [sum_mul_sum, ← Fintype.sum_prod_type', mul_sum]
        exact sum_congr rfl fun p _ => by simp only [prod_mul_distrib]; ring
    -- These factors are all `Δ` if the entries are at `(u, z)` and `(z, v)`, and otherwise one of them is zero.
    _ = _ := by
        rw [mul_sum]
        refine (Fintype.sum_of_injective (fun z : Fin d → Fin l => (fun i => (u i, z i), fun i => (z i, v i)))
          (fun z z' same => funext fun i => congrArg (fun p => (p.1 i).2) same) _ _ (fun p other => ?_)
          fun z => by simp [A.spec, interleaved]).symm
        obtain ⟨i, wrong⟩ : ∃ i, ¬ ((p.1 i).2 = (p.2 i).1 ∧ (p.2 i).2 = v i ∧ u i = (p.1 i).1) :=
          not_forall.1 fun all => other ⟨fun i => (p.1 i).2,
            Prod.ext (funext fun i => Prod.ext (all i).2.2 rfl) (funext fun i => Prod.ext (all i).1 (all i).2.1.symm)⟩
        rw [prod_eq_zero (mem_univ i) (by rw [A.spec, ite_eq_right wrong, Int.cast_zero]), zero_mul]

end AverageThreeSum
