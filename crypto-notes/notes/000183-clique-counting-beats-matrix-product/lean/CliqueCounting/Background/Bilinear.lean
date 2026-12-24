import Shared.LinearAlgebra.MatrixMultiplication

/-! # Bilinear algorithms for matrix multiplication -/

namespace CliqueCounting

open Finset Shared

/-- A bilinear algorithm, like Strassen's, for `scale` times the product of two `S × S` matrices. For each `t : P` it multiplies a
combination of entries of the left factor with one of the right factor, and each entry of the result is a combination of these. -/
structure Bilinear (C S P : Type) [CommRing C] [DecidableEq S] [Fintype P] where
  (left right out : Matrix P (S × S) C)
  scale : C
  correct (x y z) : ∑ t, left t x * right t y * out t z = if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then scale else 0

variable {C R S P : Type} [CommRing C] [CommRing R]

/-- The coefficients after `k` levels of recursion: the `k`-th Kronecker power. -/
def kronecker (k : ℕ) (c : Matrix P (S × S) C) : Matrix (Fin k → P) ((Fin k → S) × (Fin k → S)) C :=
  .of fun t x => ∏ l, c (t l) (x.1 l, x.2 l)

namespace Bilinear

variable [DecidableEq S] [Fintype P] (A : Bilinear C S P)

/-- The algorithm also multiplies block matrices. Here `f` is one row of each block and `g` one column. -/
theorem blocks [Fintype S] {J : Type} [Fintype J] (f g : S × S → J → C) (i k : S) :
    ∑ t, A.out t (k, i) * ∑ j, (∑ x, A.left t x * f x j) * ∑ y, A.right t y * g y j =
      A.scale * ∑ p : S × J, f (i, p.1) p.2 * g (p.1, k) p.2 :=
  calc _ = ∑ j, ∑ y, ∑ x, (∑ t, A.left t x * A.right t y * A.out t (k, i)) * (f x j * g y j) := by
        simp only [mul_sum, sum_mul, sum_comm (s := (univ : Finset P))]
        repeat refine sum_congr rfl fun _ _ => ?_
        ring
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp [A.correct, Fintype.sum_prod_type, ite_and, mul_sum]

/-- `k` levels of recursion. -/
def pow (k : ℕ) : Bilinear C (Fin k → S) (Fin k → P) where
  left := kronecker k A.left
  right := kronecker k A.right
  out := kronecker k A.out
  scale := A.scale ^ k
  correct x y z := by
    simp only [kronecker, Matrix.of_apply, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun l t => A.left t (x.1 l, x.2 l) * A.right t (y.1 l, y.2 l) * A.out t (z.1 l, z.2 l)]
    simp [A.correct, Fintype.prod_ite_zero, funext_iff, forall_and]

def map (φ : C →+* R) : Bilinear R S P where
  left := A.left.map φ
  right := A.right.map φ
  out := A.out.map φ
  scale := φ A.scale
  correct x y z := by simpa [apply_ite φ] using congrArg φ (A.correct x y z)

/-- Clearing denominators. -/
theorem exists_int [Fintype S] (A : Bilinear ℚ S P) (one : A.scale = 1) : ∃ (A' : Bilinear ℤ S P) (d : ℕ), 0 < d ∧ A'.scale = d := by
  have clear (c : Matrix P (S × S) ℚ) (t x) : (c.num t x : ℚ) = c.den * c t x := by
    rw [← c.num_div_den, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 c.den_ne_zero)]
  refine ⟨⟨A.left.num, A.right.num, A.out.num, (A.left.den * A.right.den * A.out.den : ℕ),
    fun x y w => Int.cast_injective (α := ℚ) ?_⟩, _, by simp [Nat.pos_iff_ne_zero, Matrix.den_ne_zero], rfl⟩
  have := congrArg ((A.left.den * A.right.den * A.out.den : ℚ) * ·) (A.correct x y w)
  simp only [one, mul_ite, mul_one, mul_zero, mul_sum] at this
  push_cast [clear]
  exact (sum_congr rfl fun _ _ => by ring).trans this

end Bilinear

/-- Since `ω` is an infimum, every larger exponent is beaten by a bilinear algorithm of one fixed size. -/
theorem exists_bilinear {F : Type} [Field F] {τ : ℝ} (h : matMulExponent F < τ) :
    ∃ (b r : ℕ) (A : Bilinear F (Fin b) (Fin r)), A.scale = 1 ∧ 1 < b ∧ 0 < r ∧ r < (b : ℝ) ^ τ := by
  obtain ⟨σ, lower, upper⟩ := _root_.exists_between h
  obtain ⟨C, -, rank⟩ := exists_matMulRank_le_of_lt F lower
  obtain ⟨b, large, hb⟩ :=
    (((tendsto_rpow_atTop (sub_pos.2 upper)).eventually_gt_atTop C).natCast_atTop.and (Filter.eventually_gt_atTop 1)).exists
  have pos : 0 < b := by omega
  obtain ⟨left, right, out, correct⟩ := tensorRank_le_iff.1 (le_refl (matMulRank F b b b))
  refine ⟨b, _, ⟨.of left, .of right, .of out, 1, fun x y z => (correct x y z).symm⟩, rfl, hb,
    (Nat.mul_pos pos pos).trans_le (mul_le_matMulRank F b b pos), (rank b).trans_lt ?_⟩
  rwa [← lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) σ), ← Real.rpow_sub (Nat.cast_pos.2 pos)]

end CliqueCounting
