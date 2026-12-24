import Mathlib

/-! # Behrend's spheres (Lemma 10.2, Step 1)

A large matrix is divided into small squares, called *tiles* here, which are indexed by pairs of points in a grid of side `W` and
dimension `E`. The class of a pair is its midpoint together with its length. If `(x, y')` and `(x', y)` have the same class, then
they are two diameters of one sphere, and `(x, y)` is a chord. A chord is shorter than a diameter, unless it is one. -/

namespace DecodingToLWE.MoreRows

/-- If a tile in the row of `(x, y)` and a tile in its column have the same class, then both are `(x, y)` or both are longer. -/
def Ordered {P Class : Type} {T : ℕ} (classOf : P × P → Class) (length : P × P → Fin T) : Prop :=
  ∀ x y x' y', classOf (x, y') = classOf (x', y) → (x', y') ≠ (x, y) →
    length (x, y) < length (x, y') ∧ length (x, y) < length (x', y)

variable {E W : ℕ}

/-- The squared Euclidean distance. -/
def sqDist (x y : Fin E → Fin W) : ℕ := ∑ i, (((x i).val : ℤ) - (y i).val).natAbs ^ 2

theorem sqDist_cast (x y : Fin E → Fin W) : (sqDist x y : ℤ) = ∑ i, (((x i).val : ℤ) - (y i).val) ^ 2 := by
  simp [sqDist]

theorem sqDist_le (x y : Fin E → Fin W) : sqDist x y ≤ E * W ^ 2 :=
  (Finset.sum_le_card_nsmul _ _ (W ^ 2) fun i _ => Nat.pow_le_pow_left (by omega) 2).trans (by simp)

theorem eq_of_sqDist_eq_zero {x y : Fin E → Fin W} (h : sqDist x y = 0) : x = y := funext fun i => by
  have := (pow_eq_zero_iff two_ne_zero).1 (Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i))
  omega

/-- The squared length of a pair, the paper's Δ. It has few possible values. -/
def pairLength (p : (Fin E → Fin W) × (Fin E → Fin W)) : Fin (E * W ^ 2 + 1) :=
  ⟨sqDist p.1 p.2, Nat.lt_succ_of_le (sqDist_le _ _)⟩

/-- The class of a pair: the sum of its points, and its length. There are hardly more classes than points. -/
def sphereOf (p : (Fin E → Fin W) × (Fin E → Fin W)) : (Fin E → Fin (2 * W)) × Fin (E * W ^ 2 + 1) :=
  (fun i => ⟨(p.1 i).val + (p.2 i).val, by omega⟩, pairLength p)

/-- **A chord is shorter than a diameter.** -/
theorem spheres_ordered (E W : ℕ) : Ordered (sphereOf (E := E) (W := W)) pairLength := fun x y x' y' same different => by
  have centre (i : Fin E) : (x i).val + (y' i).val = (x' i).val + (y i).val := congrArg (fun c => (c.1 i).val) same
  have radius : sqDist x y' = sqDist x' y := congrArg (fun c => c.2.val) same
  have parallelogram : (2 * (sqDist x y + sqDist y y') : ℤ) = sqDist x y' + sqDist x' y := by
    simp only [sqDist_cast, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((x' i).val : ℤ) = (x i).val + (y' i).val - (y i).val by have := centre i; omega]
    ring
  have apart : sqDist y y' ≠ 0 := fun zero => by
    obtain rfl := eq_of_sqDist_eq_zero zero
    exact different (Prod.ext (funext fun i => Fin.ext (Nat.add_right_cancel (centre i)).symm) rfl)
  show sqDist x y < sqDist x y' ∧ sqDist x y < sqDist x' y
  omega

end DecodingToLWE.MoreRows
