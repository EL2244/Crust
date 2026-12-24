import RigidMatrices.Definitions
import RigidMatrices.Hadamard.Coloring

/-!
# Entrywise products from ordinary products

An entrywise product can square the rank, so both verifiers replace it by ordinary products. This is the paper's lemma
on the Hadamard product.

An ordinary product of two sheared matrices contains each entrywise product as one term of a sum. The other terms
correspond to arithmetic progressions among the rows, and vanish if only the rows of one color are kept. A shear takes
`log N` steps, each of which multiplies by matrices with at most one nonzero entry in each row and column.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {R : Type} [CommRing R] {N : ℕ} [NeZero N]

/-- Column `v` is shifted cyclically by `f v`. -/
def shearColumns (f : Fin N → Fin N) (X : Square N R) : Square N R := .of fun u v => X (u + f v) v

/-- Row `u` is shifted cyclically by `f u`. -/
def shearRows (f : Fin N → Fin N) (X : Square N R) : Square N R := .of fun u v => X u (v + f u)

/-- The diagonal matrix that keeps the indices in `I`. -/
def keep (I : Fin N → Prop) [DecidablePred I] : Square N R := diagonal fun u => if I u then 1 else 0

/-- The cyclic shift by `a`. -/
def rotation (a : Fin N) : Square N R := .of fun u v => if u + a = v then 1 else 0

/-- The rows of the color `c`, by one ordinary product. -/
def hadamardOfColor (color : Fin N → ℕ) (c : ℕ) (X Y : Square N R) : Square N R :=
  keep (color · = c) * shearColumns (fun v => v)
    (shearRows (-·) (shearColumns (-·) (keep (color · = c) * X)) *
      shearColumns (fun v => -v - v) (keep (color · = c) * Y))

/-- The sum over all the colors. -/
def hadamardByColors (color : Fin N → ℕ) (colors : ℕ) (X Y : Square N R) : Square N R :=
  ∑ c ∈ range colors, hadamardOfColor color c X Y

/-- **Hadamard product.** The entrywise product is a sum of ordinary products, one for each color. -/
theorem hadamardByColors_eq {color : Fin N → ℕ} {colors : ℕ} (few : ∀ u, color u < colors)
    (free : ProgressionFree color) (X Y : Square N R) : hadamardByColors color colors X Y = X ⊙ Y := by
  ext u v
  simp only [hadamardByColors, hadamardOfColor]
  rw [Matrix.sum_apply, sum_eq_single_of_mem (color u) (mem_range.2 (few u)) fun c _ ne => by simp [keep, ne.symm]]
  simp only [keep, diagonal_mul, ite_true, one_mul, shearColumns, shearRows, of_apply]
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addLeft (u + v + v))]
  have indices (i : Fin N) : u + v + v + i + -(u + v) = v + i ∧ u + v + -(v + i) = u - i ∧
      u + v + v + i + (-v - v) = u + i := by refine ⟨?_, ?_, ?_⟩ <;> abel
  simp only [Equiv.coe_addLeft, of_apply, indices]
  rw [sum_eq_single_of_mem 0 (mem_univ _) fun i _ ne => ?_]
  · simp [hadamard]
  · by_cases left : color (u - i) = color u
    · simp [mt (free u i left) ne]
    · simp [left]

/-! ## A shear takes `log N` steps -/

/-- The lowest `t` bits of each shift. -/
def lowBits (t : ℕ) (f : Fin N → Fin N) (v : Fin N) : Fin N := .ofNat N (f v % 2 ^ t)

/-- Step `t` shifts by `2 ^ t` the columns in which bit `t` of the shift is set. -/
def shearStep (f : Fin N → Fin N) (t : ℕ) (Z : Square N R) : Square N R :=
  rotation (.ofNat N (2 ^ t)) * Z * keep (fun v => (f v).val / 2 ^ t % 2 = 1) +
    Z * keep fun v => (f v).val / 2 ^ t % 2 = 0

/-- The same for rows. -/
def rowStep (f : Fin N → Fin N) (t : ℕ) (Z : Square N R) : Square N R :=
  keep (fun v => (f v).val / 2 ^ t % 2 = 1) * (Z * rotation (-.ofNat N (2 ^ t))) +
    keep (fun v => (f v).val / 2 ^ t % 2 = 0) * Z

theorem lowBits_eq {ν : ℕ} (le : N ≤ 2 ^ ν) (f : Fin N → Fin N) : lowBits ν f = f :=
  funext fun v => by simp [lowBits, Nat.mod_eq_of_lt ((f v).2.trans_le le)]

variable (f : Fin N → Fin N) (t : ℕ) (X : Square N R)

theorem shearColumns_lowBits_zero : shearColumns (lowBits 0 f) X = X := by
  ext u v
  simp [shearColumns, lowBits, Nat.mod_one]

theorem shearRows_lowBits_zero : shearRows (lowBits 0 f) X = X := congrArg transpose (shearColumns_lowBits_zero f Xᵀ)

/-- Each step takes one more bit of the shifts into account. -/
theorem shearStep_shearColumns : shearStep f t (shearColumns (lowBits t f) X) = shearColumns (lowBits (t + 1) f) X := by
  ext u v
  simp only [shearStep, keep, Matrix.add_apply, mul_diagonal, shearColumns, lowBits, of_apply, Nat.mod_pow_succ]
  have ofNat_add (a b : ℕ) : Fin.ofNat N (a + b) = .ofNat N b + .ofNat N a :=
    Fin.ext (by simp only [Fin.val_add, Fin.val_ofNat, ← Nat.add_mod, Nat.add_comm])
  rcases Nat.mod_two_eq_zero_or_one (f v / 2 ^ t) with bit | bit
  · simp [bit]
  · simp only [bit, Nat.mul_one, ofNat_add]
    simp [Matrix.mul_apply, rotation, add_assoc]

theorem rowStep_shearRows : rowStep f t (shearRows (lowBits t f) X) = shearRows (lowBits (t + 1) f) X := by
  have back (a : Fin N) : (rotation a : Square N R)ᵀ = rotation (-a) :=
    Matrix.ext fun u v => if_congr (by rw [add_neg_eq_iff_eq_add, eq_comm]) rfl rfl
  have := congrArg transpose (shearStep_shearColumns f t Xᵀ)
  simp only [shearStep, transpose_add, transpose_mul, back, keep, diagonal_transpose] at this
  exact this

end RigidMatrices
