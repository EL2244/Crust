import Tanner.SquareZero

/-!
# The partial products of the series `W`

`W (x) = ⋯ B (x ^ q²) B (x ^ q) B (x)`, where `B (x) = u₁ (x₁ - x₁ ^ q) ⋯ uₛ (xₛ - xₛ ^ q)`. The partial products make
sense for `x` in any commutative `F`-algebra. They do not change when `x` is translated by a point of `F ^ s`, and they
settle down once the powers of `x` vanish.
-/

namespace Tanner.Series
open Fintype

variable {F R R' : Type} [Field F] [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {s n : ℕ}
  (N : Fin s → Matrix (Fin n) (Fin n) F) (h : Fin s → ℕ)

/-- `uᵢ (y) = 1 + y ^ rᵢ Nᵢ`. -/
def u (i : Fin s) (y : R) : Matrix (Fin n) (Fin n) R := 1 + y ^ twist h i • (N i).map (algebraMap F R)

theorem map_const (f : R →ₐ[F] R') (M : Matrix (Fin n) (Fin n) F) :
    f.mapMatrix (M.map (algebraMap F R)) = M.map (algebraMap F R') :=
  Matrix.ext fun _ _ => f.commutes _

theorem map_u (f : R →ₐ[F] R') (i : Fin s) (y : R) : f.mapMatrix (u N h i y) = u N h i (f y) := by
  rw [u, u, map_add, map_one]
  exact congrArg _ (Matrix.ext fun a c => by simp)

variable [Fintype F]

def B (x : Fin s → R) : Matrix (Fin n) (Fin n) R := ((List.finRange s).map fun j => u N h j (x j - x j ^ card F)).prod

/-- `B (x ^ q ^ (k - 1)) ⋯ B (x ^ q) B (x)`. -/
def partialProduct (x : Fin s → R) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | k + 1 => B N h (fun j => x j ^ card F ^ k) * partialProduct x k

theorem map_partialProduct (f : R →ₐ[F] R') (x : Fin s → R) (k : ℕ) :
    f.mapMatrix (partialProduct N h x k) = partialProduct N h (fun j => f (x j)) k := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    simp only [partialProduct, B, map_mul, ih, map_list_prod, List.map_map, Function.comp_def, map_u, map_sub, map_pow]

/-- Since `t ^ q = t` on `F`, translations leave `x - x ^ q` unchanged. -/
theorem partialProduct_add (x : Fin s → R) (τ : Fin s → F) (k : ℕ) :
    partialProduct N h (fun j => x j + algebraMap F R (τ j)) k = partialProduct N h x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [partialProduct, ih, B, FiniteField.add_pow_card_pow, add_pow_of_dvd_card (F := F) dvd_rfl, ← map_pow,
      FiniteField.pow_card, add_sub_add_right_eq_sub]

variable {h} (hq : ∏ i, h i = card F)
include hq

theorem u_zero (i : Fin s) : u N h i (0 : R) = 1 := by
  rw [u, zero_pow (ne_zero_of_dvd_ne_zero card_ne_zero (twist_dvd hq i)), zero_smul, add_zero]

/-- Since `B (0) = 1`, only finitely many factors matter modulo a power of `x`. -/
theorem partialProduct_stable {x : Fin s → R} {k l : ℕ} (hx : ∀ j, x j ^ card F ^ k = 0) (hl : k ≤ l) :
    partialProduct N h x l = partialProduct N h x k := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have vanish (j : Fin s) : x j ^ card F ^ l = 0 := pow_eq_zero_of_le (Nat.pow_le_pow_right card_pos hl) (hx j)
    rw [partialProduct, ih, B, List.prod_eq_one, one_mul]
    simp +contextual [vanish, u_zero N hq]

variable {N} in
theorem u_mul (hN : ∀ i, N i * N i = 0) (i : Fin s) (y y' : R) : u N h i y * u N h i y' = u N h i (y + y') := by
  rw [u, u, u, one_add_smul_mul, add_pow_of_dvd_card (twist_dvd hq i)]
  rw [← Matrix.map_mul, hN, Matrix.map_zero _ (map_zero _)]

end Tanner.Series
