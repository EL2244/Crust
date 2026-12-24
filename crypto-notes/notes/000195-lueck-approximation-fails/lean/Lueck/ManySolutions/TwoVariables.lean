import Shared.Algebra.Codes.Bivariate
import Shared.Algebra.Fields.Basic

/-!
# Polynomials in `x` and `y`, and their weights

Give `x` the weight 1 and `y` the weight `-d`. A polynomial has weight at most `D` when each of its monomials `xⁱ yʲ`
has `i ≤ D + d j`, so that each order in `y` adds at most `d` to the degree in `x`.
-/

noncomputable section

open Polynomial

namespace Lueck.Plane

variable {F : Type} [Field F]

/-- The inner variable of `F[X][X]`. -/
def x : F[X][X] := C X

/-- The outer variable. -/
def y : F[X][X] := X

/-- Substitutes `x + t` for `x`. -/
def shift (t : F) : F[X][X] →ₐ[F] F[X][X] := mapAlgHom (taylorAlgHom t)

theorem coeff_shift (t : F) (Φ : F[X][X]) (j : ℕ) : (shift t Φ).coeff j = (Φ.coeff j).comp (X + C t) := coeff_map _ j

theorem shift_x (t : F) : shift t x = x + algebraMap F F[X][X] t := by simp [shift, x]

theorem shift_y (t : F) : shift t y = y := map_X _

/-- Every monomial `xⁱ yʲ` of `Φ` has `i ≤ D + d j`. -/
def WeightLE (d : ℕ) (D : ℤ) (Φ : F[X][X]) : Prop := ∀ i j : ℕ, D + d * j < i → (Φ.coeff j).coeff i = 0

namespace WeightLE

variable {d : ℕ} {D D' : ℤ} {Φ Ψ : F[X][X]}

theorem mono (h : WeightLE d D Φ) (le : D ≤ D') : WeightLE d D' Φ := fun i j lt => h i j (by omega)

theorem const (a : F) : WeightLE d 0 (algebraMap F F[X][X] a) := fun i j lt => show ((C (C a)).coeff j).coeff i = 0 by
  rcases j with _ | j
  · rw [coeff_C_zero, coeff_C, ite_eq_right (by omega)]
  · simp

theorem one : WeightLE d 0 (1 : F[X][X]) := map_one (algebraMap F F[X][X]) ▸ const 1

protected theorem x : WeightLE d 1 (x : F[X][X]) := fun i j lt => by
  rcases j with _ | j
  · rw [x, coeff_C_zero, coeff_X, ite_eq_right (by omega)]
  · simp [x]

protected theorem y : WeightLE d (-d) (y : F[X][X]) := fun i j lt => by
  rw [y, coeff_X]
  split_ifs with h
  · subst h; rw [coeff_one, ite_eq_right (by omega)]
  · rfl

theorem add (h : WeightLE d D Φ) (h' : WeightLE d D Ψ) : WeightLE d D (Φ + Ψ) :=
  fun i j lt => by simp [h i j lt, h' i j lt]

theorem neg (h : WeightLE d D Φ) : WeightLE d D (-Φ) := fun i j lt => by simp [h i j lt]

theorem sub (h : WeightLE d D Φ) (h' : WeightLE d D Ψ) : WeightLE d D (Φ - Ψ) := sub_eq_add_neg Φ Ψ ▸ h.add h'.neg

theorem sum {ι : Type*} {s : Finset ι} {Φ : ι → F[X][X]} (h : ∀ a, WeightLE d D (Φ a)) : WeightLE d D (∑ a ∈ s, Φ a) :=
  fun i j lt => by simp [h _ i j lt]

theorem mul (h : WeightLE d D Φ) (h' : WeightLE d D' Ψ) : WeightLE d (D + D') (Φ * Ψ) := fun i j lt => by
  simp only [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun (j₁, j₂) hj => Finset.sum_eq_zero fun (i₁, i₂) hi => ?_
  obtain rfl : j₁ + j₂ = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hj
  obtain rfl : i₁ + i₂ = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
  rw [Nat.cast_add, mul_add] at lt
  by_cases first : D + d * j₁ < i₁
  · exact mul_eq_zero_of_left (h _ _ first) _
  · exact mul_eq_zero_of_right _ (h' i₂ j₂ (by omega))

theorem pow (h : WeightLE d D Φ) : ∀ e : ℕ, WeightLE d (e * D) (Φ ^ e)
  | 0 => by simpa using one
  | e + 1 => by simpa [add_mul, pow_succ] using (h.pow e).mul h

end WeightLE

variable {n : Type} {d : ℕ} {D D' : ℤ} {A B : Matrix n n F[X][X]}

/-- Every entry has weight at most `D`. -/
def EntriesLE (d : ℕ) (D : ℤ) (A : Matrix n n F[X][X]) : Prop := ∀ i j, WeightLE d D (A i j)

theorem EntriesLE.mono (h : EntriesLE d D A) (le : D ≤ D') : EntriesLE d D' A := fun i j => (h i j).mono le

theorem EntriesLE.const (E : Matrix n n F) : EntriesLE d 0 (E.map (algebraMap F F[X][X])) := fun _ _ => .const _

theorem EntriesLE.one [DecidableEq n] : EntriesLE d 0 (1 : Matrix n n F[X][X]) := by
  simpa only [Matrix.map_one _ (map_zero _) (map_one _)] using EntriesLE.const (d := d) (1 : Matrix n n F)

theorem EntriesLE.add (h : EntriesLE d D A) (h' : EntriesLE d D B) : EntriesLE d D (A + B) :=
  fun i j => (h i j).add (h' i j)

theorem WeightLE.smul {Φ : F[X][X]} (h : WeightLE d D Φ) (h' : EntriesLE d D' A) : EntriesLE d (D + D') (Φ • A) :=
  fun i j => h.mul (h' i j)

theorem EntriesLE.mul [Fintype n] (h : EntriesLE d D A) (h' : EntriesLE d D' B) : EntriesLE d (D + D') (A * B) :=
  fun i j => .sum fun a => (h i a).mul (h' a j)

end Lueck.Plane
