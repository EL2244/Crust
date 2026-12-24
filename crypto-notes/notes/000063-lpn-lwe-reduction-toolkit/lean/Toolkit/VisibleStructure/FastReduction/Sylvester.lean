import Toolkit.VisibleStructure.SymmetricBlocks.Blocks
import Toolkit.VisibleStructure.SymmetricBlocks.LeftInverses
/-!
# A Sylvester equation in cubic time

We solve `S F - C S + U G = Y` for `S` and `U`. Here `G` has only `g` rows, and the other given matrices are `d × d`.
If the rows of `G, G F, …, G F ^ (ℓ - 1)` span, then elimination writes `Y = ∑ Zᵢ G Fⁱ`, and Horner's rule turns the `Zᵢ`
into a solution. With `ℓ` about `d / g`, all of this takes about `d³` steps.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix
variable {R : Type} [CommRing R] {d g ℓ : ℕ}

/-- The matrices `G Fⁱ` for `i < ℓ`, one below the other. -/
def krylov (ℓ : ℕ) (F : Mat R d d) (G : Mat R g d) : Matrix (Fin ℓ × Fin g) (Fin d) R :=
  of fun row y => (G * F ^ row.1.val) row.2 y

/-- The solution `(S, U)` for the right side `∑ Zᵢ G Fⁱ`. -/
def horner (F C : Mat R d d) : (ℓ : ℕ) → Mat R g d → (Fin ℓ → Mat R d g) → Mat R d d × Mat R d g
  | 0, _, _ => (0, 0)
  | ℓ + 1, G, Z =>
    let rest := horner F C ℓ (G * F) fun i => Z i.succ
    (rest.1 + rest.2 * G, Z 0 + C * rest.2)

theorem horner_spec (F C : Mat R d d) (G : Mat R g d) (Z : Fin ℓ → Mat R d g) :
    (horner F C ℓ G Z).1 * F - C * (horner F C ℓ G Z).1 + (horner F C ℓ G Z).2 * G = ∑ i, Z i * (G * F ^ i.val) := by
  induction ℓ generalizing G with
  | zero => simp [horner]
  | succ ℓ ih =>
    simp only [Fin.sum_univ_succ, Fin.val_succ, pow_succ', ← Matrix.mul_assoc G, ← ih, Fin.val_zero, pow_zero,
      Matrix.mul_one]
    simp only [horner, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

variable (inverse : Matrix (Fin ℓ × Fin g) (Fin d) R → Matrix (Fin d) (Fin ℓ × Fin g) R)

/-- The solution `(S, U)` for the right side `Y`. -/
def sylvester (F C : Mat R d d) (G : Mat R g d) (Y : Mat R d d) : Mat R d d × Mat R d g :=
  horner F C ℓ G fun i => of fun x y => (Y * inverse (krylov ℓ F G)) x (i, y)

variable {inverse}

theorem sylvester_spec {F : Mat R d d} {G : Mat R g d} (spans : inverse (krylov ℓ F G) * krylov ℓ F G = 1)
    (C Y : Mat R d d) :
    (sylvester inverse F C G Y).1 * F - C * (sylvester inverse F C G Y).1 + (sylvester inverse F C G Y).2 * G = Y := by
  have combination : Y * inverse (krylov ℓ F G) * krylov ℓ F G = Y := by rw [Matrix.mul_assoc, spans, Matrix.mul_one]
  rw [sylvester, horner_spec]
  refine Eq.trans (Matrix.ext fun x y => ?_) combination
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-! ## The steps -/

variable {B : Operations} [Finite R] [Arith B R]

theorem powers_program (ℓ : ℕ) :
    Computes B (fun (x : Mat R d d × Mat R g d) (i : Fin ℓ) => x.2 * x.1 ^ i.val) (ℓ * (2 * g * (d + 1) ^ 2 + ℓ)) := by
  induction ℓ with
  | zero => exact (Computes.array (c := 0) fun i : Fin 0 => i.elim0).le (by simp)
  | succ ℓ ih =>
    have cons : Computes B (fun x : Mat R g d × (Fin ℓ → Mat R g d) => (Fin.cons x.1 x.2 : Fin (ℓ + 1) → Mat R g d)) _ :=
      Computes.array (c := 0) (Fin.cases Computes.id.fst fun i => Computes.congr (Computes.id.snd.get (i := i)) (by simp))
    have F : Computes B (fun x : Mat R d d × Mat R g d => x.1) 0 := Computes.id.fst
    have program := Program.call₂ cons Computes.id.snd (Program.call₂ ih F (Computes.id.snd.mulMat F))
    exact Computes.congr (program.le (by cost)) fun x =>
      funext (Fin.cases (by simp) fun i => by simp [pow_succ', Matrix.mul_assoc])

theorem horner_program (ℓ : ℕ) :
    Computes B (fun x : (Mat R d d × Mat R d d) × Mat R g d × (Fin ℓ → Mat R d g) => horner x.1.1 x.1.2 ℓ x.2.1 x.2.2)
      ((ℓ + 1) * (6 * (g + 1) * (d + 1) ^ 2 + ℓ)) := by
  induction ℓ with
  | zero => exact (Computes.const (y := ((0, 0) : Mat R d d × Mat R d g))).le (by cost)
  | succ ℓ ih =>
    refine Program.congr (f := fun x => do
      let rest ← pure (horner x.1.1 x.1.2 ℓ (x.2.1 * x.1.1) fun i => x.2.2 i.succ)
      pure (rest.1 + rest.2 * x.2.1, x.2.2 0 + x.1.2 * rest.2)) ?_ fun _ => by rw [pure_bind]; rfl
    wire [ih]; cost

/-- The steps, apart from the elimination. -/
def sylvesterSteps (d g ℓ : ℕ) : ℕ := (ℓ + 1) * (10 * (g + 1) * (d + 1) ^ 2 + 2 * ℓ)

theorem sylvester_program {c : ℕ} (inverseProgram : Computes B inverse c) :
    Computes B (fun x : (Mat R d d × Mat R d d) × Mat R g d × Mat R d d => sylvester inverse x.1.1 x.1.2 x.2.1 x.2.2)
      (c + sylvesterSteps d g ℓ) := by
  have stacked : Computes B (fun P : Fin ℓ → Mat R g d => of fun (row : Fin ℓ × Fin g) y => P row.1 row.2 y) _ :=
    Computes.matrix fun _ _ => Computes.id.get.entry
  have krylovProgram : Computes B (fun x : Mat R d d × Mat R g d => krylov ℓ x.1 x.2) _ :=
    Program.call stacked (powers_program ℓ)
  refine Program.congr (f := fun x => do
    let Z ← pure (x.2.2 * inverse (krylov ℓ x.1.1 x.2.1))
    pure (horner x.1.1 x.1.2 ℓ x.2.1 fun i => of fun a y => Z a (i, y))) ?_ fun _ => by rw [pure_bind]; rfl
  unfold sylvesterSteps
  wire [krylovProgram, horner_program (B := B) (R := R) (d := d) (g := g) ℓ, inverseProgram]; cost

end
end Toolkit.SymmetricBlocks
