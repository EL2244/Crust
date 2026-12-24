import OilAndVinegar.Background.FieldCoins
import OilAndVinegar.Background.Matrices
import OilAndVinegar.Definitions.Construction

/-!
# Inside the tiles and across them (Section 2.2)

Alice's operator acts on the first factor of a Kronecker product and Bob's on the second. So the two commute, and each
multiplies the rank of the whole matrix by at most six.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Matrix Kronecker

section Algebra
variable {F S T S' T' P G Color : Type} [Field F] [Fintype S] [Fintype S']

@[simp] theorem mosaic_apply (pattern : G → G → Color) (Y : Color → Matrix P P F) (r c : P × G) :
    mosaic pattern Y r c = Y (pattern r.2 c.2) r.1 c.1 := rfl

theorem mosaic_add (pattern : G → G → Color) (Y Y' : Color → Matrix P P F) :
    mosaic pattern (Y + Y') = mosaic pattern Y + mosaic pattern Y' := rfl

/-- On a mosaic, Alice's operator has one input for each color, and the result is a mosaic in the same pattern. -/
theorem insideTiles_mosaic (f : Operator F S T) (pattern : G → G → Color) (Y : Color → Matrix S S F) :
    insideTiles f (mosaic pattern Y) = mosaic pattern fun c => f.apply (Y c) := rfl

theorem insideTiles_eq [Fintype G] [DecidableEq G] (f : Operator F S T) (U : Tiled F S G) :
    insideTiles f U = ∑ i, ((f i).1 ⊗ₖ (1 : Matrix G G F)) * U * ((f i).2 ⊗ₖ (1 : Matrix G G F)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [insideTiles, Operator.apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem acrossTiles_eq [Fintype P] [DecidableEq P] (f : Operator F S T) (U : Tiled F P S) :
    acrossTiles f U = ∑ i, ((1 : Matrix P P F) ⊗ₖ (f i).1) * U * ((1 : Matrix P P F) ⊗ₖ (f i).2) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [acrossTiles, Operator.apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.one_apply]

theorem insideTiles_add [Fintype G] (f : Operator F S T) (U V : Tiled F S G) :
    insideTiles f (U + V) = insideTiles f U + insideTiles f V := by
  classical
  simp only [insideTiles_eq, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem acrossTiles_add [Fintype P] (f : Operator F S T) (U V : Tiled F P S) :
    acrossTiles f (U + V) = acrossTiles f U + acrossTiles f V := by
  classical
  simp only [acrossTiles_eq, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

variable [Fintype T] [Fintype T']

/-- **The two operators commute** (Figure 1). -/
theorem insideTiles_acrossTiles (fA : Operator F S T) (fB : Operator F S' T') (U : Tiled F S S') :
    insideTiles fA (acrossTiles fB U) = acrossTiles fB (insideTiles fA U) := by
  classical
  simp only [insideTiles_eq, acrossTiles_eq, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **An operator keeps rank low.** -/
theorem Operator.rank_apply_le (f : Operator F S T) (X : Matrix S S F) : (f.apply X).rank ≤ 6 * X.rank := calc
  _ ≤ ∑ i, ((f i).1 * X * (f i).2).rank := rank_sum_le ..
  _ ≤ ∑ _i : Fin 6, X.rank := Finset.sum_le_sum fun i _ => rank_mul_mul_le ..
  _ = _ := by simp

theorem rank_insideTiles_le [Fintype G] (f : Operator F S T) (U : Tiled F S G) : (insideTiles f U).rank ≤ 6 * U.rank := by
  classical
  rw [insideTiles_eq]
  exact Operator.rank_apply_le (fun i => ((f i).1 ⊗ₖ 1, (f i).2 ⊗ₖ 1)) U

theorem rank_acrossTiles_le [Fintype P] (f : Operator F S T) (U : Tiled F P S) : (acrossTiles f U).rank ≤ 6 * U.rank := by
  classical
  rw [acrossTiles_eq]
  exact Operator.rank_apply_le (fun i => (1 ⊗ₖ (f i).1, 1 ⊗ₖ (f i).2)) U

end Algebra

/-! ## All of these take polynomial time -/

section Time
variable {α F : Type} {e : α → Tree} [Field F] [Fintype F] [Coded F] {S T G Color : α → Type}
  [∀ a, Fintype (S a)] [∀ a, Coded (S a)] [∀ a, Fintype (T a)] [∀ a, Coded (T a)] [∀ a, Fintype (G a)] [∀ a, Coded (G a)]
  [∀ a, Finite (Color a)] [∀ a, Coded (Color a)] {f : ∀ a, Operator F (S a) (T a)}

@[ptime] theorem ptime_apply {X : ∀ a, Matrix (S a) (S a) F} (hS : Listed e S) (hT : Listed e T) (hf : PTime e f)
    (hX : PTime e X) : PTime e fun a => (f a).apply (X a) := by
  polytime

@[ptime] theorem ptime_insideTiles {U : ∀ a, Tiled F (S a) (G a)} (hS : Listed e S) (hT : Listed e T) (hG : Listed e G)
    (hf : PTime e f) (hU : PTime e U) : PTime e fun a => insideTiles (f a) (U a) := by
  polytime

@[ptime] theorem ptime_acrossTiles {U : ∀ a, Tiled F (G a) (S a)} (hS : Listed e S) (hT : Listed e T) (hG : Listed e G)
    (hf : PTime e f) (hU : PTime e U) : PTime e fun a => acrossTiles (f a) (U a) := by
  polytime

omit [Field F] [Fintype F] in
@[ptime] theorem ptime_mosaic {pattern : ∀ a, G a → G a → Color a} {Y : ∀ a, Color a → Matrix (S a) (S a) F}
    (hS : Listed e S) (hG : Listed e G) (h : PTime e pattern) (hY : PTime e Y) :
    PTime e fun a => mosaic (pattern a) (Y a) := by
  polytime

end Time
end OilAndVinegar
