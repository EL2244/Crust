import OneWayActions.Definitions.LinearGroups
import OneWayActions.Actions.Encoded
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! # Matrices over a fixed finite field have polynomial length -/

noncomputable section
namespace OneWayActions.LinearGroups
open Complexity MatrixGroups Shared

/-- A family of towers, from any polynomial bound on the length of a position and on the loss. -/
@[reducible] def towersOf {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (tower : ∀ n, Tower (Ω n)) (length : ℕ → ℕ)
    (card_le : ∀ n, Nat.card (Ω n) ≤ 2 ^ length n) (bounded : PolyBounded fun n => length n + (tower n).loss) :
    Towers Ω where
  tower := tower
  degree := bounded.choose
  card_le n := (card_le n).trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (bounded.choose_spec n)))
  loss_le n := (Nat.le_add_left _ _).trans (bounded.choose_spec n)

theorem card_matrix_le (F : Type) [Fintype F] (n : ℕ) : Nat.card (Matrix (Fin n) (Fin n) F) ≤ 2 ^ (Fintype.card F * n * n) :=
  calc Nat.card (Fin n → Fin n → F) = (Fintype.card F ^ n) ^ n := by simp
    _ ≤ ((2 ^ Fintype.card F) ^ n) ^ n := by gcongr; exact Nat.lt_two_pow_self.le
    _ = _ := by rw [pow_mul, pow_mul]

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] (faithful : (bitsOf : F → _).Injective)
include faithful

theorem short_generalLinear : HasShortElements fun n => GL (Fin n) F where
  code := .of_codes (β := fun n => Matrix (Fin n) (Fin n) F) (by ptime) (fun _ => Units.val) fun _ _ => rfl
  bits := by
    show PolyBounded fun n => len (Matrix (Fin n) (Fin n) F)
    simp only [len_matrix, Fintype.card_fin]
    fun_prop
  faithful n :=
    have := bitsOf_injective_iff.1 faithful
    ⟨(Faithful.inj (α := Matrix (Fin n) (Fin n) F)).comp Units.val_injective⟩

theorem short_specialLinear : HasShortElements fun n => SL(n, F) where
  code := (short_generalLinear faithful).code.of_codes (fun _ g => g.toGL) fun _ _ => rfl
  bits := (short_generalLinear faithful).bits
  faithful n := ⟨((short_generalLinear faithful).faithful n).inj.comp Matrix.SpecialLinearGroup.toGL_injective⟩

theorem short_triples : HasShortElements fun n => Fin 3 → GL (Fin n) F where
  code := .pi (by ptime) ((short_generalLinear faithful).code.pull Sigma.fst ptree_ext)
  bits := by
    have := (short_generalLinear faithful).bits
    simp only [len_fun]
    fun_prop
  faithful n := have := (short_generalLinear faithful).faithful n; inferInstance

end OneWayActions.LinearGroups
