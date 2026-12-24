import DecodingToLWE.Preliminaries.Programs.Model
import Shared.Complexity.Circuit.Boolean
import Shared.Cryptography.Spaces

/-! # Data that both programs and circuits can read

A program sees a residue as one cell, and a circuit sees its binary digits. The two views can be converted into each other by
tables, as long as each cell has only polynomially many values. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography

/-- `UnarySize X s`: the type `X` is built by pairs and arrays from cells that their bits determine. Written in
unary, with one wire for each cell and each of its values, it takes at most `s` wires. -/
inductive UnarySize : (X : Type) → [Layout X] → [Bits X] → ℕ → Prop
  | cell (A : Type) [Fintype A] [Nonempty A] [Bits A] [Faithful A] : len A ≤ Fintype.card A → UnarySize A (Fintype.card A)
  | prod {X Y s t} [Layout X] [Bits X] [Layout Y] [Bits Y] : UnarySize X s → UnarySize Y t → UnarySize (X × Y) (s + t)
  | array {X s} (ι : Type) [Fintype ι] [Layout X] [Bits X] : UnarySize X s → UnarySize (ι → X) (Fintype.card ι * (s + 1))

namespace UnarySize
variable {X : Type} [Layout X] [Bits X] {s : ℕ}

theorem bool : UnarySize Bool 2 := cell Bool (by simp)

/-- A residue modulo the numeral 2, which is one bit. -/
theorem f2 : UnarySize F2 2 := by simpa only [ZMod.card] using cell F2 (by simp [ZMod.card])

/-- A residue modulo `q`, which circuits read in binary. -/
theorem zmod (q : ℕ) [NeZero q] : UnarySize (ZMod q) q := by
  simpa only [ZMod.card] using cell (ZMod q)
    ((Nat.card_fin _).trans_le ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (ZMod.card q).ge))

theorem matrix (m n : Type) [Fintype m] [Fintype n] (h : UnarySize X s) :
    UnarySize (Matrix m n X) (Fintype.card m * (Fintype.card n * (s + 1) + 1)) := (h.array n).array m

/-- A matrix and a right-hand side. -/
theorem samples (m n : Type) [Fintype m] [Fintype n] (h : UnarySize X s) :
    UnarySize (Matrix m n X × (m → X)) (Fintype.card m * (Fintype.card n * (s + 1) + 1) + Fintype.card m * (s + 1)) :=
  (h.matrix m n).prod (h.array m)

theorem len_le (h : UnarySize X s) : len X ≤ s := by
  induction h with
  | cell _ le => exact le
  | prod _ _ a b => rw [len_prod]; omega
  | array ι _ a => rw [len_fun]; exact Nat.mul_le_mul_left _ (by omega)

theorem faithful (h : UnarySize X s) : Faithful X := by induction h <;> infer_instance

theorem nonempty (h : UnarySize X s) : Nonempty X := by induction h <;> infer_instance

end UnarySize
end DecodingToLWE
