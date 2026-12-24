import PathHiding.Definitions.Obfuscators
import PathHiding.FunctionalEncryption.Basic

/-!
# The truth table as a square

This is the obfuscator of Bitansky, Nishimaki, Passelègue and Wichs. The two halves of an input name a row and a column.
Each row gets a ciphertext that holds the description, and each column gets functional keys that run the description. So
the number of keys and ciphertexts is about the square root of the number of entries.
-/

noncomputable section
namespace PathHiding.FunctionalEncryption
open Complexity Cryptography

variable {l s τ q : ℕ} {ε : ℝ} {MK FK C : Type}

/-- The names of the rows, and of the columns. If `l` is odd, the last bit of a column's name is not used. -/
abbrev Side (l : ℕ) : Type := Str ((l + 1) / 2)

def row (z : Str l) : Side l := fun i => z ⟨i, by omega⟩

def column (z : Str l) : Side l := fun i => if h : i + (l + 1) / 2 < l then z ⟨i + (l + 1) / 2, h⟩ else 0

/-- The input in row `x` and column `y`. -/
def cell (x y : Side l) : Str l := fun i => if h : i < (l + 1) / 2 then x ⟨i, h⟩ else y ⟨i - (l + 1) / 2, by omega⟩

theorem cell_row_column (z : Str l) : cell (row z) (column z) = z := funext fun i => by
  by_cases h : i < (l + 1) / 2
  · exact dite_eq_left h
  · simp only [cell, column, dite_eq_right h, Nat.sub_add_cancel (not_lt.1 h), dite_eq_left i.2]

/-- A message for each description and row, and a circuit for each column and output bit, which together give an entry. -/
structure Square (l s τ : ℕ) where
  message : Description l s → Side l → Str τ
  circuit : Side l × Fin s → Gates (Fin τ) Unit τ
  run : ∀ c x y i, (circuit (y, i)).run (message c x) () = c.run (cell x y) i

namespace Square
variable (Q : Square l s τ) (F : FunctionalEncryption τ MK FK C)

/-- The keys for the column `x`, and the ciphertext for the row `x`. -/
def piece (c : Description l s) (k : MK) (x : Side l) : Law ((Fin s → FK) × C) :=
  (Law.pi fun i => F.keyGen k (Q.circuit (x, i))).prod (F.enc k (Q.message c x))

/-- The obfuscation consists of all the pieces, under a fresh master key. -/
def obf (c : Description l s) : Law (Side l → (Fin s → FK) × C) := F.setup.bind fun k => Law.pi (Q.piece F c k)

/-- The keys of the input's column decrypt the ciphertext of its row. -/
def eval (Θ : Side l → (Fin s → FK) × C) (z : Str l) : Str s := fun i => F.dec ((Θ (column z)).1 i) (Θ (row z)).2

theorem obf_eq_publish (c : Description l s) :
    Q.obf F c = (F.publish Q.circuit (Q.message c)).map fun p x => (fun i => p.1 (x, i), p.2 x) := by
  rw [publish, Law.bind_map]
  refine congrArg F.setup.bind (funext fun k => ?_)
  unfold piece
  rw [Law.pi_prod, Law.pi_uncurry fun j => F.keyGen k (Q.circuit j)]
  rfl

variable {F}

theorem correct (h : F.Correct) (c : Description l s) {Θ} (hΘ : Θ ∈ (Q.obf F c).support) : eval F Θ = c.run := by
  obtain ⟨k, hk, hΘ⟩ := Law.mem_support_bind.1 hΘ
  have parts (x : Side l) := Law.mem_support_prod.1 (Law.mem_support_pi.1 hΘ x)
  funext z i
  rw [eval, h k hk _ _ _ (Law.mem_support_pi.1 (parts (column z)).1 i) _ (parts (row z)).2, Q.run, cell_row_column]

/-- Two descriptions of one function have indistinguishable obfuscations, since they give the same results of decryption. -/
theorem hides [Bits FK] [Bits C] (h : F.Secure q ε) (few : 2 ^ l * (s + 1) ≤ q) {c c' : Description l s}
    (same : c.run = c'.run) : Q.obf F c ≈[q, ε] Q.obf F c' := by
  have side : Fintype.card (Side l) ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show (l + 1) / 2 ≤ l by omega)
  have pieces := (Nat.mul_le_mul_right (s + 1) side).trans few
  rw [mul_add] at pieces
  rw [obf_eq_publish, obf_eq_publish]
  refine (h.publish (by rw [Fintype.card_prod, Fintype.card_fin]; omega) (by omega) fun j x => funext fun _ =>
    (Q.run c x j.1 j.2).trans (same ▸ (Q.run c' x j.1 j.2).symm)).map_proj ?_
  exact .pi fun x => (IsProj.pi fun i => (IsProj.apply (x, i)).comp IsProj.id.fst).prodMk ((IsProj.apply x).comp IsProj.id.snd)

end Square
end PathHiding.FunctionalEncryption
