import QuantumIdealCipher.Definitions.Ciphers
import Shared.Complexity.Math.Counting

/-! # Cutting a word in two -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
variable {m o c : ℕ}

theorem orZero_of_lt {j : ℕ} (x : Word m) (lt : j < m) : orZero x j = x ⟨j, lt⟩ := dite_eq_left lt

/-- The first `o` bits. -/
def outerPart (s : Word (o + c)) : Word o := fun j => s (j.castAdd c)

/-- The last `c` bits. -/
def innerPart (s : Word (o + c)) : Word c := fun j => s (j.natAdd o)

@[simp] theorem outerPart_append (x : Word o) (y : Word c) : outerPart (Fin.append x y) = x :=
  funext (Fin.append_left x y)

@[simp] theorem innerPart_append (x : Word o) (y : Word c) : innerPart (Fin.append x y) = y :=
  funext (Fin.append_right x y)

@[simp] theorem append_parts (s : Word (o + c)) : Fin.append (outerPart s) (innerPart s) = s :=
  Fin.append_castAdd_natAdd

theorem append_add (x x' : Word o) (y y' : Word c) :
    Fin.append x y + Fin.append x' y' = Fin.append (x + x') (y + y') :=
  funext (Fin.addCases (by simp) (by simp))

end QuantumIdealCipher
