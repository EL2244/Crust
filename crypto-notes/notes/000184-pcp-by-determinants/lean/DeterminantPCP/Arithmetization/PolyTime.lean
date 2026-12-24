import DeterminantPCP.Arithmetization.Identity
import Shared.Complexity.PolyTime.Calculus.Blocks
import Shared.Complexity.PolyTime.Search.Determinant
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# The identity is computed in polynomial time

The cube has logarithmic dimension, so it has polynomially many points and polynomially many principal minors.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-- Polynomially many wires can be named by points of a cube of logarithmic dimension. -/
theorem exists_names {α : Type} {e : α → Tree} {U : α → Type} [∀ a, Coded (U a)] [∀ a, Finite (U a)] (hU : Listed e U) :
    ∃ (s : α → ℕ) (name : ∀ a, U a → Finset (Fin (s a))), PTime e s ∧ PTime e name ∧
      (∀ a, s a = (Nat.card (U a)).log2 + 1) ∧ (PBound e fun a => 2 ^ s a) ∧ ∀ a, Function.Injective (name a) := by
  have hn : PTime e fun a => Nat.card (U a) := by polytime
  let s (a : α) := (Nat.card (U a)).log2 + 1
  have hs : PTime e s := by polytime
  have logarithmic : PBound e fun a => 2 ^ s a :=
    ((hn.pbound.two_pow_of_le_log 1 fun a => (one_mul _).ge).mul (.const 2)).of_le fun a => (pow_succ ..).le
  have points : Listed e fun a => Finset (Fin (s a)) := .finset (by polytime) (by simpa using logarithmic)
  obtain ⟨name, hname⟩ := hU.exists_embedding points fun a => by simpa using (@Nat.lt_log2_self (Nat.card (U a))).le
  exact ⟨s, fun a w => name a w, hs, hname, fun _ => rfl, logarithmic, fun a => (name a).injective⟩

/-- The verifier can tabulate its functions, since each is a combination of polynomially many determinants. -/
theorem ptime_identity {F α : Type} [Field F] [Fintype F] [Coded F] {e : α → Tree} {σ κ E U : α → Type}
    [∀ a, Coded (σ a)] [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)]
    [∀ a, Coded (E a)] [∀ a, Fintype (E a)] [∀ a, Coded (U a)] [∀ a, Finite (U a)]
    (hσ : Listed e σ) (hκ : Listed e κ) (points : Listed e fun a => σ a ⊕ κ a → F)
    (corners : Listed e fun a => Finset (σ a × Fin 3)) {B : ∀ a, σ a × σ a → κ a → F} (hB : PTime e B)
    (Q : ∀ a, Equations F (E a) (U a)) (unknown : PTime e fun a => (Q a).unknown)
    (coefficient : PTime e fun a => (Q a).coefficient) {name : ∀ a, U a → Finset (σ a)} (hname : PTime e name) :
    (PTime e fun a => (identity (B a) (Q a) (name a)).P) ∧ PTime e fun a => (identity (B a) (Q a) (name a)).Z := by
  have hE := unknown.listed
  have triples := points.piConst (Fin 3)
  have table : PTime e fun a T S => coefficientAt (Q a) (name a) T S := by polytime
  have matrix : PTime e fun a M => blockMatrix (B a) M := by polytime
  exact ⟨show PTime e fun a M T => extension (coefficientAt (Q a) (name a) T) (blockMatrix (B a) M) by polytime,
    show PTime e fun a (M : Fin 3 → σ a ⊕ κ a → F) k => cubeEquation M k by polytime⟩

theorem ptime_source {α : Type} {e : α → Tree} {n s : α → ℕ} {g : ∀ a, Fin (s a)} {w : ∀ a, Wire (n a) (s a)}
    (hg : PTime e g) (hw : PTime e w) : PTime e fun a => source (g a) (w a) := by
  polytime

/-- The equations are read off from the circuit, gate by gate. -/
theorem ptime_unknown (F : Type) [Field F] {α : Type} {e : α → Tree} {n s : α → ℕ} (C : ∀ a, Gates (Fin (n a)) Unit (s a))
    (hn : PTime e n) (hs : PTime e s) (left : PTime e fun a => (C a).left) (right : PTime e fun a => (C a).right)
    (out : PTime e fun a => (C a).out ()) : PTime e fun a => (equations F (C a)).unknown := by
  simp only [equations]
  polytime [ptime_source]

theorem ptime_coefficient (F : Type) [Field F] [Fintype F] [Coded F] :
    PTime enc fun C : BooleanCircuit => (equations F C.2.2).coefficient := by
  have gate : PolyTime (gateEquation : _ → Fin 5 → F) :=
    (PTime.constCases (f := fun op _ => gateEquation op) (i := fun op => op) (fun _ => .const _) (by polytime)).polyTime
  simp only [equations]
  generalize (gateEquation : _ → Fin 5 → F) = table at gate
  polytime

end DeterminantPCP
