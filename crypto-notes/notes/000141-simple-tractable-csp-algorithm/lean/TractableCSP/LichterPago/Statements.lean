import TractableCSP.Definitions

/-!
# Why every partial solution is fixed in turn: the statements (Section 2.2)

The instance of Lichter and Pago says "either these equations hold modulo 2, or those hold modulo 3".
-/

noncomputable section
namespace TractableCSP.LichterPago
open Finset

/-- A linear equation modulo p in three unknowns: its coefficients and its right side. -/
abbrev Equation (p : ℕ) := (Fin 3 → ZMod p) × ZMod p

/-- A system imposes equations on triples of its n variables. -/
abbrev System (p n : ℕ) := List (Equation p × (Fin 3 → Fin n))

variable {p n n₂ n₃ : ℕ}

def Holds (e : Equation p) (x : Fin 3 → ZMod p) : Prop := ∑ j, e.1 j * x j = e.2

def Solvable (X : System p n) : Prop := ∃ s : Fin n → ZMod p, ∀ e ∈ X, Holds e.1 fun j => s (e.2 j)

/-- The seven values: the two fields, and for each a value `none`, which means "off". -/
abbrev Value := Option (ZMod 2) ⊕ Option (ZMod 3)

/-- An equation is also satisfied when its three variables are off. -/
def holdsOrOff (side : Option (ZMod p) → Value) (e : Equation p) : Set (Fin 3 → Value) :=
  {t | (∃ x, Holds e x ∧ ∀ j, t j = side (some (x j))) ∨ ∀ j, t j = side none}

/-- Of a variable modulo 2 and a variable modulo 3, exactly one is off. -/
def link : Set (Fin 2 → Value) := {t | ∃ a b, t 0 = .inl a ∧ t 1 = .inr b ∧ (a = none ↔ b ≠ none)}

/-- Some numbering of the equations. -/
def number := Fintype.equivFin (Equation 2 ⊕ Equation 3)

/-- The language. Its relation 0 is the link, and the others are the equations. -/
def orLanguage : ConstraintLanguage Value where
  size := Fintype.card (Equation 2 ⊕ Equation 3) + 1
  arity := Fin.cases 2 fun _ => 3
  rel := Fin.cases link fun i => Sum.elim (holdsOrOff .inl) (holdsOrOff .inr) (number.symm i)

/-- The instance "X₂ or X₃": both systems, and a link from every variable of one to every variable of the other. -/
def either (X₂ : System 2 n₂) (X₃ : System 3 n₃) : Instance orLanguage (Fin n₂ ⊕ Fin n₃) :=
  X₂.map (fun e => ⟨(number (.inl e.1)).succ, fun j => .inl (e.2 j)⟩) ++
  X₃.map (fun e => ⟨(number (.inr e.1)).succ, fun j => .inr (e.2 j)⟩) ++
  (univ : Finset (Fin n₂ × Fin n₃)).toList.map fun (u, v) => ⟨(0 : Fin (_ + 1)), ![.inl u, .inr v]⟩

/-- The language is tractable. -/
def IsTractable : Prop := Tractable orLanguage

/-- **Equations as a final check are fooled.** At every level there are two unsolvable systems whose instance has no
solution, but has a k-consistent family of partial solutions on which the equations are solvable, as long as nothing is
fixed. They are solvable over every ring, so over the integers and modulo each prime. -/
def FinalCheckFooled : Prop :=
  ∀ k, ∃ (n₂ n₃ : ℕ) (X₂ : System 2 n₂) (X₃ : System 3 n₃), ¬ Solvable X₂ ∧ ¬ Solvable X₃ ∧ ¬ HasSolution (either X₂ X₃) ∧
    ∃ Z ⊆ partialSolutions k (either X₂ X₃), Z.Nonempty ∧ (∀ z ∈ Z, Consistent k Z z) ∧
      ∀ (Λ : Type) [CommRing Λ], Extendable Λ k Z fun _ => none

/-- **The algorithm is not fooled.** It rejects every such instance as early as level 4. -/
def NotFooled : Prop :=
  ∀ (n₂ n₃ : ℕ) (X₂ : System 2 n₂) (X₃ : System 3 n₃), ¬ Solvable X₂ → ¬ Solvable X₃ →
    ∀ k d, 4 ≤ k → 3 ≤ d → ¬ Accepts k d (either X₂ X₃)

end TractableCSP.LichterPago
