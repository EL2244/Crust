import DeterminantPCP.Verifier.Identity

/-!
# From a circuit to quadratic equations

There is an unknown and an equation for each wire, and one more equation for the output. Each equation is attached to its own
triple of unknowns. Over any field, they have a solution exactly when the circuit is satisfiable (Section 8.1).
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-- Equations, indexed by `E`, in unknowns indexed by `U`. Each involves three unknowns, and has the form
`c₀ a₁ a₂ + c₁ a₁ + c₂ a₂ + c₃ a₃ + c₄ = 0`. -/
structure Equations (F E U : Type) : Type where
  unknown : E → Fin 3 → U
  coefficient : E → Fin 5 → F

variable {F : Type} [Field F]

def Equations.SolvedBy {E U : Type} (Q : Equations F E U) (a : U → F) : Prop :=
  ∀ e, ∑ T, Q.coefficient e T * ∏ b ∈ term T, a (Q.unknown e b) = 0

/-- A wire is an input, a constant or a gate. -/
abbrev Wire (n s : ℕ) : Type := Fin n ⊕ F2 ⊕ Fin s

variable {n s : ℕ}

/-- A bit, as an element of the field. -/
def bit (b : F2) : F := if b = 1 then 1 else 0

/-- The wire that the gate `g` really reads. By convention, a gate that does not precede it counts as the constant 0. -/
def source (g : Fin s) : Wire n s → Wire n s
  | .inr (.inr g') => if g' < g then .inr (.inr g') else .inr (.inl 0)
  | .inr (.inl b) => .inr (.inl b)
  | .inl i => .inl i

/-- The coefficients of the equation `op (a₁, a₂) - a₃ = 0`. -/
def gateEquation (op : F2 → F2 → F2) : Fin 5 → F :=
  ![bit (op 1 1) - bit (op 1 0) - bit (op 0 1) + bit (op 0 0), bit (op 1 0) - bit (op 0 0), bit (op 0 1) - bit (op 0 0),
    -1, bit (op 0 0)]

variable (F) in
/-- The equations say that inputs are bits, that constants and gates have their values, and that the output is 1. -/
def equations (C : Gates (Fin n) Unit s) : Equations F (Option (Wire n s)) (Wire n s) where
  unknown
    | some (.inl i) => fun _ => .inl i
    | some (.inr (.inl b)) => fun _ => .inr (.inl b)
    | some (.inr (.inr g)) => ![source g (C.left g), source g (C.right g), .inr (.inr g)]
    | none => ![C.out (), .inr (.inl 0), .inr (.inl 1)]
  coefficient
    | some (.inl _) => ![1, 0, 0, -1, 0]
    | some (.inr (.inl b)) => ![0, 0, 0, -1, bit b]
    | some (.inr (.inr g)) => gateEquation (C.op g)
    | none => ![0, -1, 0, 0, 1]

variable (C : Gates (Fin n) Unit s)

theorem equations_injective : Function.Injective (equations F C).unknown := by
  intro e e' same
  have second := congrFun same 1
  have third := congrFun same 2
  clear same
  rcases e with _ | i | b | g <;> rcases e' with _ | i' | b' | g' <;> simp [equations] at second third ⊢ <;>
    subst_vars <;> simp_all

theorem sum_terms (c : Fin 5 → F) (a : Fin 3 → F) :
    ∑ T, c T * ∏ b ∈ term T, a b = c 0 * (a 0 * a 1) + c 1 * a 0 + c 2 * a 1 + c 3 * a 2 + c 4 := by
  simp [Fin.sum_univ_succ, term, add_assoc]

/-- When its arguments are bits, the equation of a gate says what it should. -/
theorem gateEquation_iff (op : F2 → F2 → F2) {a : Fin 3 → F} {x y : F2} (hx : a 0 = bit x) (hy : a 1 = bit y) :
    ∑ T, gateEquation op T * ∏ b ∈ term T, a b = 0 ↔ a 2 = bit (op x y) := by
  have bits : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  have zero : (bit 0 : F) = 0 := by simp [bit]
  have one : (bit 1 : F) = 1 := by simp [bit]
  have : ∑ T, gateEquation op T * ∏ b ∈ term T, a b = bit (op x y) - a 2 := by
    rcases bits x with rfl | rfl <;> rcases bits y with rfl | rfl <;>
      simp [sum_terms, gateEquation, hx, hy, zero, one] <;> ring
  rw [this, sub_eq_zero, eq_comm]

/-- The value on a wire, for the input `x`. -/
def wireValue (x : Fin n → F2) (w : Wire n s) : F2 := w.elim x (Sum.elim id (C.value x))

theorem wireValue_gate (x : Fin n → F2) (g : Fin s) : wireValue C x (.inr (.inr g)) =
    C.op g (wireValue C x (source g (C.left g))) (wireValue C x (source g (C.right g))) := by
  have read (w : Wire n s) :
      wireValue C x (source g w) = w.elim x (Sum.elim id fun g' => if g' < g then C.value x g' else 0) := by
    rcases w with i | b | g'
    exacts [rfl, rfl, by by_cases h : g' < g <;> simp [source, wireValue, h]]
  rw [read, read, show wireValue C x (.inr (.inr g)) = C.value x g from rfl, Gates.value]

/-- The values on the wires solve the equations, if the circuit accepts. -/
theorem equations_solvedBy {x : Fin n → F2} (accepts : C.run x () = 1) :
    (equations F C).SolvedBy fun w => bit (wireValue C x w) := by
  rintro (_ | i | b | g)
  · simp [sum_terms, equations, show wireValue C x (C.out ()) = 1 from accepts, bit]
  · by_cases h : wireValue C x (.inl i) = 1 <;> rw [sum_terms] <;> simp [equations, bit, h]
  · rw [sum_terms]
    simp [equations, wireValue]
  · exact (gateEquation_iff _ rfl rfl).2 (congrArg bit (wireValue_gate C x g))

/-- Every solution consists of the values on the wires for some accepted input. -/
theorem satisfiable_of_solvedBy {a : Wire n s → F} (solved : (equations F C).SolvedBy a) : ∃ x, C.run x () = 1 := by
  have expanded (e) := (sum_terms _ _).symm.trans (solved e)
  have inputs (i : Fin n) : ∃ b, a (.inl i) = bit b := by
    have : a (.inl i) * a (.inl i) + -a (.inl i) = 0 := by simpa [equations] using expanded (some (.inl i))
    rcases mul_eq_zero.1 (show a (.inl i) * (a (.inl i) - 1) = 0 by linear_combination this) with h | h
    exacts [⟨0, by simpa [bit]⟩, ⟨1, by simpa [bit] using sub_eq_zero.1 h⟩]
  choose x hx using inputs
  have constants (b : F2) : a (.inr (.inl b)) = bit b := by
    simpa [equations, neg_add_eq_zero] using expanded (some (.inr (.inl b)))
  have gates (g : Fin s) : a (.inr (.inr g)) = bit (wireValue C x (.inr (.inr g))) := by
    induction g using WellFoundedLT.induction with
    | _ g earlier =>
      have read (w : Wire n s) : a (source g w) = bit (wireValue C x (source g w)) := by
        rcases w with i | b | g'
        · exact hx i
        · exact constants b
        · simp only [source]
          split_ifs with h
          exacts [earlier g' h, constants 0]
      rw [wireValue_gate]
      exact (gateEquation_iff (C.op g) (read (C.left g)) (read (C.right g))).1 (solved (some (.inr (.inr g))))
  have wires : ∀ w, a w = bit (wireValue C x w) := by
    rintro (i | b | g)
    exacts [hx i, constants b, gates g]
  have output : a (C.out ()) = 1 := by simpa [equations, neg_add_eq_zero] using expanded none
  exact ⟨x, show wireValue C x (C.out ()) = 1 by simpa [wires, bit] using output⟩

end DeterminantPCP
