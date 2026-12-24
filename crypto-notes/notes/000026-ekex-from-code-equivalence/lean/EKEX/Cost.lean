import EKEX.Cost.RandomCodes

/-! # Counting classical gates

This module brings in all rules of the tactic `circuit`. The examples show what it finds. -/

noncomputable section
namespace EKEX
open Complexity Matrix LinearCode Geometry
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I]

attribute [circuit] keptBy Observers.hints

@[circuit] theorem Circuit.negateOn_eq (S : Finset I) (C : Code p I) :
    negateOn S C = ofGenerator (of fun i j => sign (j ∈ S) * echelon C i j) := Circuit.map_code C _

/-- Proves `Cheap K`. `cheap [f, h]` first unfolds `f` and rewrites with `h`. -/
syntax "cheap" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| cheap) => `(tactic| cheap [])
  | `(tactic| cheap [$ts,*]) => `(tactic| (constructor <;> unfold preparation <;> circuit [$ts,*]))

variable (size : Fintype.card I ≤ 2 ^ 14) {n : ℕ} (short : n ≤ 2 ^ 13)

example : HasCirc (fun x : Code p I × Equiv.Perm I => x.1.restrict ⇑x.2⁻¹) (2 ^ 60) := by circuit
example : HasCirc (fun x : Code p I × Code p I => dim (x.1 ⊓ x.2.dual) = 7 ∧ x.1 ≤ x.2) (2 ^ 62) := by circuit
example : HasCirc (fun r : Fin 117696 → ZMod p => decide (∑ i, lee (r i / 2) ≤ 1082502)) (2 ^ 52) := by circuit
example : HasCirc (fun x : Commitment p I × Option (I → ZMod p) => x.2.map (commit x.1.code)) (2 ^ 45) := by circuit
example : Samples (fun _ : Unit => noise p n 1186 12) (2 ^ 48) := by circuit
example : Samples (fun A : Finset I => shuffle A) (2 ^ 52) := by circuit
example : Samples (fun C : Code p (Fin 4 ⊕ Fin n) => randomFrame C 71) (2 ^ 66) := by circuit
example : Samples (fun _ : Unit => randomCode p (Fin n) 24) (2 ^ 66) := by circuit
example : Samples (fun x : Matrix I I (ZMod p) × (I → ZMod p) => uniformOn fun z => x.1 *ᵥ z = x.2) (2 ^ 64) := by circuit
example : Samples (fun z : Fin 4 ⊕ Fin n → ZMod 37 => law fun g : Mask n => g.apply z) (2 ^ 48) := by circuit
example : Cheap fun x : Finset I × Code p I => (isometryOn p x.1).map fun g : Isom p I => g • x.2 := by cheap

example (A S : Finset I) (pair : Fin 30 × Bool ↪ I) :
    Cheap fun U : Code p I => (shuffle A).map fun π => (keptBy pair U, keptBy pair (negateOn S (U.restrict π))) := by cheap

end EKEX
