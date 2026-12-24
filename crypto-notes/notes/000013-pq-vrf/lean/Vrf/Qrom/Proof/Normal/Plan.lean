import Vrf.Qrom.Statement.Checked
import Vrf.Qrom.Statement.Hide
/-! # Steps that the proofs on the outer hash share -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
/-- Private oracles and oracles beside an environment are one thing, and bounds on fixed tables hold in mixtures. -/
def Tabling : Prop := ∀ (Q Z α : Type) (R : Q → Type) (V : Z → Type) (E : Env Q R) (ν : (z : Z) → PMF (V z)),
  (∀ p : Prog _ (Two R V) α, (beside E (.random ν)).law p = E.law (aside ν p)) ∧ (Tabled E all → Tabled (beside E (.random ν)) all ∧
    (∀ p p' : Prog Q R α, (∀ g, fixed g p = fixed g p') → E.law p = E.law p') ∧
    ∀ (p p' p'' : Prog Q R Prop) (c : ℝ), 0 ≤ c →
      (∀ g, (fixed g p True).toReal ≤ (fixed g p' True).toReal + (fixed g p'' True).toReal + c) → E.Pr p ≤ E.Pr p' + E.Pr p'' + c)
/-- H′ read from a table Y at values, and from G elsewhere. -/
def overlay {Z J O En Y : Type} {V : Z → Type} (own : J → Option En) (val : En → Prog Z V (Option O)) :
    (c : Z ⊕ J × O) → Prog _ (Two V (Tables (J × O) En Y)) (Hash V (J × O) Y c)
  | .inl x => left (call x)
  | .inr z => (own z.1).elim (right (call (R := Tables _ En Y) (.inl z))) fun e => do
    if (← left (val e)) = some z.2 then right (call (R := Tables _ En Y) (.inr e)) else right (call (R := Tables _ En Y) (.inl z))
/-- This is again a random oracle. -/
def Overlay : Prop := ∀ (Z J O En Y α : Type) (V : Z → Type) (own : J → Option En) (val : En → Prog Z V (Option O)) (μ : PMF Y)
  (p : Prog _ (Hash V (J × O) Y) α) g, (∀ j j' e, own j = some e → own j' = some e → j = j') → (∀ e, NoDraw (val e)) →
  fixed g (aside (fun _ => μ) p) = fixed g (aside (fun _ => μ) (p.via (overlay own val)))
/-- The ideal game of the honest simulator, and the real game, from tests of values. -/
def Worlds : Prop := Each fun {_ _ Y _ _ S} W cell name μ E => ∀ A,
  (∀ any, (world E _ μ).Pr (((honest W Y cell name).game fun _ => μ).run A ()) =
    (probed W any).real E ((toChecks W cell name μ any false).run A)) ∧
  |(hashed S Y cell name).real (world E _ μ) A - (probed W true).real E ((toChecks W cell name μ true true).run A)| ≤ clashes name E
end Vrf.Qrom.Normal
