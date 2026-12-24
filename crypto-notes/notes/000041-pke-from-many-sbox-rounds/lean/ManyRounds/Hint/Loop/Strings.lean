import Foundations.Math.Sizes
import Foundations.Prob.Padding
import ManyRounds.Hint.Dialogue

/-! # Spaces of strings, and strings that depend on the answers -/

noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical

/-- A type whose elements are all the strings of some length. -/
structure Space : Type 1 where
  carrier : Type
  [bits : Bits carrier] [group : AddCommGroup carrier] [linear : LinearBits carrier] [finite : Finite carrier]

instance : CoeSort Space Type := ⟨Space.carrier⟩
attribute [instance] Space.bits Space.group Space.linear Space.finite

variable {X : Type} [Bits X] [AddCommGroup X] [LinearBits X] {n E : ℕ}

theorem ofBits_bits (x : X) : ofBits X id (bits x) = x :=
  Faithful.inj (funext fun i => bit_ofBits id (bits x) i)

variable (X) in
theorem exists_generator [Finite X] (generators : HasGenerators n E) (short : len X ≤ 2 ^ E) :
    ∃ G : V n → X, HasCirc G (len X * n ^ 2) ∧ Pseudorandom (2 ^ E) (1 / 2 ^ E) G := by
  obtain ⟨G, circuit, secure⟩ := generators _ short
  let e : Idx X ≃ Fin (len X) := Fintype.equivFinOfCardEq card_idx
  exact ⟨fun k => ofBits X e (G k), (isProj_ofBits e).comp_circ circuit,
    secure.map_proj (isProj_ofBits e) (law_ofBits e.injective)⟩

variable {Q A : Type}

/-- Take k at the questions whose answer in ζ is yes, and k' at the others. -/
def onYes (ζ : Q → F2) (k k' : Q → A) : Q → A := fun e => if ζ e = 1 then k e else k' e

theorem onYes_onYes (ζ : Q → F2) (k k' k'' : Q → A) : onYes ζ (onYes ζ k k') k'' = onYes ζ k k'' := by
  funext e
  by_cases h : ζ e = 1 <;> simp only [onYes, h, ite_true, ite_false]

variable [Fintype Q]

/-- The number of answers yes. -/
def weight (ζ : Q → F2) : Fin (Fintype.card Q + 1) :=
  ⟨#(univ.filter fun e => ζ e = 1), Nat.lt_succ_of_le (card_le_univ _)⟩

abbrev Count (Q : Type) [Fintype Q] : Type := Fin (Fintype.card Q + 1) → F2

/-- The same number in unary. -/
def unary (ζ : Q → F2) : Count Q := fun w => bitOf (#(univ.filter fun e => ζ e = 1) = w.val)

theorem unary_eq_one {ζ : Q → F2} {w : Fin (Fintype.card Q + 1)} : unary ζ w = 1 ↔ weight ζ = w :=
  bitOf_eq_one.trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

end ManyRounds.Loop
