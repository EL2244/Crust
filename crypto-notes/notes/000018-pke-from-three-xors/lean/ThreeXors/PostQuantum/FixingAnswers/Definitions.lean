import ThreeXors.Statements.PostQuantum
import Shared.Cryptography.ExtraGates.Definitions
import Shared.Complexity.Bits.Basic

/-! # Extra gates that stand in for quantum circuits

We look for a set G of extra gates that is strong enough to distinguish whatever quantum circuits can (`Simulates`), and
weak enough to lose the games that they lose (`KeepsGameHard`). The quantum circuits are over the gate set Q. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Complexity Cryptography Shared.Quantum
variable (G : GateSet) (Q : Set QGate) (advice : Advice) {X Y : Type} [Bits X] [Bits Y]

/-! ## Strong enough -/

/-- An ordinary circuit with at most w coins, w gates and w outputs draws from μ. -/
def HasSampler (μ : Law X) (w : ℕ) : Prop := len X ≤ w ∧ ∃ r ≤ w, ∃ g : Str r → X, HasCirc g w ∧ μ = law g

/-- On distributions that small circuits sample, circuits with the gates G distinguish almost as well as quantum
circuits. -/
def Simulates : Prop := ∀ {X : Type} [Bits X] {μ ν : Law X} {w : ℕ} {ε : ℝ}, 0 < w → HasSampler μ w → HasSampler ν w →
  IndistWith G (2 * w) ε μ ν → QIndist Q advice w (ε + 1 / w) μ ν

/-! ## Weak enough

A game draws an input for the attacker, together with the set of outputs that win. It need not be efficient. -/

/-- Quantum circuits of size S win with probability at most β. -/
def QHard (game : Law (X × Set Y)) (S : ℕ) (β : ℝ) : Prop :=
  ∀ A : X → Law Y, HasQCirc Q advice A S → (game.ex fun p => (A p.1).pr (· ∈ p.2)) ≤ β

/-- Circuits of cost s with the gates G win with probability at most β. -/
def HardWith (game : Law (X × Set Y)) (s : ℕ) (β : ℝ) : Prop :=
  ∀ A : X → Y, HasCircWith G A s → (game.pr fun p => A p.1 ∈ p.2) ≤ β

/-- Circuits of cost s with the gates G win at most 1/s more often than quantum circuits of size S can. -/
def KeepsGameHard (game : Law (X × Set Y)) (S s : ℕ) : Prop :=
  ∀ β, QHard Q advice game S β → HardWith G game s (β + 1 / s)

/-! ## Families of games -/

/-- A game together with its types. The outputs are bits, strings, matrices or tuples of these. -/
structure Game : Type 1 where
  {In Out : Type}
  [inputBits : Bits In]
  [outputBits : Bits Out]
  [outputGroup : AddCommGroup Out]
  [outputLinear : LinearBits Out]
  /-- The input of the attacker, drawn together with the set of outputs that win. -/
  draw : Law (In × Set Out)

attribute [instance] Game.inputBits Game.outputBits Game.outputGroup Game.outputLinear

/-- Two distributions together with their type. -/
structure Pair : Type 1 where
  {Sample : Type}
  [sampleBits : Bits Sample]
  (left right : Law Sample)

attribute [instance] Pair.sampleBits

/-- The members of a family are indexed by lists of numbers, such as a key length and a level of security. This is the
length of such a list in unary. -/
def indexSize (i : List ℕ) : ℕ := i.sum + i.length

end ThreeXors.PostQuantum
