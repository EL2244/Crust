import QuantumOracleQueries.Definitions.Circuits
import QuantumOracleQueries.Definitions.QuantumQueries
import Shared.Cryptography.Definitions.Levels
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Four notions of security

Each is defined twice: against eavesdroppers with classical queries, and against eavesdroppers with quantum queries. Those with
classical queries are of the restricted kind in `ClassicalQueries`, and use only the standard gates. That makes security against
them easier to prove, and the corollary stronger.

`poly c κ` is `κ ^ c + c`, and `PolyBounded f` says that `f ≤ poly c` for some `c`.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity (PolyTime poly)
open Cryptography (Negligible)
open Shared (PolyBounded)

/-- How an eavesdropper may query the oracle. -/
inductive Queries : Type
  | classical
  | quantum

/-- A game for each value `κ` of the security parameter. -/
structure GameFamily : Type where
  (n m S : ℕ → ℕ)
  game : ∀ κ, Game (n κ) (m κ) (S κ)

namespace GameFamily
variable (Γ : GameFamily)

abbrev Input (κ : ℕ) : Type := BitString (Γ.S κ)
abbrev Position (κ : ℕ) : Type := BitString (Γ.n κ)
abbrev Value (κ : ℕ) : Type := BitString (Γ.m κ)

/-- The eavesdropper `A` has negligible advantage. -/
def Resists (A : ∀ κ, Eavesdropper (Γ.n κ) (Γ.m κ) (Γ.S κ)) : Prop := Negligible fun κ => (Γ.game κ).success (A κ) - 1 / 2

/-- Security against uniform algorithms that run in quantum polynomial time. With quantum queries, these are families of circuits
that a machine writes from `κ`. -/
def SecureInPolyTime : Queries → Prop
  | .classical => ∀ B : ∀ p : Σ κ, Γ.Input κ, ClassicalQueryAlgorithm (Γ.Position p.1) (Γ.Value p.1) Bool,
      InQuantumPolyTime B → Γ.Resists fun κ a => (B ⟨κ, a⟩).run
  | .quantum => ∀ (G : AlgebraicGates) (A : ∀ κ, QuantumCircuit G (Γ.n κ) (Γ.m κ) (Γ.S κ) 1),
      (PolyTime fun κ => (A κ).describe) → Γ.Resists fun κ => (A κ).run

/-- Security against non-uniform quantum polynomial time. The eavesdropper has classical advice of polynomial length, which does
not depend on the oracle. -/
def SecureAgainstCircuits : Queries → Prop
  | .classical => ∀ (B : ∀ p : Σ κ, List Bool × Γ.Input κ, ClassicalQueryAlgorithm (Γ.Position p.1) (Γ.Value p.1) Bool)
      (advice : ℕ → List Bool), InQuantumPolyTime B → PolyBounded (fun κ => (advice κ).length) →
      Γ.Resists fun κ a => (B ⟨κ, advice κ, a⟩).run
  | .quantum => ∀ (G : AlgebraicGates) (A : ∀ κ, QuantumCircuit G (Γ.n κ) (Γ.m κ) (Γ.S κ) 1),
      PolyBounded (fun κ => (A κ).size) → Γ.Resists fun κ => (A κ).run

/-- The same, with advice that may depend on the whole oracle in any way. -/
def SecureWithAdvice : Queries → Prop
  | .classical => ∀ (B : ∀ p : Σ κ, List Bool × Γ.Input κ, ClassicalQueryAlgorithm (Γ.Position p.1) (Γ.Value p.1) Bool)
      (L : ℕ → ℕ) (advice : ∀ κ, Oracle (Γ.n κ) (Γ.m κ) → List Bool),
      InQuantumPolyTime B → PolyBounded L → (∀ κ H, (advice κ H).length ≤ L κ) →
      Γ.Resists fun κ a H => (B ⟨κ, advice κ H, a⟩).run H
  | .quantum => ∀ (G : AlgebraicGates) (L : ℕ → ℕ) (A : ∀ κ, QuantumCircuit G (Γ.n κ) (Γ.m κ) (L κ + Γ.S κ) 1)
      (advice : ∀ κ, Oracle (Γ.n κ) (Γ.m κ) → BitString (L κ)),
      PolyBounded (fun κ => (A κ).size) → PolyBounded L →
      Γ.Resists fun κ a H => (A κ).run (Fin.append (advice κ H) a) H

/-- Security against unlimited time and polynomially many queries. -/
def SecureInUnlimitedTime : Queries → Prop
  | .classical => ∀ B : ∀ κ, Γ.Input κ → ClassicalQueryAlgorithm (Γ.Position κ) (Γ.Value κ) Bool,
      (∃ c, ∀ κ a, (B κ a).queries ≤ poly c κ) → Γ.Resists fun κ a => (B κ a).run
  | .quantum => ∀ A : ∀ κ, Γ.Input κ → QuantumQueryAlgorithm (Γ.Position κ) (Γ.Value κ) Bool,
      (∃ c, ∀ κ a, (A κ a).queries ≤ poly c κ) → Γ.Resists fun κ a => (A κ a).run

end GameFamily
end QuantumOracleQueries
