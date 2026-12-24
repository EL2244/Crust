import Vrf.Hash.Statement.Schemes
import Vrf.Hash.Statement.Trace
import Quantum.Hybrid.Statement
import Common.Hardness
/-! # Reductions to collisions, their counts and their bounds -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
variable {X P α : Type}
abbrev All : X → Bool := fun _ => true
abbrev Nodes (X : Type) : X → Type := fun _ => Node
/-- The oracle, with the list of the points hashed so far. -/
def logged (e : P ↪ X) (p : P) : StateT (List P) (Prog X (Nodes X)) Node := fun l => (·, l ++ [p]) <$> oracle e p
/-- Runs two computations, and names the last pair of points that differ. -/
def compare (u v : StateT (List P) (Prog X (Nodes X)) α) (d : P) : Prog X (Nodes X) (P × P) := do
  let a ← u []; let b ← v []; pure ((lastDiff a.2 b.2).getD (d, d))
/-- Code that passes all calls on, and then runs `last`. -/
def finally' {β : Type} (last : α → Prog X (Nodes X) β) : Code Unit (Nodes X) α Unit (Nodes X) β :=
  ⟨Unit, fun _ => pure ((), ()), fun x s => (·, s) <$> call x, fun a _ => last a⟩
section
variable {Q G β : Type} {R : Q → Type} {RG : G → Type} (c : Code Unit R α Unit RG β) (o : Q → Bool) (o' : G → Bool) (n : ℕ)
def AddsCalls : Prop := ∀ A q, Law.Calls o (A ()) q → Law.Calls o' (c.run A ()) (q + n)
def AddsQueries : Prop := ∀ (A : Attacker Unit Q R α) q d k, A.Caps o 1 q d k →
  (A.inside c).Caps o' 1 q d (k + n) ∧ Same (c.run A.shadow ()) ((A.inside c).shadow ())
/-- The code c runs its adversary once and adds n calls, to a program and to a quantum adversary alike. -/
def Adds : Prop := AddsCalls c o o' n ∧ AddsQueries c o o' n
end
/-- The chance of a collision of 256 bits in N queries in all: for a program, and for q quantum queries in d layers. -/
def birthday (N : ℝ) : ℝ := N * (N - 1) / 2 / 2 ^ 256
def cubic (q d c : ℝ) : ℝ := min ((2 * √(2 * d * q) + c) ^ 2 * (q + c)) (Hybrid.factor q d c) / 2 ^ 256
variable {Q : Type} {R : Q → Type} (win : (Unit → Prog Q R α) → ℝ) (o : Q → Bool) (n : ℕ)
def RareCalls : Prop := ∀ A (q : ℕ), Law.Calls o (A ()) q → win A ≤ birthday (q + n)
def RareQueries : Prop := ∀ (A : Attacker Unit Q R α) (q d c : ℕ), A.Caps o 1 q d c → win A.shadow ≤ cubic q d (c + n)
/-- The game `win` in the random oracle model, where n counts the calls of the reduction and the two that test a collision. -/
def Rare : Prop := RareCalls win o n ∧ RareQueries win o n
end Vrf.Hash
