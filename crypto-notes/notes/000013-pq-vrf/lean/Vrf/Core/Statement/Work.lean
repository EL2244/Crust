import Quantum.Lift.Statement.Lift
/-! # Work, tables and ideal primitives

Games take programs, and a quantum attacker enters as its shadow (note 000001, `Quantum.Statement.Model`). One bound so covers
classical attackers (q = d = 0) and quantum ones. -/
noncomputable section
namespace Vrf.Core
open Classical Common
variable {Q Q' Ω K X α : Type} {R : Q → Type} {R' : Q' → Type}

/-- The work of `q` quantum queries in `d` rounds and `c` classical ones. Each bound says which honest calls `c` includes. -/
def work (q d c : ℝ) : ℝ := (√c + 2 * √(q * d)) ^ 2
/-- The chance of a set. -/
def mass (p : PMF α) (T : Set α) : ℝ := (p.toOuterMeasure T).toReal
/-- No value has a chance above `ε`: min-entropy at least `-log₂ ε`. -/
def Spread (p : PMF α) (ε : ℝ) : Prop := ∀ a, (p a).toReal ≤ ε

/-- Oracles that read one draw `ω`, made at the start. -/
def table (ω : PMF Ω) (g : Ω → (x : Q) → R x) : Env Q R := ⟨Ω, ω, fun x w => .pure (g w x, w)⟩
/-- Two independent environments side by side. -/
def beside (E : Env Q R) (E' : Env Q' R') : Env (Q ⊕ Q') (Two R R') where
  σ := E.σ × E'.σ
  start := E.start.bind fun s => E'.start.map (s, ·)
  answer
    | .inl x, s => (E.answer x s.1).map fun r => (r.1, r.2, s.2)
    | .inr x, s => (E'.answer x s.2).map fun r => (r.1, s.1, r.2)
/-- A point of a permutation: the direction (true is forward) and the block. -/
def both (π : Equiv.Perm X) (x : Bool × X) : X := if x.1 then π x.2 else π.symm x.2
/-- The ideal permutation, called in both directions. -/
def idealPerm (X : Type) [Fintype X] : Env (Bool × X) fun _ => X := table (unif (Equiv.Perm X)) both
/-- The ideal cipher: an independent permutation for each key. -/
def idealCipher (K X : Type) [Fintype K] [Fintype X] : Env (K × Bool × X) fun _ => X :=
  table (unif (K → Equiv.Perm X)) fun π x => both (π x.1) x.2
/-- A program on the first family of calls, or the second, as a program on both. -/
def left (p : Prog Q R α) : Prog (Q ⊕ Q') (Two R R') α := p.via fun x => call (R := Two R R') (.inl x)
def right (p : Prog Q' R' α) : Prog (Q ⊕ Q') (Two R R') α := p.via fun x => call (R := Two R R') (.inr x)
end Vrf.Core
