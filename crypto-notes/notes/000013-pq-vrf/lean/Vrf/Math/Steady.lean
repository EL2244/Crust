import Vrf.Core.Statement.Work
/-! # Steady oracles, and runs over a finite set

A reduction that runs an attacker many times needs oracles that answer each run alike. -/
noncomputable section
namespace Vrf.Math
open Classical Common
variable {Q β ι : Type} {R : Q → Type}

/-- **Steady oracles** act as fixed functions that are drawn ahead: each linear bound between chances that holds at all fixed
functions holds here. Fixed functions, tables and random oracles are steady (`Steady.Claim`). A signer or a counter is not. -/
def Steady (E : Env Q R) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → Prog Q R Prop) (a : ι → ℝ) (c : ℝ),
    (∀ g, ∑ i, a i * (Env.fixed g).Pr (p i) ≤ c) → ∑ i, a i * E.Pr (p i) ≤ c
/-- Fixed functions, such as SHAKE256 itself or no oracle at all; tables, such as an ideal cipher; and random oracles on any
set of points. -/
def Steady.Claim : Prop := ∀ (Q : Type) (R : Q → Type),
  (∀ g : (x : Q) → R x, Steady (Env.fixed g)) ∧ (∀ (Ω : Type) (ω : PMF Ω) (g : Ω → (x : Q) → R x), Steady (Core.table ω g)) ∧
  ∀ [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)), Steady (Env.random ν)

/-- One run for each member of a finite type, one after another. On distributions it gives independent draws. -/
def all {M : Type → Type _} [Monad M] [Fintype ι] (f : ι → M β) : M (ι → β) :=
  (fun v i => v (Fintype.equivFin ι i)) <$> each _ fun j => f ((Fintype.equivFin ι).symm j)
/-- Marks every call. -/
abbrev any : Q → Bool := fun _ => true
end Vrf.Math
