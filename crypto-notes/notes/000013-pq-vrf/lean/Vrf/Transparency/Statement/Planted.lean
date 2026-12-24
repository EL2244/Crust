import Vrf.Transparency.Statement.Many
/-! # Planted labels (proofs.md, section 2)

An intruder may fix values `u` that are not hashes. They are fixed before the `α` and `β` of the generations under test. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Core Fintype
variable {Q Key F : Type} {A : Q → Type} {d m : ℕ} [Field F] [Fintype F] [Fintype Key] [Nonempty Key]

/-- A call starts a generation. It names the parity and a set of at most `d` values. -/
abbrev Plant (F : Type) (d : ℕ) := Bool × {U : Finset F // U.card ≤ d}
/-- The answer holds `(α, β)`, a label for each value, and `m` further pairs. -/
abbrev Plant.Reply {F : Type} [Field F] {d : ℕ} (m : ℕ) (c : Plant F d) := (Fˣ × F) × (c.2.1 → F) × (Fin m → F × F)
/-- The labels under a new key `k`, and pairs `(x, E k x)` with uniform `x`. These serve for the key commitment and for the
inputs that are hashed later, as in Theorem 2. -/
def Plant.real (E : Key → Equiv.Perm F) (m : ℕ) (c : Plant F d) : PMF (c.Reply m) := do
  let k ← unif Key; let a ← unif (Fˣ × F); let x ← unif (Fin m → F)
  pure (a, fun u => label E ⟨c.1, k, a.1, a.2⟩ u, fun i => (x i, E k (x i)))
/-- Tell these answers from uniform ones. -/
def planted (E : Env Q A) (f : Key → Equiv.Perm F) (D : Prog (Q ⊕ Plant F d) (Two A (Plant.Reply m)) Prop) : ℝ :=
  E.Pr (D.via fun | .inl c => call c | .inr c => sample (c.real f m)) -
  E.Pr (D.via fun | .inl c => call c | .inr c => sample (unif (c.Reply m)))
end Vrf.Transparency
