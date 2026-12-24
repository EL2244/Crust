import PrunedLedger.Derivations
import PrunedLedger.LinkedSafeAccounts
/-! Forgeries read from the steps -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
/-- no slot of the steps with a pair of A that is not lost has a signature on a listed msg, or a token, that no run gave -/
def Unforged (D : List Call) (f : File) (ds : List Step) (runs : List Press) (lost : Nat × Nat → Prop) (A : Roster) : Prop :=
  ∀ s ∈ slotsOf ds, (s.vk, s.tk) ∈ A.pairs → ¬ lost (s.vk, s.tk) → if f = .Eo then
    ∀ u o t, .dr u o t ∈ ds.flatMap (·.takes) → ∀ v ∈ [s.sig, t], G.ver (s.ot H) u v = true →
      ∃ R ∈ runs, R.key.2 = s.tk ∧ R.eff.s H R.m = u
  else ∀ a, (.msg, a) ∈ D → S.ver s.vk (H .msg a) s.sig = true → ∃ R ∈ runs, R.key.1 = s.vk ∧ R.gives T H = (false, H .msg a)
def DChain.Honest (d : DChain) (runs : List Press) (os : List OwnNamed) : Prop :=
  d.Ok T H S G dc ∧ (∀ R ∈ runs, R.Ok T H) ∧ ∀ o ∈ os, o.1.Of H (o.2.1.avk H) o.2.2
/-- A is safe for the row of block h, and the stamps of h hold no forgery -/
def DChain.Fine (d : DChain) (runs : List Press) (lost : Row → Nat × Nat → Prop) (A : Roster) (h : Nat) : Prop :=
  A.Safe (lost (T.row h)) ∧ ∀ s ∈ d.st, s.h = h →
    Unforged T H S G (d.calls T H dc) (T.row h).file s.ds runs (lost (T.row h)) A
/-- the calls of steps and validators, and those of the witnesses read from the steps -/
def DChain.all (d : DChain) : List Call := d.calls T H dc ++ M.calls T H (d.wit T H)
end PrunedLedger.M
