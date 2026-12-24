import Vrf.Qrom.Statement.Inner
import Vrf.Core.Statement.Reductions
/-! # What the reductions on the inner hash cost -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q α : Type} {R : Q → Type} (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] (n r : ℕ)
  (plain : ∀ pk k u, NoDraw (S.eval pk k u)) (corrupt asked : Bool) [NeZero r]

/-- The reduction `hide` as code, which gets the target and the keys. -/
def hider (α : Type) : let P := probed (poolValues S n r plain corrupt asked) true; let T := probed (ownValues S n plain corrupt asked) true
    Code P.Pub (Two R P.Reply) α ((Fin n × S.In) × T.Pub) (Two R T.Reply) α :=
  let T := probed (ownValues S n plain corrupt asked) true
  ⟨Fin n → Fin r → S.In, fun i => do
      let u ← sample (unif (Fin n → Fin r → S.In)); let j ← sample (unif (Fin r)); let u := update u i.1.1 (update (u i.1.1) j i.1.2)
      pure (fun l => (i.2 l, u l), u),
    fun c u => (·, u) <$> match c with
    | .inl x => left (call x)
    | .inr (.output c) => if c.2 ∈ Set.range (u c.1) then right (call (R := T.Reply) (.output c)) else pure none
    | .inr (.act (.prove i x a)) => if x ∈ Set.range (u i) then
        (fun y => (y.1, some y.2)) <$> right (call (R := T.Reply) (.act (.prove i x a))) else pure (none, none)
    | .inr (.act (.corrupt i)) => right (call (R := T.Reply) (.act (.corrupt i)))
    | .inr (.peek (.inl (.inr c))) => if c.2 ∈ Set.range (u c.1) then right (call (R := T.Reply) (.peek (.inl (.inr c)))) else pure false
    | .inr (.peek (.inr g)) => if g.2.1.2 ∈ Set.range (u g.2.1.1) then right (call (R := T.Reply) (.peek (.inr g))) else pure false,
    fun a _ => pure a⟩
/-- The reduction to a drawn target keeps a quantum attacker's slots, layers and calls, and sends no more requests. -/
def TargetLifts : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] (n r : ℕ) [NeZero n] [NeZero r]
  plain corrupt asked, let c := hider S n r plain corrupt asked α
  let o := (probed (poolValues S n r plain corrupt asked) true).mark; let a := (probed (ownValues S n plain corrupt asked) true).mark
  (∀ B e k, hide S n r plain corrupt asked B e k = c.run B (e, k)) ∧ (∀ A, Lifted c o a 0 A) ∧
  ∀ B N, Sends o B N → Sends a (c.run B) N
/-- Under the premises on r, the reductions of (d) and (e) make no more classical calls of the oracles
below H than the attacker, h' of them. -/
def CallsBelow : Prop := ∀ (Q X : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] (n r q d h h' : ℕ),
  (∀ [Fintype S.Out] [Nonempty S.Out] (A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Values S X n).Reply) Prop),
    A.Meets reading (Law.Plain all · 1) q d h → A.Meets (!reading ·) (Law.Plain all · 1) q d h' → q + h ≤ r → let t := q + h
    (Samples.simulator (A.inside (fromRows S X n)) t ((r - t) / (2 * t)) r False).Meets Sum.isLeft (Law.Plain all · 1) q d h') ∧
  ∀ plain corrupt asked b, let W := hashedValues S X n plain corrupt asked; let W' := poolValues S n r plain corrupt asked
    ∀ A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (probed W true).Reply) (Option ((Fin n × X) × S.Out)),
    A.Meets reading (Law.Plain (probed W true).mark · 1) q d h → A.Meets (!reading ·) (Law.Plain (probed W true).mark · 1) q d h' →
    q + h + 1 ≤ r → let t := q + h + 1
    (Samples.simulator (A.inside (fromInputs S X n r plain corrupt asked b)) t ((r - t) / (2 * t)) r none).Meets
      (· matches .inl (.inl _)) (Law.Plain (Sum.elim (probed W' true).mark fun _ => true) · 1) q d h'
end Vrf.Qrom.Normal
