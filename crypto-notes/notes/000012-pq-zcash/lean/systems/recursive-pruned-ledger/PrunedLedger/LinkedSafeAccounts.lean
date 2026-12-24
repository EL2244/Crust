import PrunedLedger.LinkedFileTokens
import PrunedLedger.SafeAccountClaims
/-! The claims for safe accounts, for tables whose Eo rows take cid = br -/
namespace PrunedLedger.M.LinkedOwners
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
abbrev Ev := M.Ev × LinkedMode.Ev
def Files (x : Eff Nat) (e : Ev) : Prop :=
  if (T.rowOf x).file = .Eo then LinkedMode.Pass (T.parOf x) H G x.br x e.2 else M.Files T H S G x e.1
def evCalls (x : Eff Nat) (e : Ev) : List Call := if (T.rowOf x).file = .Eo then e.2.calls H x.br x else M.evCalls T H x e.1
def NoForg (runs : List Press) (lost : Nat × Nat → Prop) (A : Roster) (x : Eff Nat) (e : Ev) : Prop :=
  if (T.rowOf x).file = .Eo then ∀ j < x.c, ∀ k ∈ A.pairs, ¬ lost k → LinkedMode.Backs H G x e.2 j k →
    ∃ R ∈ runs, R.key.2 = k.2 ∧ R.eff.s H R.m = x.s H 0 else M.NoForg T H S G runs lost A x e.1
variable (ch : WChain) (ev : Nat × WForm → Ev) (runs : List Press) (lost : Row → Nat × Nat → Prop) (os : List OwnNamed)
def honCalls (fs : List Nat) : List Call := calls T H ch ++
  ((forms ch).filter (·.2.eff.n ≠ 0)).flatMap (fun x => evCalls T H x.2.eff (ev x)) ++
  runs.flatMap (·.calls T H) ++ os.flatMap (·.calls H fs)
/-- forms pass their files, runs pass the device, notes are of their accounts -/
def Honest : Prop := Wd T H ch ∧ (∀ x ∈ forms ch, x.2.eff.n ≠ 0 → Files T H S G x.2.eff (ev x)) ∧
  (∀ R ∈ runs, R.Ok T H) ∧ ∀ o ∈ os, o.1.Of H (o.2.1.avk H) o.2.2
/-- the account is safe for the row of x's block, and x holds no forgery -/
def Fine (o : OwnNamed) (x : Nat × WForm) : Prop :=
  o.2.1.Safe (lost (T.row x.1)) ∧ NoForg T H S G runs (lost (T.row x.1)) o.2.1 x.2.eff (ev x)
def Approved (o : OwnNamed) (X : WForm) : Prop :=
  PrunedLedger.Approved T.P H ch (runs.map (·.toRun)) (o.1, o.2.1.avk H, o.2.2) X
def SpendApproved (r : Row) (ℓ : Nat) (Y : WForm) : Prop := Honest T H S G ch ev runs os →
  (∀ o ∈ os, Leaf ch.pub (o.1.cm H) → Credited T.P H ch.pub o.1 ∨ ∃ x ∈ forms ch, o.1 ∈ x.2.ins ∧
    (Fine T H S G ev runs lost o x → Approved T H ch runs o x.2)) ∧
  (AtAnchor T H r ch ℓ Y → (∀ N ∈ Y.ins, N ∈ os.map (·.1)) → ∀ x ∈ forms ch, Meets x.2.toForm Y.toForm →
    (∃ o ∈ os, o.1 ∈ Y.ins ∧ o.1 ∈ x.2.ins ∧ (Fine T H S G ev runs lost o x → Approved T H ch runs o x.2)) ∨
      (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id))
/-- safety and no forgery are asked only where a listed note is spent, so runs may be those for the listed accounts alone -/
def ForeignSpend : Prop :=
  let foreign : Nat × WForm → Bool := fun x => ∀ R ∈ runs, R.eff.tx H ≠ x.2.eff.tx H
  let held : Tri Nat → Bool := fun t => t ∈ os.map (·.1.tri H)
  Honest T H S G ch ev runs os → (∀ o ∈ os, ∀ x ∈ forms ch, o.1 ∈ x.2.ins → Fine T H S G ev runs lost o x) →
  (∀ x ∈ forms ch, ¬ foreign x → ∀ N ∈ x.2.ins, N ∈ os.map (·.1)) →
  (((forms ch).filter foreign).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter foreign).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!foreign ·)).flatMap (·.2.makes H)).filter (!held ·)) ∧
  ∀ x ∈ forms ch, ¬ foreign x → ∃ R ∈ runs, Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2
def NfListed (o : OwnNamed) (f : Nat) : Prop := Honest T H S G ch ev runs [o] →
  ∀ x ∈ forms ch, o.1.nf H f ∈ x.2.shows → Fine T H S G ev runs lost o x → ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
    R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf ch.pub (o.1.cm H) → v = o.1.v)
end PrunedLedger.M.LinkedOwners
