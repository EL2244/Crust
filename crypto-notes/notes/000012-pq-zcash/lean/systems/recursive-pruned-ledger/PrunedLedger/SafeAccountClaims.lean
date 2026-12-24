import PrunedLedger.DeviceClaims
import PrunedLedger.SupplyLists
/-! The claims for safe accounts. Mints have n = 0. -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
/-- a named note, the roster of its account, β -/
abbrev OwnNamed := Full Nat × Roster × Nat
def OwnNamed.calls (o : OwnNamed) (fs : List Nat) : List Call := o.2.1.calls H ++ Own.calls H (o.1, o.2.1.avk H, o.2.2) fs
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
def NfListed (o : OwnNamed) (f : Nat) : Prop := Honest T H S G ch ev runs [o] →
  ∀ x ∈ forms ch, o.1.nf H f ∈ x.2.shows → Fine T H S G ev runs lost o x → ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
    R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf ch.pub (o.1.cm H) → v = o.1.v)
def SeenTxMatch (R : Press) : Prop := Wd T H ch → R.Ok T H → ∀ x ∈ forms ch.pub, R.eff.tx H = x.2.eff.tx H →
  R.eff = x.2.eff ∧ T.row x.1 = T.rowOf R.eff ∧ (R.eff.ex ≠ 0 → x.1 ≤ R.eff.ex) ∧
  ∀ c ∈ R.cells.zipIdx R.lo, (∀ a ∈ c.1.acts.zipIdx, ¬ a.1.spend →
      (chunk (T.at x.1) x.2.pairs c.2)[a.2]? = some ((a.1.N.tri H).cm H, a.1.N.ψ)) ∧
    (∀ f ∈ c.1.fee, x.2.cms = Tri.cm H ⟨f.κ H, x.2.eff.a c.2, f.w - x.2.fee⟩ ∧ x.2.fee ≤ f.cap) ∧
    x.2.e ≤ c.1.eb ∧ x.1 < (c.1.eb + 2) * T.P.E ∧ (c.1.fee.isSome ↔ c.2 + 1 = x.2.eff.c) ∧
    c.1.acts.length = (chunk (T.at x.1) x.2.pairs c.2).length
def OwnersNoDouble (R R' : Press) : Prop := Wd T H ch → R.Ok T H → R'.Ok T H → R.eff.tx H ≠ R'.eff.tx H →
  (∃ w ∈ R.names H, w ∈ R'.names H) →
  ¬ ((∃ x ∈ forms ch.pub, x.2.eff.tx H = R.eff.tx H) ∧ ∃ y ∈ forms ch.pub, y.2.eff.tx H = R'.eff.tx H)
def Press.nameCalls (R : Press) : List Call := (R.nameArgs H).map fun a => (.nm, a)
end PrunedLedger.M
