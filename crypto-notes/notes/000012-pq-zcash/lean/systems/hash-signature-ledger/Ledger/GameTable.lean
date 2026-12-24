import Ledger.Claims
/-! The table of games -/
namespace PrunedLedger
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
/-- what the adversary outputs or names: a chain, two forms, notes, the log, a plan, a sweep -/
structure Out where
  (ch : WChain) (X Y : WForm) (anX anY ℓ : Nat) (Ns : List (Full Nat)) (N N' : Full Nat) (f f' : Nat)
  (o : Own) (runs : List (Run Nat)) (sk : Nat) (q : Req Nat) (z : Nat) (memo : List Nat) (fee k pk : Nat)
  (M : Note Nat)
namespace Out
variable (a : Out)
def Legal : Prop := Wd P H a.ch ∧ Ring P H a.anX a.X ∧ a.X.WitS P H S ∧ Ring P H a.anY a.Y ∧
  (∀ R ∈ a.runs, R.Ok P H) ∧ a.o.1.Of H a.o.2.1 a.o.2.2
def calls : List Call := let K := keys H S a.sk; let r := sigKey H a.sk; let s := sweep P a.k a.M a.pk a.ch.length
  callsV P H a.ch ++ (a.X.callsV P H ++ a.X.callsS H) ++ a.Y.callsV P H ++ a.Ns.flatMap (·.calls H (epochs P a.ch)) ++
  a.N.calls H [a.f] ++ a.N'.calls H [a.f'] ++ a.o.calls H [a.f] ++ a.runs.flatMap (·.calls P H) ++
  planCalls P H K a.q a.z a.memo (psig P H S K r a.q a.z a.memo) a.ch.pub a.ℓ a.fee ++
  planCalls P H K s a.z [] (psig P H S K r s a.z []) a.ch.pub a.ch.length 0
inductive Wins : Prop
  | balance : (¬ Bal H a.X ∨ (∃ x ∈ forms a.ch, ¬ Bal H x.2) ∨ ¬ Covers P H a.ch.pub a.Ns) → Wins
  | oneSpend : (¬ ((spent a.ch).map (·.cm H)).Nodup ∨ ¬ ((spent a.ch).map (·.mk' H)).Nodup ∨
      ¬ ((forms a.ch.pub).map (·.2.eff.tx H)).Nodup) → Wins
  | sharedNullifier : Leaf a.ch.pub (a.N.cm H) → Leaf a.ch.pub (a.N'.cm H) → a.N.cm H ≠ a.N'.cm H →
      a.N.nf H a.f = a.N'.nf H a.f' → Wins
  | burn : Leaf a.ch.pub (a.N.cm H) → (∃ x ∈ forms a.ch, a.N.nf H a.f ∈ x.2.shows) → a.N ∉ spent a.ch → Wins
  | preempt : AtAnchor P H a.ch a.ℓ a.Y → (∃ x ∈ forms a.ch, Meets x.2.toForm a.Y.toForm) →
      (∀ N ∈ a.Y.ins, N ∉ spent a.ch) → Unused a.ch.pub a.Y.eff.id → Wins
  | authority : a.o.1 ∈ a.X.ins →
      (¬ ∃ R ∈ a.runs, R.avk = a.o.2.1 ∧ Truth H R a.X ∧ R.Lists (a.o.1.note H)) → Wins
  | unsigned : a.o.1.nf H a.f ∈ a.X.shows → (¬ ∃ R ∈ a.runs, R.avk = a.o.2.1 ∧ R.eff = a.X.eff) → Wins
  | differ : ¬ ApprovalSameTx P H a.anX a.anY a.X a.Y → Wins
  | stuck : (¬ SpendAlone P H S (keys H S a.sk) (sigKey H a.sk) a.q a.z a.memo a.ch a.ℓ a.fee ∨
      ¬ SweepAccepted P H S (keys H S a.sk) (sigKey H a.sk) a.k a.M a.pk a.z a.ch) → Wins
end Out
end PrunedLedger
