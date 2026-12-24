import Ledger.Claims
/-! Lifts and tables: each V_j has a witness at some anchor of the chain, and
only y - 1 ≤ e is kept of N2. The claims have the same statements over these premises. -/
namespace PrunedLedger.LiftedAnchors
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
abbrev Rules (ch : Chain) : Prop := ch.length < 2 ^ P.d' ∧ (∀ b ∈ ch, (leaves b).length ≤ P.ν) ∧
  (∀ x ∈ forms ch, N1 P x.2 ∧ x.1 / P.E ≤ x.2.e + 1 ∧ N3 x.2) ∧ N4 P ch
abbrev Lifted (ch : WChain) (h : Nat) (Y : WForm) : Prop :=
  ∀ j < Y.eff.c, ∃ ℓ ≤ h, V P H (Y.inst P (anchor P H (ch.pub.take ℓ)) j) (Y.v j)
abbrev WitV (ch : WChain) : Prop := Rules P ch.pub ∧ ∀ x ∈ forms ch, Lifted P H ch x.1 x.2
abbrev AtAnchor (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := ℓ ≤ ch.length ∧ N1 P Y.toForm ∧ Lifted P H ch ℓ Y
abbrev Wd (ch : WChain) : Prop := WitV P H ch ∧ N6 ch.pub
def BirthEpochSpends (ch : WChain) (ℓ : Nat) (x : Inst) (w : Wit) : Prop := WitV P H ch → ℓ ≤ ch.length →
  x.an = anchor P H (ch.pub.take ℓ) → V P H x w → x.e = ep P ℓ ∧ ∀ s ∈ w.spends,
    (index P s.2.π < ℓ ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H) ∧
    ∀ f < x.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f
def BirthLeafMade (ch : WChain) (t : Tri Nat) : Prop := WitV P H ch → Leaf ch.pub (t.cm H) → t ∈ made H ch
def SpendWindow (ch : WChain) : Prop := WitV P H ch →
  ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1 / P.E < b.2.2.birth P
def SupplyForm (ch : WChain) (Ns : List (Full Nat)) : Prop := Wd P H ch →
  (∀ x ∈ forms ch, Bal H x.2) ∧
  (∀ x ∈ forms ch, ∀ N ∈ x.2.ins, ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H) ∧
  (((spent ch).map (·.cm H)).Nodup ∧ ((spent ch).map (·.mk' H)).Nodup) ∧
  (((made H ch).map (·.ψ)).Nodup ∧ ((made H ch).map (·.cm H)).Nodup) ∧
  Apart H ch.pub ∧ (pool ch.pub = val (·.v) (unspent H ch) ∧ Covers P H ch.pub Ns)
def DistinctNullifiers (ch : WChain) (N N' : Full Nat) (f f' : Nat) : Prop := Wd P H ch →
  Leaf ch.pub (N.cm H) → Leaf ch.pub (N'.cm H) → N.cm H ≠ N'.cm H → N.nf H f ≠ N'.nf H f'
def NullifierNeedsSpend (ch : WChain) (N : Full Nat) (f : Nat) : Prop := Wd P H ch → Leaf ch.pub (N.cm H) →
  ∀ x ∈ forms ch, ∀ (i : Nat) p, x.2.pairs[i]? = some p → (p.1 = N.nf H f ∨ p.2 = N.nf H f) →
    ∃ θ, x.2.acts[i]? = some (.spend N θ)
def NoPreemption (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := Wd P H ch → AtAnchor P H ch ℓ Y →
  ∀ x ∈ forms ch, (Meets x.2.toForm Y.toForm ∨ SamePsi H x.2 Y) →
    (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id)
def Honest (ch : WChain) (runs : List (Run Nat)) (os : List Own) : Prop := Wd P H ch ∧ WitS P H S ch ∧
  (∀ R ∈ runs, R.Ok P H) ∧ ∀ o ∈ os, o.1.Of H o.2.1 o.2.2 ∧ ∀ x ∈ forms ch, NoForgery H S runs o.2.1 x.2
def OwnerDecides (ch : WChain) (runs : List (Run Nat)) (os : List Own) (ℓ : Nat) (Y : WForm) : Prop :=
  Honest P H S ch runs os →
  (∀ o ∈ os, Leaf ch.pub (o.1.cm H) →
    Credited P H ch.pub o.1 ∨ ∃ x ∈ forms ch, Approved P H ch runs o x.2) ∧
  (AtAnchor P H ch ℓ Y → (∀ N ∈ Y.ins, N ∈ os.map (·.1)) → ∀ x ∈ forms ch, Meets x.2.toForm Y.toForm →
    (∃ o ∈ os, o.1 ∈ Y.ins ∧ Approved P H ch runs o x.2) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id))
def ForeignTheftBound (ch : WChain) (runs : List (Run Nat)) (os : List Own) : Prop :=
  let foreign : Nat × WForm → Bool := fun x => ∀ R ∈ runs, R.eff.tx H ≠ x.2.eff.tx H
  let held : Tri Nat → Bool := fun t => t ∈ os.map (·.1.tri H)
  Honest P H S ch runs os → (∀ R ∈ runs, R.lo = 0 ∧ R.hi = R.eff.c) →
  (∀ x ∈ forms ch, ¬ foreign x → ∀ N ∈ x.2.ins, N ∈ os.map (·.1)) →
  (((forms ch).filter foreign).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter foreign).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!foreign ·)).flatMap (·.2.makes H)).filter (!held ·)) ∧
  ∀ x ∈ forms ch, ¬ foreign x → ∃ R ∈ runs, Truth H R x.2 ∧ Obeys P H R x.2
def PublicCoversApart (ch : WChain) (Ns : List (Full Nat)) : Prop := Wd P H ch → Covers P H ch.pub Ns ∧
  ((forms ch.pub).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H ch.pub
-- A distinctness claim, not a privacy claim: at most one action shows a nullifier of a given note,
-- and notes that are different leaves have different nonces and nullifiers.
def PublicNfUnlinked (ch : WChain) (N N' : Full Nat) (f f' : Nat) : Prop := Wd P H ch →
  ((shown P ch.pub).Pairwise fun a b => ¬ ((a.tg.1 = N.nf H f ∨ a.tg.2 = N.nf H f) ∧
    (b.tg.1 = N.nf H f' ∨ b.tg.2 = N.nf H f'))) ∧
  (Leaf ch.pub (N.cm H) → Leaf ch.pub (N'.cm H) → N.cm H ≠ N'.cm H → N.ψ ≠ N'.ψ ∧ N.nf H f ≠ N'.nf H f')
def PublicFreshUnmet (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := Wd P H ch → AtAnchor P H ch ℓ Y →
  (∀ N ∈ Y.ins, Credited P H ch.pub N) → Unused ch.pub Y.eff.id → ∀ x ∈ forms ch.pub, ¬ Meets x.2 Y.toForm
def PublicShowOwner (ch : WChain) (runs : List (Run Nat)) (o : Own) (f : Nat) : Prop :=
  Honest P H S ch runs [o] → ∀ x ∈ forms ch.pub, o.1.nf H f ∈ x.2.shows → ∃ R ∈ runs, R.avk = o.2.1 ∧
    R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf ch.pub (o.1.cm H) → v = o.1.v)
def PublicRunMatch (ch : WChain) (R R' : Run Nat) : Prop := WitV P H ch → R.Ok P H → R'.Ok P H →
  ∀ x ∈ forms ch.pub, R.eff.tx H = x.2.eff.tx H → R.eff = x.2.eff ∧
  (∀ c ∈ R.cells.zipIdx R.lo, (∀ a ∈ c.1.acts.zipIdx, ¬ a.1.spend →
      (chunk P x.2.pairs c.2)[a.2]? = some ((a.1.N.tri H).cm H, a.1.N.ψ)) ∧
    (∀ f ∈ c.1.fee, x.2.cms = Tri.cm H ⟨f.κ H, x.2.eff.a c.2, f.w - x.2.fee⟩ ∧ x.2.fee ≤ f.cap) ∧
    x.2.e ≤ c.1.eb ∧ x.1 < (c.1.eb + 2) * P.E ∧ (c.1.fee.isSome ↔ c.2 + 1 = x.2.eff.c) ∧
    c.1.acts.length = (chunk P x.2.pairs c.2).length) ∧
  (R'.eff.tx H = x.2.eff.tx H → R.hi ≤ R'.lo ∨ R'.hi ≤ R.lo ∨ (R.lo = R'.lo ∧ R.hi = R'.hi))
end PrunedLedger.LiftedAnchors
