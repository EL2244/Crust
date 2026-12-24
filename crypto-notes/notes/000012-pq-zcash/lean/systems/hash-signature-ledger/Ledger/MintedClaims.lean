import Ledger.LiftedAnchorClaims
/-! Items, and mints with lifts. -/
namespace PrunedLedger
/-- G holds three more tags: cell for V less its anchor, an for the item of V, msg for the item of S -/
def Inst.body (x : Inst) : List Nat := [x.e, x.id, x.prev, x.A, x.first.isSome.toNat, (x.first.getD 0).toNat,
  (-x.first.getD 0).toNat, x.last.isSome.toNat, (x.last.getD (0, 0)).1, (x.last.getD (0, 0)).2] ++
  x.pairs.flatMap fun p => [p.1, p.2]
def Inst.item (G : Hash Nat) (x : Inst) : Nat := G .an [G .cell x.body, x.an]
def Inst.itemCalls (G : Hash Nat) (x : Inst) : List Call := [(.cell, x.body), (.an, [G .cell x.body, x.an])]
namespace MintedItems
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
/-- A mint, written as an entry of a block: no action, one leaf, the pool gains v, and it makes
(κ, H_mint(id), v). H_mint(id) is H_pub(id, 0). -/
def mint (κ id v : Nat) : WForm :=
  { eff := ⟨0, -v, id, [], [], [H .pub [id, 0]]⟩, ℓ := 0, e := 0, pairs := [], fee := 0
    cms := Tri.cm H ⟨κ, H .pub [id, 0], v⟩, vw := [{ (default : Wit) with κs := κ, w := v }], sw := [] }
def Mint (Y : WForm) : Prop := ∃ κ v, Y.eff.id ≠ 0 ∧ Y = mint H κ Y.eff.id v
def mintCalls (ch : WChain) : List Call := (forms ch).map fun x => (.pub, [x.2.eff.id, 0])
abbrev WitV (ch : WChain) : Prop := N4 P ch.pub ∧ ∀ x ∈ forms ch, Mint H x.2 ∨
  N1 P x.2.toForm ∧ x.1 / P.E ≤ x.2.e + 1 ∧ N3 x.2.toForm ∧ LiftedAnchors.Lifted P H ch x.1 x.2
abbrev AtAnchor := LiftedAnchors.AtAnchor
abbrev Wd (ch : WChain) : Prop := WitV P H ch ∧ N6 ch.pub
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
end MintedItems
end PrunedLedger
