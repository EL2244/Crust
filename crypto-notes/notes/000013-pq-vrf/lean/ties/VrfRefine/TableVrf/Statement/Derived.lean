import VrfRust.TableVrf.Funs
/-! # The comparisons and copies of the crate's public types -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result table_vrf lottery
/-- == answers yes just on the pairs in R, and != just on the others. -/
def Compares {T : Type} (I : core.cmp.PartialEq T T) (R : T → T → Prop := Eq) : Prop :=
  ∀ a b, I.eq a b ⦃ r => r = true ↔ R a b ⦄ ∧ I.ne a b ⦃ r => r = true ↔ ¬ R a b ⦄
def Copies {T : Type} (I : core.clone.Clone T) : Prop := ∀ a, I.clone a = ok a
/-- Rates are equal as ratios. -/
def SameRate (a b : terms.Rate) : Prop := a.numerator.val * b.denominator.val = b.numerator.val * a.denominator.val
def SameTerms (a b : terms.Terms) : Prop := a.shape = b.shape ∧ SameRate a.cap b.cap
/-- Values are equal just when all their fields are, and slots are ordered as numbers. -/
def Equalities : Prop :=
  Compares types.Slot.Insts.CoreCmpPartialEqSlot ∧ Compares types.Output.Insts.CoreCmpPartialEqOutput ∧
  Compares table.PublicKey.Insts.CoreCmpPartialEqPublicKey ∧ Compares table.Proof.Insts.CoreCmpPartialEqProof ∧
  Compares chain_tree.Layout.Insts.CoreCmpPartialEqLayout ∧ Compares chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey ∧
  Compares chain_tree.Proof.Insts.CoreCmpPartialEqProof ∧ Compares draw.Account.Insts.CoreCmpPartialEqAccount ∧
  Compares terms.Shape.Insts.CoreCmpPartialEqShape ∧ Compares verifier.Ticket.Insts.CoreCmpPartialEqTicket ∧
  Compares terms.Rate.Insts.CoreCmpPartialEqRate SameRate ∧ Compares terms.Terms.Insts.CoreCmpPartialEqTerms SameTerms ∧
  Compares verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey
    (fun a b => a.root = b.root ∧ SameTerms a.terms b.terms ∧ a.account = b.account) ∧
  ∀ a b : U32, types.Slot.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) ∧
    types.Slot.Insts.CoreCmpPartialOrdSlot.partial_cmp a b = ok (some (compare a.val b.val))
/-- A clone is the value itself. -/
def Clones : Prop :=
  Copies types.Slot.Insts.CoreCloneClone ∧ Copies types.Output.Insts.CoreCloneClone ∧
  Copies table.PublicKey.Insts.CoreCloneClone ∧ Copies table.Proof.Insts.CoreCloneClone ∧
  Copies chain_tree.Layout.Insts.CoreCloneClone ∧ Copies chain_tree.PublicKey.Insts.CoreCloneClone ∧
  Copies chain_tree.Proof.Insts.CoreCloneClone ∧ Copies draw.Account.Insts.CoreCloneClone ∧
  Copies draw.Beacons.Insts.CoreCloneClone ∧ Copies terms.Shape.Insts.CoreCloneClone ∧ Copies terms.Rate.Insts.CoreCloneClone ∧
  Copies terms.Terms.Insts.CoreCloneClone ∧ Copies verifier.PublicKey.Insts.CoreCloneClone ∧
  Copies verifier.Ticket.Insts.CoreCloneClone ∧ Copies owner.Candidate.Insts.CoreCloneClone
end VrfRefine.TableVrf
