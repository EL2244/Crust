import VrfRust.AsconVrf.Funs
/-! # The crate's public constants, comparisons and copies -/
namespace VrfRefine.AsconVrf
open Aeneas Aeneas.Std Result ascon_vrf
open lean.params (Params)
/-- The list of parameter sets, the default among them, and the lengths of keys in bytes. -/
def Values : Prop :=
  Params.ALL.val = [.Recommended, .Fast, .Slow] ∧ Params.Insts.CoreDefaultDefault.default = ok .Recommended ∧
  vrf.SecretKey.BYTES ⦃ n => n.val = 33 ⦄ ∧ vrf.PublicKey.BYTES ⦃ n => n.val = 56 ⦄
/-- == answers yes just on equal values, and != just on the others. -/
def Compares {T : Type} (I : core.cmp.PartialEq T T) : Prop :=
  ∀ a b, I.eq a b ⦃ r => r = true ↔ a = b ⦄ ∧ I.ne a b ⦃ r => r = true ↔ a ≠ b ⦄
def Copies {T : Type} (I : core.clone.Clone T) : Prop := ∀ a, I.clone a = ok a
/-- Values are equal just when all their fields are. -/
def Equalities : Prop :=
  Compares Params.Insts.CoreCmpPartialEqParams ∧ Compares vrf.PublicKey.Insts.CoreCmpPartialEqPublicKey ∧
  Compares vrf.Output.Insts.CoreCmpPartialEqOutput ∧ Compares lean.proof.Proof.Insts.CoreCmpPartialEqProof ∧
  Compares error.Error.Insts.CoreCmpPartialEqError
/-- A clone is the value itself. -/
def Clones : Prop :=
  Copies Params.Insts.CoreCloneClone ∧ Copies vrf.SecretKey.Insts.CoreCloneClone ∧ Copies vrf.PublicKey.Insts.CoreCloneClone ∧
  Copies vrf.Output.Insts.CoreCloneClone ∧ Copies lean.proof.Proof.Insts.CoreCloneClone ∧ Copies error.Error.Insts.CoreCloneClone
def Constants : Prop := Values ∧ Equalities ∧ Clones
end VrfRefine.AsconVrf
