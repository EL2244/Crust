import VrfRust.Rotatable.Funs
/-! # The crate's public constants, accessors and copies -/
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf
/-- Lengths in bytes, the most labels in a direct proof, and the range of shards. -/
def Sizes : Prop :=
  keys.Label.BYTES.val = 40 ∧ keys.PublicKey.BYTES.val = 56 ∧ direct.DirectProof.MAX_LABELS.val = 2 ^ 16 ∧
  rotation.Rotation.MIN_SHARD ⦃ n => n.val = 2 ^ 15 ⦄ ∧ rotation.Rotation.MAX_SHARD ⦃ n => n.val = 2 ^ 20 ⦄
/-- A public key tells its size, and its parity is that of its seed. -/
def Accessors : Prop := ∀ pk : keys.PublicKey,
  pk.key_size = ok pk.size ∧ pk.parity = ok (if pk.seed.val % 2 = 0 then .Even else .Odd)
/-- A clone is the value itself. -/
def Copies : Prop :=
  (∀ a, ascon.KeySize.Insts.CoreCloneClone.clone a = ok a) ∧ (∀ a, keys.Parity.Insts.CoreCloneClone.clone a = ok a) ∧
  (∀ a, keys.Label.Insts.CoreCloneClone.clone a = ok a) ∧ (∀ a, keys.PublicKey.Insts.CoreCloneClone.clone a = ok a) ∧
  (∀ a, direct.KeyProof.Insts.CoreCloneClone.clone a = ok a) ∧ (∀ a, direct.DirectProof.Insts.CoreCloneClone.clone a = ok a) ∧
  ∀ a, rotation.RotationProof.Insts.CoreCloneClone.clone a = ok a
def Constants : Prop := Sizes ∧ Accessors ∧ Copies
end VrfRefine.Rotatable
