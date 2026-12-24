import VrfRefine.Rotatable.Statement
/-! # Values and their bytes

The other claims read proofs as bytes. A proof that a prover returns is the value that its bytes give, so these claims also
cover a verifier that takes the value itself or a clone of it. -/
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency.Bytes
section
variable {α : Type} (read : Slice U8 → Result (core.result.Result α error.Error)) (write : α → Result (alloc.vec.Vec U8))
/-- If r holds a value, its bytes are read as this value. -/
def Reread (r : core.result.Result α error.Error) : Prop := ∀ π, r = .Ok π → write π ⦃ v => read v.deref = ok (.Ok π) ⦄
/-- The value that is read from a string is written as this string. -/
def Rewrites : Prop := ∀ b, read b ⦃ r => ∀ π, r = .Ok π → write π ⦃ v => v.val = b.val ⦄ ⦄
end
structure Values {cap : ℕ} (g : Table cap) [X : Ext] (long : Bool) : Prop where
  keyBytes : Rewrites (direct.KeyProof.from_bytes (size long)) direct.KeyProof.to_bytes
  labelsBytes : Rewrites (direct.DirectProof.from_bytes (size long)) direct.DirectProof.to_bytes
  rotationBytes : Rewrites (rotation.RotationProof.from_bytes (size long)) rotation.RotationProof.to_bytes
  secretBytes : Rewrites (keys.SecretKey.from_bytes (size long)) keys.SecretKey.to_bytes
  pubBytes : ∀ b, keys.PublicKey.from_bytes (size long) b ⦃ r => ∀ pk, r = .Ok pk → pk.to_bytes ⦃ v => v.val = b.val ⦄ ⦄
  key : ∀ (G : Type) I (s s' : G) b sk k, IsSecret g long sk k → b.length = 16 * 14 → Draws I s b s' →
    direct.SecretKey.prove_knowledge I sk s ⦃ r _ => Reread (direct.KeyProof.from_bytes (size long)) direct.KeyProof.to_bytes r ⦄
  labels : ∀ (T G : Type) J f (xs : Slice T) I (s s' : G) b sk k, Reads J f → IsSecret g long sk k → b.length = 16 * 14 →
    Draws I s b s' → direct.SecretKey.prove J I sk xs s
      ⦃ r _ => Reread (direct.DirectProof.from_bytes (size long)) direct.DirectProof.to_bytes r ⦄
  /-- On all rows, true or not. -/
  rotation : ∀ (G : Type) I (s s' : G) b old new k k' r₀ r (y y' : Slice keys.Label), IsSecret g long old k → IsSecret g long new k' →
    rotation.Rotator.impl.new old new = ok (.Ok r₀) → Keeps r₀ r → b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21)) →
    Draws I s b s' → rotation.Rotator.prove I r y y' s
      ⦃ π _ _ => Reread (rotation.RotationProof.from_bytes (size long)) rotation.RotationProof.to_bytes π ⦄
/-- A clone is equal to its source. -/
structure Clones : Prop where
  label : ∀ y, keys.Label.Insts.CoreCloneClone.clone y = ok y
  pub : ∀ pk, keys.PublicKey.Insts.CoreCloneClone.clone pk = ok pk
  key : ∀ π, direct.KeyProof.Insts.CoreCloneClone.clone π = ok π
  labels : ∀ π, direct.DirectProof.Insts.CoreCloneClone.clone π = ok π
  rotation : ∀ π, rotation.RotationProof.Insts.CoreCloneClone.clone π = ok π
end VrfRefine.Rotatable
