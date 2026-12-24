import VrfRust.AsconRing.Funs
/-! # The crate's public constants -/
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Result ascon_ring_vrf
/-- The size of a ring, the lengths in bytes of keys, proofs and the prover's coins, and the copy of a public key. -/
def Constants : Prop :=
  params.RING_SIZE.val = 1024 ∧ keys.SecretKey.BYTES.val = 20 ∧ keys.PublicKey.BYTES.val = 40 ∧
  proof.Proof.BYTES.val = 4428 ∧ params.COIN_BYTES ⦃ n => n.val = 60 ⦄ ∧
  ∀ k, keys.PublicKey.Insts.CoreCloneClone.clone k = ok k
end VrfRefine.AsconRing
