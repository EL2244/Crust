import VrfRefine.LatticeVrf.Statement.Calls
import VrfRust.LatticeVrfHash.Funs
import Fips204.Statement.Keccak
/-! # The hash module of lattice-vrf is SHAKE128 on the strings of SPEC.md, section 2 -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice

/-- The translation of hash.rs, as the outside calls. -/
@[reducible] def crate : Ext where
  Stream := lattice_vrf_hash.hash.Stream
  KeyHash := lattice_vrf_hash.hash.KeyHash
  InputHash := lattice_vrf_hash.hash.InputHash
  xof := lattice_vrf_hash.hash.xof
  fill := lattice_vrf_hash.hash.Stream.fill
  keyHash := lattice_vrf_hash.hash.KeyHash.new
  withInput := lattice_vrf_hash.hash.KeyHash.with_input
  stream := lattice_vrf_hash.hash.InputHash.stream
/-- A cache that expands the matrices at each call. -/
@[reducible] def eager (X : Ext) : Cache := ⟨fun i => keys.expand_shared >>= fun v => v.index_usize i⟩
def shake : Oracle := fun m i => Fips204.Keccak.shake128 m i
/-- The module computes SHAKE128 of FIPS 202, so the claims on calls hold with it. cache.rs is not translated: that LazyLock
meets Cached is taken on trust, and `eager` shows only that some cache does. -/
def Joins : Prop := Computes crate shake ∧ Cached crate (eager crate)
/-- Distinct uses reach the hash as distinct strings. H has the tag 3 of XOF, which no other call uses, keys have one length, and
the tags of each family differ. -/
def Separates : Prop := (∀ t t' d d', xofIn cat1 t d = xofIn cat1 t' d' → t = t' ∧ d = d') ∧
  (∀ pk pk' x x' t t' d d', pk.length = pk'.length → hashIn cat1 pk x t d = hashIn cat1 pk' x' t' d' → pk = pk' ∧ x = x' ∧ t = t' ∧ d = d') ∧
  (∀ t ∈ [hash.SHARED_MATRIX, hash.SECRETS, hash.BINDING_MATRIX], ∀ d pk x t' d', xofIn cat1 (byte t) d ≠ hashIn cat1 pk x t' d') ∧
  [hash.SHARED_MATRIX, hash.SECRETS, hash.BINDING_MATRIX].Nodup ∧ [hash.INPUT, hash.CHALLENGE, hash.OUTPUT, hash.COINS].Nodup
end VrfRefine.LatticeVrf
