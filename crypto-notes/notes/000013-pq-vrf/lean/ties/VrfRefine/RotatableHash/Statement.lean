import VrfRust.RotatableHash.Funs
import VrfRefine.Rotatable.Statement.Calls
import Fips204.Statement.Keccak
/-! # The hash module of the crate rotatable-vrf is SHAKE on the model's texts -/
namespace VrfRefine.RotatableHash
open Vrf.Transparency.Bytes rotatable_hash
open Rotatable (Table Computes)

/-- The output stream at a point. -/
def stream (z : Pt) : ℕ → Fin 256 := z.text.elim Fips204.Keccak.shake128 Fips204.Keccak.shake256
/-- The first cap bits of each stream. -/
def shake (cap : ℕ) : Table cap := fun z => .ofNat _ (number ((List.range ((cap + 7) / 8)).map (stream z)))
/-- The two translations each declare the first message. -/
def here (f : rotatable_vrf.vole.proof.First) : vole.proof.First := ⟨f.salt, f.layout, f.commitments, f.corrections, f.garbled⟩
/-- The functions of hash.rs as the outside calls. -/
@[reducible] def crate : rotatable_vrf.Ext where
  hash_last := hash.last
  hash_weight := hash.weight
  hash_third := hash.third
  hash_tree := hash.tree
  hash_second := hash.second
  hash_line := hash.line
  hash_label := hash.label
  hash_leaf := hash.leaf
  hash_seed_point := hash.seed_point
  hash_first_of_key s y f := hash.first_of_key s y (here f)
  hash_input := hash.input
  hash_first_of_lookup s y l f := hash.first_of_lookup s y l (here f)
  hash_alpha := hash.alpha
  hash_beta := hash.beta
  hash_first_of_shard s y c r f := hash.first_of_shard s y c r (here f)
  hash_inner := hash.inner
  hash_circuit := hash.circuit
  hash_rows := hash.rows
/-- **The crate's hash functions compute SHAKE at the points of the model.** The longest answer of fixed size has 384 bits. -/
def Joins : Prop := ∀ cap, 384 ≤ cap → Computes crate (shake cap)
end VrfRefine.RotatableHash
