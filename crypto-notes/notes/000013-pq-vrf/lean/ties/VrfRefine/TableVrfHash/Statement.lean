import VrfRust.TableVrfHash.Funs
import VrfRefine.TableVrf.Statement.Calls
import VrfRefine.TableVrfHash.Statement.Sha256
import Vrf.Hash.ChainTree.Statement
import Vrf.Hash.Lottery.Statement.Fixed
/-! # The hash module of the crate table-vrf is SHA-256 on the model's strings

The translation reads the portable compression function. The module x86, which picks a build of it at run time, is not read. -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Rust table_vrf_hash Vrf.Hash
open Common (Bytes)
open TableVrf (spell lane Computes)
open Standards (first)
open Standards.Fips180 (Word SHA256.processBlock)
abbrev single := U32.Insts.Table_vrfSha256Word
def bits (l : List U32) : List (Word 32) := l.map (·.bv)
/-- The compression function on one block, and on a block in each of sixteen lanes. -/
def Compresses : Prop :=
  (∀ h b, sha256.compress.single h b ⦃ y => bits y.val =
    (SHA256.processBlock (first 8 (bits h.val) (by simp [bits])) (first 16 (bits b.val) (by simp [bits]))).toList ⦄) ∧
  ∀ h b, sha256.compress.lanes h b ⦃ y => ∀ i < 16, sha256.compress.single (lane h i) (lane b i) = ok (lane y i) ⦄
/-- The hasher on any byte string. -/
def Digests : Prop := ∀ m : Slice U8, (sha256.Sha256.new single >>= (sha256.Sha256.finish_with single · m)) ⦃ y =>
  spell y.val = Sha256.sha256 (bytes m.val) ⦄

/-- The two translations each declare the hasher's state. -/
def there {W : Type} (s : sha256.Sha256 W) : table_vrf.sha256.Sha256 W := ⟨s.state, s.block, s.words_absorbed⟩
def here {W : Type} (s : table_vrf.sha256.Sha256 W) : sha256.Sha256 W := ⟨s.state, s.block, s.words_absorbed⟩
/-- The functions of hash.rs as the outside calls. -/
@[reducible] def crate : table_vrf.Ext where
  hash_parent := hash.parent
  hash_step := hash.step
  hash_chain_end_lanes := hash.chain_end_lanes
  hash_step_lanes := hash.step_lanes
  hash_chain_end := hash.chain_end
  hash_chain_output := hash.chain_output
  hash_salt := hash.salt
  hash_table_secret := hash.table_secret
  hash_table_secret_lanes := hash.table_secret_lanes
  hash_leaf := hash.leaf
  hash_leaf_lanes := hash.leaf_lanes
  hash_parent_lanes := hash.parent_lanes
  hash_table_output := hash.table_output
  hash_draws r a c j x := hash.draws r a c j x >>= fun d => ok (there d)
  hash_draws_lanes r a c j x := hash.draws_lanes r a c j x >>= fun d => ok (there d)
  hash_gap_draw d := hash.gap_draw (here d)
  hash_gap_draw_lanes d := hash.gap_draw_lanes (here d)
  hash_value_draw d := hash.value_draw (here d)
abbrev sha : Bytes → Node := fun m => fix 32 (Sha256.sha256 m)
/-- SHA-256 has 32 bytes, and the crate's hash functions compute it at the points of the model, with no premise. -/
def Joins : Prop := (∀ m, (Sha256.sha256 m).length = 32) ∧ Computes sha crate
/-- Distinct points of one scheme reach SHA-256 as distinct strings. -/
def Separates : Prop := Separated ∧ Lottery.Encoded
end VrfRefine.TableVrfHash
