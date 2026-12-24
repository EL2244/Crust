import VrfRust.AsconRing.Funs
import VrfRust.AsconRingHash.Funs
/-! # The translated module oracle as the outside calls of the crate

The two translations each have their own copy of the types Suite, Ring, Statement and Leaf. -/
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Result ascon_ring_hash

def suite : ascon_ring_vrf.params.Suite → params.Suite | .Aes => .Aes | .Shake => .Shake
def leaf (l : voleith.tree.Leaf) : ascon_ring_vrf.voleith.tree.Leaf := ⟨l.commitment, l.tape⟩
@[reducible] def crate : ascon_ring_vrf.Ext where
  oracle_key_point := oracle.key_point
  oracle_input_point := oracle.input_point
  oracle_output := oracle.output
  oracle_ring := oracle.ring
  oracle_statement s := oracle.statement ⟨suite s.suite, ⟨s.ring.keys, s.ring.hash⟩, s.input, s.message⟩
  oracle_nodes u := oracle.nodes (suite u)
  oracle_leaves u h p s := do let o ← oracle.leaves (suite u) h p s; ok (.from (o.val.map leaf) (by simp))
  oracle_labels := oracle.labels
  oracle_first_message := oracle.first_message
  oracle_line_matrix u := oracle.line_matrix (suite u)
  oracle_second_message := oracle.second_message
  oracle_constraint_weights u := oracle.constraint_weights (suite u)
  oracle_third_message := oracle.third_message
  oracle_grinding := oracle.grinding
end VrfRefine.AsconRingHash
