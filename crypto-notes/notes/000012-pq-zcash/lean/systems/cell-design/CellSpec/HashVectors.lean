import CellSpec.UpdateRelation
/-! The hashes of the relations against BLAKE3. Key and input pattern (byte i is i mod 251) are those of its published test vectors,
which include the lengths 0, 64 and 128 bytes. The other values are from the reference implementation. -/
namespace Cell.Vectors
open TowerField Leaf ClearedLeafRows
def key : Dg := ⟨0x6874207374616877, 0x687369766c452065, 0x6f662064726f7720, 0x646e656972662072⟩
def input (words : Nat) : List K := (List.range words).map fun i => n64 ((List.range 8).map fun j => (8 * i + j) % 251 * 256 ^ j).sum
theorem keyed : [0, 8, 16, 40].map (fun n => KHw key (input n)) =
   [⟨0x763ced0456b7b292, 0x928a2c39626f9d1f, 0xe77395f0a30ead27, 0x260dd64e8a49f183⟩, ⟨0x0d7027f336ed8cba, 0x3b7a201a0b123f21, 0x416f58280533048c, 0xe6b7ccd9f7f2094d⟩,
    ⟨0x6772457755e14fb0, 0xbe937d943c6f3bff, 0x7986014b3a7e1e58, 0xec28a6f686af5e12⟩, ⟨0xe802891a61400708, 0xa1f39a972a750d93, 0xfabad5f02d976550, 0x2e3da3e01946d402⟩] := by decide +kernel
theorem two_chunks : KHw key (input 129) = ⟨0xb25620961c0d8317, 0x029a28843c984636, 0xc7077b6371d871db, 0x91101b4bfdd2bf45⟩ := by decide +kernel
theorem suffixed : prf key (ofL (input 4)) 2 = ⟨0xba2e9aea63f04c12, 0x749cc3b4ff9e164f, 0x1a84186c3fca5ebd, 0x86a2e273f555f796⟩ ∧ xof96 key (ofL (input 4)) =
   (⟨0x7947c8b1a5773d2c, 0xf1652727b411a31d, 0x8ec85683c46a5b81, 0x358b42d4238f3dd7⟩, ⟨0x404be92efa8b9d77, 0x22ae68d342851e16, 0xc77fca32864feebf, 0xb37a1e1a60fae986⟩,
    ⟨0x34c764583e47bd27, 0x8235775b908a0185, 0x9a1151fa3987ba6d, 0x7c5bc5e5b4b43976⟩) := by decide +kernel
theorem derived : kd ⟨"test", 0, 0, 0, 0, fun _ => 0⟩ "nf" = ⟨0x4cd6579c2cf2d4ac, 0xb5f19a5f6e8dfa8d, 0x964f7b2921415b46, 0x504b28f974c49c55⟩ := by decide +kernel
end Cell.Vectors
#print axioms Cell.Vectors.keyed
