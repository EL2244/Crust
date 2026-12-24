import Vrf.Symmetric.Sets.Witness.Crate
/-! # The simulator's records exist for the crate's sets -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Classical Common Vole Vole.Cipher
theorem kept (F : Sets) (a : F.I) (h : Dg) (c : Blk) : ∃ m : Kept a, ∀ i, install m (.inl (.delta h i)) = some c :=
  ⟨⟨(0 : Dg), ⟨(), 0, 0, (fun _ => 0 : (F.P a).G.Pos → Blk), 0, (), 0, (), fun _ => (), 0, 0, ⟨0, Nat.two_pow_pos 32⟩⟩,
    (0, 0, 0, 0), h, 1, fun _ => c⟩, fun _ => if_pos rfl⟩
/-- Under each of the crate's three sets the simulator has a record for any last digest, which answers the counters under it. -/
theorem kept_met (In : Type) (s : (Coded.sets In).I) (h : Dg) (c : Blk) :
    ∃ m : Kept (F := Coded.sets In) s, ∀ i, install m (.inl (.delta h i)) = some c := kept _ s h c
end Vrf.Symmetric.Sets
