import Recursion.Merge
import CellSpec.KeyedUpdate
/-! The hashes of merge circuits in the keyed-data mode, for Recursion.merge_sound. -/
namespace Recursion
open TowerField RowChecker Leaf Cell ClearedLeafRows.SharedGadgets.Keyed
def keyedData (P : Cell.Par) (c : Nat) : Hashes := ⟨Hagg P, Hsn P, Option KeyedTrie.Out, none,
  fun d out u => ∃ x ∈ u, c ≤ 68 → KeyedTrie.Cleared P c d out x.nf0 x.rt0 x.nf1 x.rt1 x.u0 x.u1⟩
def keyedDataG (P : Cell.Par) (c : Nat) [Ctx] : Gadgets (keyedData P c) where
  agg m := chainG P "agg" 2 m
  join a b := do let ⟨r, h⟩ ← Cell.HG P "sn" (a.l ++ b.l); pure ⟨r, by sp; rw [h, ev_app, ev_l, ev_l]; rfl⟩
  cleared := do let ⟨r, h⟩ ← KeyedTrie.clearedG P c; pure ⟨(r.1, r.2.1, fun w => some (r.2.2 w)), fun w hw => ⟨_, rfl, h w hw⟩⟩
end Recursion
