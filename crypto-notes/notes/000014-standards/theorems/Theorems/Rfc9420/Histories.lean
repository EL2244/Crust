import Theorems.Rfc9420.Tree

/-! The trees in the figures, as the operations produce them. -/
namespace Standards.Rfc9420.Example
open Rfc8032 (ascii)
open Rfc9846 (uint32)

/-- What a Commit does to the tree: members are removed and added, and if it has a path, then the leaf of the sender and
the nodes on its filtered direct path get these keys. -/
def commit (removed : List uint32) (added : String) (path : Option (uint32 × String)) (t : RatchetTree) :
    Option RatchetTree := do
  let list : Proposals := removed.map (⟨⟨.member, 0⟩, .remove, ⟨·⟩⟩) ++
    added.toList.map fun c => ⟨⟨.member, 0⟩, .add, ⟨1, 1, [], leafNode c, [], []⟩⟩
  let (t, _) ← list.apply ⟨⟨{}, 1, [], 0, [], [], []⟩, t, []⟩
  let some (sender, c :: keys) := path.map (Prod.map id String.toList) | t
  let (L, _) ← t.tree.member sender
  let (s, parent_hash) ← setDirectPath MLS_128_DHKEMP256_AES128GCM_SHA256_P256 t.tree L
    (keys.map fun c => [.ofNat 8 c.toNat])
  return ⟨s.setLeaf L (some { leafNode c with leaf_node_source := .commit, select := parent_hash })⟩

def created : Option RatchetTree := some ⟨.leaf (leafNode 'A')⟩

/-- 4.2: A creates a group with B, C and D. -/
theorem views : (created >>= commit [] "BCD" (some (0, "AXY"))).map (show' ·.tree) =
    some (show' (tree none' 2 "AXBYC_D".toList)) := by
  decide +kernel

/-- Figure 15, Table 3. -/
theorem figure15 :
    let t := tree (fun c => if c = 'Z' then [2] else []) 2 "AXBYCZD".toList
    (commit [] "" (some (1, "Bxy")) ⟨t⟩).map (show' ·.tree) =
      some (show' (tree (fun c => if c = 'Z' then [2] else []) 2 "AxByCZD".toList)) ∧
    (t.filteredDirectPath (.right (.left .root))).map (recipients t []) =
      [some [ascii "A"], some [ascii "Z", ascii "C"]] := by
  decide +kernel

/-- A: the trees in Figures 11, 10 and 21. Keys that the figures do not show have small letters. -/
theorem origins :
    (created >>= commit [] "BCDEFG" (some (0, "Atuw")) >>= commit [] "" (some (5, "FXyw")) >>=
      commit [2, 3] "" (some (6, "GYw")) >>= commit [] "" (some (1, "BTW"))).map (show' ·.tree) =
      some (show' (tree none' 3 "ATB____WEXFYG__".toList)) ∧
    (created >>= commit [] "BCDEFGHIJ" (some (0, "Aabcd")) >>= commit [] "" (some (5, "FYbcd")) >>=
      commit [1, 2] "" (some (3, "DXcd")) >>= commit [6] "" (some (8, "Ied")) >>= commit [] "B" none).map
      (show' ·.tree) = some (show' (tree (fun c => if c = 'X' ∨ c = 'd' then [1] else []) 4
        "A_BX__D_EYF___HdIeJ____________".toList)) ∧
    (created >>= commit [] "BCDEFG" none >>= commit [5] "" (some (0, "ATUw")) >>= commit [] "" (some (4, "EYW")) >>=
      commit [] "F" none).map (show' ·.tree) =
      some (show' (tree (fun c => if c = 'W' ∨ c = 'Y' then [5] else []) 3 "ATBUC_DWE_FYG__".toList)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A: when D removes C, the node Z is not on its filtered direct path. The operations lead to a tree in which Z is
blank, and not to that in Figure 13. -/
theorem origin_figure13 :
    let t := created >>= commit [] "BCD" none >>= commit [] "" (some (1, "BXY"))
    (t >>= commit [2] "" (some (3, "DZY"))).isNone ∧
    (t >>= commit [2] "" (some (3, "DY")) >>= commit [] "C" (some (1, "BXY"))).map (show' ·.tree) =
      some (show' (tree none' 2 "AXBYC_D".toList)) := by
  decide +kernel

/-- Figure 30. -/
def evolution : List (Option RatchetTree) :=
  [commit [] "B" (some (0, "AX")), commit [] "CD" (some (1, "bxY")), commit [] "" (some (2, "czy"))].scanl (· >>= ·)
    created

theorem figure30 : evolution.map (·.map (show' ·.tree)) = [some (show' (tree none' 0 "A".toList)),
    some (show' (tree none' 1 "AXB".toList)), some (show' (tree none' 2 "AxbYC_D".toList)),
    some (show' (tree none' 2 "AxbyczD".toList))] := by
  decide +kernel

end Standards.Rfc9420.Example
