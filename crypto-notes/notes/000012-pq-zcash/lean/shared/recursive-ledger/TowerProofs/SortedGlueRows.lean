import TowerProofs.TowerLeafRank
/-! The glue rows, with the rows of the expanded circuit sorted by kind and slot first. -/
namespace TowerProofs.SliceQuantum.Lf
def gF (l : Lf) : TowerField.Glue := let b := (Array.range 132).map fun j => l.nl.rows.filter fun q => q.kind = j / 44 ∧ q.slot = j % 44
  CellTableRel.glue gn fun k s I => ({ l.nl with rows := if k < 3 ∧ s < 44 then b.getD (44 * k + s) [] else l.nl.rows } : ReferenceVerifier.NL).G l.pm k s I
@[csimp] theorem g_fast : @g = @gF := by
  funext l; unfold g gF; dsimp only; congr 1; funext k s I; split; swap; rfl
  next h =>
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos (by omega), Option.map_some, Option.getD_some, show (44 * k + s) / 44 = k by omega, show (44 * k + s) % 44 = s by omega]
  unfold ReferenceVerifier.NL.G; dsimp only; generalize l.nl.rows = r
  induction r with
  | nil => rfl
  | cons q r ih =>
    rw [List.filter_cons, List.flatMap_cons, ih]
    by_cases c : q.kind = k ∧ q.slot = s
    · rw [if_pos (decide_eq_true c), List.flatMap_cons]
    · rw [if_neg (mt of_decide_eq_true c), if_neg fun x => c ⟨x.1, x.2.1⟩]; rfl
end TowerProofs.SliceQuantum.Lf
