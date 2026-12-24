import CellSpec.AbsenceGadgets
import CellSpec.WideSoundness
namespace ClearedLeafRows
open TowerField RowChecker Leaf
/-- Valid with either block: narrow (Block.Sat) or wide (carry block) -/
def ValidW (o zb cap : Nat) (g : Glue) (w : Nat → K) : Prop := w o = 1#64 ∧ (∀ b, zb ≤ b → b < cap → Block.Sat (blk w b) ∨ Wide.Sat (blk w b)) ∧ g.Sat w
theorem ValidW.bk {o zb cap g w} (h : ValidW o zb cap g w) (b) (p : zb ≤ b) (q : b < cap) : BK false (blk w b) :=
  (h.2.1 b p q).elim .of fun s => ⟨(Wide.wide_sound _ s).1, (Wide.wide_sound _ s).2, nofun⟩
def checkX (P : Cell.Par) (o zb cap : Nat) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) (c nh : Nat) : Except String ((D Kv × D Kv × (Wv → FW)) × Leaf.St) :=
  ((@clearingG ⟨o, zb, cap, R, cols, find, fun _ => True, false⟩ P c).run ⟨0, nh, zb, .replicate R.size false⟩).map fun r => (r.1.1, r.2)
/-- In a node whose rows g pass the checker, the linear forms d (the verified child's digest) and out (the map leaf) obey ClearingLeaf on values extracted by ex. -/
theorem clearing_sound {P o zb cap g cols find c nh d out ex s} (h : checkX P o zb cap (tableK g) cols find c nh = .ok ((d, out, ex), s)) (hc : c ≤ 68) (w : Wv) (hw : ValidW o zb cap g w) :
    ClearingLeaf P c (d.e w) (out.e w) (ex w).nf0 (ex w).rt0 (ex w).nf1 (ex w).rt1 (ex w).u0 (ex w).u1 := by
  unfold checkX at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r =>
    have := r.1.2 w ⟨hw.1, hw.bk, tableK_holds hw.2.2, fun _ _ _ => trivial⟩ hc
    have e : r.1.1 = (d, out, ex) := by injection h with h; exact congrArg Prod.fst h
    rw [e] at this; obtain ⟨a, b, f⟩ := this; rw [← a, ← b]; exact f
end ClearedLeafRows
#print axioms ClearedLeafRows.clearing_sound
