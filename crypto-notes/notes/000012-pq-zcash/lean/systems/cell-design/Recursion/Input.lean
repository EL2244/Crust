import Recursion.Program
import CellSpec.HighRows
import CellSpec.AbsenceNode
/-! A circuit with the advice that the checkers take: the columns, the lookup, the marks and some blocks. -/
namespace Recursion
open TowerField RowChecker Leaf Cell ClearedLeafRows
structure Input where
  (o zb cap : Nat) (g : Glue)
  (cols : Array Nat) (find : Row → Nat) (marks : Marks) (start parts head : Nat)
/-- the rows over words (tableK) and, in whole form, the product and dot rows that split into three -/
def tableB (g : Glue) : Array RowChecker.Row := tableK g ++
  (((g.mul.map (fun r => mulR r.1 r.2.1 r.2.2) ++ g.dot.map fun r => RowChecker.Row.mk r.1 r.2).filter fun r => (split r).length = 3).map normR).toArray
theorem tableB_holds {g : Glue} {w} (h : g.Sat w) : ∀ r ∈ tableB g, r.Holds w := by
  intro r hr; rcases Array.mem_append.1 hr with a | a
  · exact tableK_holds h r a
  · simp only [List.mem_toArray, List.mem_map, List.mem_filter, List.mem_append] at a
    obtain ⟨r, ⟨⟨q, m, rfl⟩ | ⟨q, m, rfl⟩, -⟩, rfl⟩ := a <;> rw [holds_norm]
    exacts [(holds_mul ..).2 (h.1 q m), h.2.2 q m]
/-- narrow shapes: all rows of the block hold in blocks zb..cap-1 -/
def Input.Valid (i : Input) (w : Wv) : Prop := w i.o = 1#64 ∧ (∀ b, i.zb ≤ b → b < i.cap → Full (blk w b)) ∧ i.g.Sat w
abbrev Input.narrow (i : Input) (R : Array Row) : Ctx := ⟨i.o, i.zb, i.cap, R, i.cols, i.find, Full, true⟩
abbrev Input.any (i : Input) (R : Array Row) (wide : Bool) : Ctx := ⟨i.o, i.zb, i.cap, R, i.cols, i.find, HiAt wide, !wide⟩
def Input.run {α} {p : α → Prop} (i : Input) (R : Array Row) (f : M {a // p a}) : Except String (α × Leaf.St) :=
  (f.run ⟨0, i.start, i.zb, .replicate R.size false⟩).map fun r => (r.1.1, r.2)
theorem Input.run_ok {α} {p : α → Prop} {i : Input} {R f a s} (h : i.run (p := p) R f = .ok (a, s)) : p a := by
  unfold Input.run at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r => cases h; exact r.1.2
theorem Input.Valid.v {i : Input} {w} (h : i.Valid w) : @V (i.narrow (tableB i.g)) w := ⟨h.1, fun b p q => .of (h.2.1 b p q).1, tableB_holds h.2.2, h.2.1⟩
/-- blocks of either kind -/
def Input.ValidAny (i : Input) (wide : Bool) (w : Wv) : Prop := if wide then w i.o = 1#64 ∧ (∀ b, i.zb ≤ b → b < i.cap → Wide.Sat (blk w b)) ∧ i.g.Sat w else i.Valid w
theorem Input.ValidAny.v {i : Input} {wide w} (hw : i.ValidAny wide w) : @V (i.any (tableB i.g) wide) w := by
  cases wide
  · exact ⟨hw.1, fun b p q => .of (hw.2.1 b p q).1, tableB_holds hw.2.2, fun b p q => .narrow (hi_sound _ (hw.2.1 b p q))⟩
  · exact ⟨hw.1, fun b p q => let s := Wide.wide_sound _ (hw.2.1 b p q); ⟨s.1, s.2, nofun⟩, tableB_holds hw.2.2, fun b p q => .wide (hw.2.1 b p q)⟩
end Recursion
