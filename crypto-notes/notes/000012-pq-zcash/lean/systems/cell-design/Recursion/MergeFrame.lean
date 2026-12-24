import Recursion.Merge
/-! The clauses of MergeOk other than the program's can be met on a toy merge, for any hashes. -/
namespace Recursion
open TowerField RowChecker Leaf Cell
/-- A merge with id 8 and level 2 of two children with id 1, which are merges of level 1 if child is given. -/
def pairMerge (format : Format) (child : Option Format) (shape : Prog.Sh) (wide : Bool) : Merge :=
  ⟨8, 2, 2, 2, [(1, 1, 1)], format, child, shape, wide, false⟩
/-- Its output on the leaves a and b: the root joins them. -/
def pairOut (h : Hashes) (child : Option Format) (reg a b : Dg) (cacc acc : List K) (regs : Reg → T) : MergeOut K h.Wit (Reg → T) :=
  ⟨reg, h.join a b, 2, fun i => let s := if i = 0 then a else b
    if child.isSome then ⟨1, 1, h.agg ([1, 1] ++ reg.l ++ s.l ++ cacc), s, [1], cacc, h.none⟩ else ⟨1, 0, s, s, [1], [], h.none⟩, acc, regs⟩
/-- The first four clauses of MergeOk hold with the digest of the merge's statement as public input, so MergeOk is left with the program's clause. -/
theorem merge_frame (h : Hashes) (format child shape wide reg a b cacc acc regs) :
    let n := pairMerge format child shape wide; let f := pairOut h child reg a b cacc acc regs
    let y := (([0] ++ (h.agg ([8, 2] ++ reg.l ++ (h.join a b).l ++ acc)).l ++ [8, 2, 0]).getD · 0)
    (((⟨y 1, y 2, y 3, y 4⟩ : Dg) = h.agg ([n64 n.id, f.level] ++ f.reg.l ++ f.root.l ++ f.acc) ∧ y 5 = n64 n.id ∧ y 6 = f.level ∧ y 7 = 0) ∧
      ((n64 n.lo).toNat ≤ f.level.toNat ∧ f.level.toNat ≤ (n64 n.hi).toNat) ∧ (∀ i < n.k, KidOk h n f.reg f.level (f.kid i)) ∧
      Joined h (fun i => (f.kid i).leaf) n.k.log2 0 f.root) ∧ (MergeOk h n y f ↔ Accepts wide n.program (f.inputs 0 1 2) regs) := by
  intro n f y
  have k : ∀ i < n.k, KidOk h n f.reg f.level (f.kid i) := fun _ _ => by
    cases child
    exacts [⟨0, Nat.one_pos, rfl, rfl, rfl, rfl, rfl⟩, ⟨0, Nat.one_pos, rfl, rfl, le_rfl, le_rfl, (by decide : (1 : K).toNat < (2 : K).toNat), rfl⟩]
  have j : Joined h (fun i => (f.kid i).leaf) n.k.log2 0 f.root := by
    rw [show Nat.log2 n.k = 1 from (by decide : Nat.log2 2 = 1)]; cases child <;> exact ⟨a, b, rfl, rfl, .inr rfl⟩
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, le_rfl⟩, k, j⟩, (·.recursion), fun r => ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, le_rfl⟩, k, j, r⟩⟩
end Recursion
#print axioms Recursion.merge_frame
