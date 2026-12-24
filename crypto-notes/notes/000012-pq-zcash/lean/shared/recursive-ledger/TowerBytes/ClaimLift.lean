import TowerBytes.TwoLaneImageTest
/-! The lift of I.claim is BLAKE3 of 128 bytes: the tag block of the image's section 3, D, the anchor. -/
set_option maxRecDepth 20000
namespace TowerProofs.ByteImages.FTwoLanes
open SlotProgramsModel SliceQuantum TL Leaf
theorem tree_one {k key m} (l : m.length = 16) : ∀ h, BlakeCipher.tree k key h 0 true m = BlakeCipher.chunk k 0 64 true 1 true key m
  | 0 => by rw [BlakeCipher.tree, l]
  | h + 1 => by rw [BlakeCipher.tree, if_pos (by have := Nat.two_pow_pos h; omega), tree_one l]
attribute [local irreducible] Rows.E w64 sec BlakeCipher.low in
theorem hsh_hash (I : Im) (D A u : Dg) : Hsh Nt.RealB I.h (pq D) (pq A) (pq u) ↔ BlakeCipher.cvD (hashW (ws (sec I.m 3) 1024 8 ++ D.l ++ A.l)) = u := by
  have e : hashW (ws (sec I.m 3) 1024 8 ++ D.l ++ A.l) = BlakeCipher.low (Rows.E (mkIn 0 LF2 [I.h.1, I.h.2, (pq D).1, (pq D).2, (pq A).1, (pq A).2])) := by
    simp only [mkIn, Im.h, tagLift, pq, d2, List.getD_cons_zero, List.getD_cons_succ, lo_q2, hi_q2]; rw [hashW, BlakeCipher.b3, tree_one (by simp [ws, Leaf.D.l])]; rfl
  have d : ∀ y : Rows.D, y = d2 (pq u).1 (pq u).2 ↔ BlakeCipher.cvD y = u := fun y => by cases y; cases u; simp only [pq, d2, lo_q2, hi_q2, BlakeCipher.cvD, Rows.D.mk.injEq, Leaf.D.mk.injEq]
  rw [e, ← d]
  exact ⟨fun ⟨o, a, b⟩ => (show o = Rows.E _ from a) ▸ (dq_out (mkIn 0 0 []) o).symm.trans b, fun a => ⟨Rows.E _, rfl, (dq_out (mkIn 0 0 []) _).trans a⟩⟩
#print axioms hsh_hash
end TowerProofs.ByteImages.FTwoLanes
