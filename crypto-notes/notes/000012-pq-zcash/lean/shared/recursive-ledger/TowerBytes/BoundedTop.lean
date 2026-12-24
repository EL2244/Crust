import TowerBytes.TwoLaneImageTest
/-! The tail of a bounded top as a node builds it, and what the claim then says. -/
namespace TowerProofs.SliceQuantum.TL
open Leaf
/-- 16 bounds a word, u16 little endian -/
def packU (u : List ℕ) : List Dg := (List.range ((u.length + 15) / 16)).map fun i => let a := fun k => u.getD (16 * i + k) 0 % 2 ^ 16
  let w := fun k => BitVec.ofNat 64 (a k + 2 ^ 16 * (a (k + 1) + 2 ^ 16 * (a (k + 2) + 2 ^ 16 * a (k + 3)))); ⟨w 0, w 4, w 8, w 12⟩
def tailU (t : List Dg) (u : List ℕ) : List Dg := t ++ (packU u ++ [mark])
theorem tabU_tail {l t : List Dg} {u j} (e : l.length = 2 * u.length) (h : j < u.length) : tabU l.length (l ++ tailU t u) (2 * j) = t.take (u.getD j 0 % 2 ^ 16 + 1) := by
  have p : (packU u).length = (u.length + 15) / 16 := by simp [packU]
  have b : (l ++ tailU t u).toArray.back? = some mark := by simp [tailU, ← List.append_assoc]
  have n : naL l.length (l ++ tailU t u).toArray = t.length := by rw [naL, if_pos b]; simp [tailU, p]; omega
  have q : 2 * j / 32 < (u.length + 15) / 16 := by omega
  have g : (l ++ tailU t u).toArray.getD (l.length + t.length + 2 * j / 32) mark = (packU u)[2 * j / 32]'(p ▸ q) := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, tailU, add_assoc, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      List.getElem?_append_left (p ▸ q), List.getElem?_eq_getElem (p ▸ q)]; rfl
  rw [tabU, bnd, if_pos b, n, g, List.drop_left, tailU, List.take_left]
  simp only [packU, List.getElem_map, List.getElem_range, D.l]
  obtain ⟨i, r, k, s, m, rfl⟩ : ∃ i, ∃ r < 4, ∃ s < 4, j = 16 * i + (4 * r + s) := ⟨j / 16, j / 4 % 4, by omega, j % 4, by omega, by omega⟩
  rw [show 2 * (16 * i + (4 * r + s)) / 32 = i by omega, show 2 * (16 * i + (4 * r + s)) / 8 % 4 = r by omega, show 2 * (16 * i + (4 * r + s)) / 2 % 4 = s by omega]
  congr 2
  interval_cases r <;> interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] <;> omega
/-- no mark: the whole table -/
theorem tabU_plain {l t : List Dg} {J} (m : t.getLast? ≠ some mark) (z : t ≠ []) (h : t.length ≤ 2 ^ 16) : tabU l.length (l ++ t) J = t := by
  have b : ¬ (l ++ t).toArray.back? = some mark := by rwa [List.back?_toArray, List.getLast?_append_of_ne_nil _ z]
  have n : naL l.length (l ++ t).toArray = t.length := by rw [naL, if_neg b]; simp
  have := List.length_pos_iff.2 z
  rw [tabU, bnd, if_neg b, n, List.drop_left, List.take_length, List.take_of_length_le (by omega)]
end TowerProofs.SliceQuantum.TL
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum TL Leaf
/-- The bound: behind D of cell j stands an item on one of the first u_j + 1 anchors -/
theorem claim_bound {I : Im} {e i b} {l t : List Dg} {u j y} (c : I.claim e (i, (tailU t u).length, l ++ tailU t u, b)) (o : I.top i) (n : l.length = 2 * u.length) (m : l[2 * j]? = some y) :
    ∃ A ∈ t.take (u.getD j 0 + 1), ∃ v, Hsh Nt.RealB I.h (pq y) (pq A) (pq v) ∧ e (0, v) := by
  have k := (List.getElem?_eq_some_iff.1 m).1
  simp only [claim, List.length_append, Nat.add_sub_cancel] at c
  obtain ⟨A, a, x⟩ := (if_pos ⟨o, Nat.mul_mod_right ..⟩).mp (c _ k y ((List.getElem?_append_left k).trans m))
  rw [tabU_tail n (by omega)] at a
  exact ⟨A, List.take_subset_take_left _ (Nat.succ_le_succ (Nat.mod_le ..)) a, x⟩
#print axioms claim_bound
#print axioms tabU_plain
end TowerProofs.ByteImages.FTwoLanes.Im
