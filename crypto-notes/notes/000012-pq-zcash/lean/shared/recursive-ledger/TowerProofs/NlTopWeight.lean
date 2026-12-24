import TowerProofs.NlChecks
import TowerProofs.NlGlueRows
/-! NL: the top weight (first part of GeneratorTree.H0). -/
open Finset
namespace TowerProofs.ReferenceVerifier
open CellTableRel NL Cx GlueRows GeneratorTree
attribute [local irreducible] instFintypeQ
theorem mon0 : ∀ l : List Q, ten (mon l) 0 = 1
  | [] => rfl
  | _ :: l => (one_mul _).trans (mon0 l)
attribute [local irreducible] bt sm ipk in
theorem GeneratorTree.h0a (π : FamilyFormats.Par) (s : NL) (ρ pm inst) : ∀ (c hp lp : LV) P, c.length = 8 * ((s.NI + 6) / 8 + 1) → (cx π ρ).Two hp lp P → (cx π ρ).D (s.uTop c hp lp) =
    TowerProofs.dot 4096 P fun p => ∑ h ∈ range (2 ^ (8 * ((s.NI + 6) / 8 + 1) - s.NI)), ten (mon (((cx π ρ).dl c).drop s.NI)) h * (N0 π s pm inst).uw h p := by
  intro c hp lp P lc ⟨l1, l2, t⟩
  generalize cx π ρ = C at *
  simp only [uTop, N0, nlQ]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le ((show 64 + 16 ≤ 2 ^ 7 by omega).trans (Nat.pow_le_pow_right two_pos (show 7 ≤ 8 * ((s.NI + 6) / 8 + 1) - s.NI by omega)))
  rw [he, add_assoc]; replace lc : s.NI + 7 ≤ c.length := by omega
  clear he; generalize s.NI = n at *
  have q := bt_eq (C := C) (f := (NL.R 6).map fun i => [1, g c (n + i)]) (F := (NL.R 6).map fun i => (1, C.D (g c (n + i)))) (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun _ _ => rfl))) 7 0 6 (by omega) le_rfl
  rw [show btF (7 + 1) = bt by unfold bt; rfl, show (((NL.R 6).map fun i => ((1 : Q), C.D (g c (n + i)))).drop 0).take (6 - 0) = (mon ((C.dl c).drop n)).take 6 from
    List.ext_getElem (by simp [NL.R, mon, dl]; omega) fun i a _ => by
      have : i < 6 := by simpa [NL.R] using a
      simp [NL.R, mon, dl, g, show n + i < c.length by omega]] at q
  generalize bt _ 0 6 = kap at q ⊢
  have e6 : (mon ((C.dl c).drop n)).drop 6 = mon (C.D (g c (n + 6)) :: (C.dl c).drop (n + 6 + 1)) := by
    rw [mon, ← List.map_drop, List.drop_drop, List.drop_eq_getElem_cons (by simp [dl]; omega)]; simp [mon, dl, g, show n + 6 < c.length by omega]
  have k : ∀ h < 64, ten (mon ((C.dl c).drop n)) h = C.D (g kap h) ∧ ten (mon ((C.dl c).drop n)) (64 + h) = C.D (g kap h) * C.D (g c (n + 6)) := fun h l => by
    have a := fun u => ten_add 6 (mon ((C.dl c).drop n)) h u (by simp [mon, dl]; omega) l
    rw [e6, ← q.2 h l] at a
    exact ⟨(a 0).trans (by rw [mon0, mul_one]), (add_comm 64 h ▸ a 1).trans (congrArg _ ((congrArg _ (mon0 _)).trans (mul_one _)))⟩
  generalize ten (mon ((C.dl c).drop n)) = κ at k ⊢
  have w : ∀ a < 64, ∀ i, ∑ h ∈ range (64 + (16 + e)), κ h * (if h < 62 then (if a = h then Q.of 2 ^ i else 0) else if 64 ≤ h ∧ h < 80 ∧ a = 62 ∧ i ∈ grp (h - 64) then 1 else 0) =
      C.D (g (kap.take 62) a) * Q.of 2 ^ i + if a = 62 then ∑ j ∈ range 16, C.D (g kap j) * C.D (g c (n + 6)) * if i ∈ grp j then 1 else 0 else 0 := fun a l i => by
    rw [sum_range_add, sum_range_add, sum_eq_zero (s := range e) fun h _ => by rw [if_neg (by omega), if_neg (by omega), mul_zero], add_zero,
      sum_eq_single a (fun h m n => by have := mem_range.mp m; rw [if_neg n.symm, if_neg (show ¬ (64 ≤ h ∧ _) by omega), ite_self, mul_zero]) (by simp [l])]
    congr 1
    · rw [if_pos rfl, if_neg (show ¬ (64 ≤ a ∧ _) by omega), (k a l).1]; split_ifs with u <;> simp [g, List.getElem?_take, u]
    · split_ifs with u
      · exact sum_congr rfl fun j m => by have := mem_range.mp m; rw [if_neg (by omega), (k j (by omega)).2]; simp [u]; congr 1; simp; omega
      · exact sum_eq_zero fun j _ => by simp [u]; omega
  have gr : ∀ j < 16, C.D (sm (if j < 4 then sl lp (8 * j) 8 else [g lp (28 + j)])) = ∑ i ∈ range 64, C.D (g lp i) * if i ∈ grp j then 1 else 0 := fun j l => by
    simp only [mul_ite, mul_one, mul_zero, grp, D_sm]; split_ifs with u
    · rw [sum_g, show (sl lp (8 * j) 8).length = 8 by simp [sl]; omega, show 64 = 8 * 8 from rfl, sum_split]
      refine Eq.trans ?_ (sum_eq_single j (fun b _ n => sum_eq_zero fun i m => by rw [if_neg (by simp at m ⊢; omega), mul_zero]) (by simp; omega)).symm
      exact sum_congr rfl fun i m => by have m := mem_range.mp m; rw [if_pos (by simp; omega)]; simp [g, sl, List.getElem?_take, m, add_comm]
    · simp; omega
  rw [TowerProofs.dot, sum_nbij' s4 s4 (t := range (64 * 64)) (g := fun p => C.D (g hp (p / 64)) * C.D (g lp (p % 64)) * (C.D (g (kap.take 62) (p / 64)) * Q.of 2 ^ (p % 64) +
      if p / 64 = 62 then ∑ j ∈ range 16, C.D (g kap j) * C.D (g c (n + 6)) * if p % 64 ∈ grp j then 1 else 0 else 0)) (fun x m => mem_range.2 (s4_inv x (mem_range.1 m)).1) (fun x m => mem_range.2 (s4_inv x (mem_range.1 m)).1)
      (fun x m => (s4_inv x (mem_range.1 m)).2) (fun x m => (s4_inv x (mem_range.1 m)).2) fun x m => by
        have := s4_inv x (mem_range.1 m); rw [t _ this.1, this.2, w _ (by omega)], sum_split,
    sum_congr rfl fun a _ => sum_congr rfl fun i m => by have m := mem_range.mp m; rw [show (i + 64 * a) / 64 = a by omega, show (i + 64 * a) % 64 = i by omega],
    D_add, D_mul, D_mul, D_mul, D_ipk _ _ 64 (by omega), D_ipk _ _ 16 (by simp [NL.R]), D_sm, List.map_map, show (lp.zipIdx.map (C.D ∘ fun x => Tm.sc (Q.of (2 ^ x.2)) x.1)).sum = _ from sum_idx (fun y i => Q.of (2 ^ i) * C.D y) lp 0, l2]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [sum_mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun i m => by rw [x_pow i (mem_range.mp m), zero_add]; ring
  · rw [sum_eq_single (s := range 64) 62 (fun a _ n => by simp [n]) (by simp), sum_congr rfl fun j m => by rw [NL.R, g_map _ (mem_range.mp m), gr j (mem_range.mp m)]]
    simp only [if_true, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
#print axioms GeneratorTree.h0a
end TowerProofs.ReferenceVerifier
