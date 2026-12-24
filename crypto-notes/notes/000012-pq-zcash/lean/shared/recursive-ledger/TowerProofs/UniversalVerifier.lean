import TowerProofs.SlotEvaluators
import TowerProofs.ProgramCheckTables
import TowerProofs.SideConditions
/-! Under one-hot class bits a universal verifier computes what the verifier of the picked format computes. -/
open Finset
namespace TowerProofs.ReferenceVerifier
open WeightExact
theorem ml_zero {S F i} (m : F ∈ ProgramTables.ML S) (h : i ∈ S) {x : ℕ → ℕ → Q} (z : ∀ y, x i y = 0) : F x = 0 := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨ix, rfl⟩ := m; exact prod_eq_zero h (z _)
  | zero => rfl
  | add _ _ _ _ a b => rw [Pi.add_apply, a, b, add_zero]
  | smul c _ _ a => rw [Pi.smul_apply, a, smul_zero]
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {sb : LV} {j : ℕ} (h : j < f.al.length ∧ ∀ i < f.al.length, C.D (g sb i) = if i = j then 1 else 0)
include h
theorem hot (F : ℕ × List ℕ → ℕ → Q) (z : ∀ i < f.al.length, i ≠ j → F (f.al.getD i default) i = 0) : (f.al.zipIdx.map fun x => F x.1 x.2).sum = F (f.al.getD j default) j := by
  rw [zi_sum default F, sum_eq_single j (fun i m n => by rw [zero_add, z i (mem_range.mp m) n]) (by simp [h.1]), zero_add]
theorem HT.uni {S e} (z : ∀ t ∈ f.al, ∀ F, (∀ y, vx F 5 y = 0) → C.tv t.1 F = 0) (k : C.HT (f.pick j) sb S e) : C.HT f sb S e := by
  refine ⟨k.om, fun t rho rc rp v a b c d => have o := k.out t rho rc rp v a b c d; ⟨o.1, fun r l => ⟨(o.2.1 r l).1.trans ?_, (o.2.1 r l).2⟩, o.2.2⟩⟩
  simp only [Fmt.uK, if_neg (show f.al ≠ [] by rintro e; simp [e] at h), D_sum, List.map_map]
  refine Eq.symm ((hot h (fun t i => C.D (tabT t.1 (List.set _ 5 (List.map (· * g sb i) _)))) fun i m n => ?_).trans ?_)
  · rw [D_tab]; refine z _ (by simp [m]) _ fun y => ?_
    show (C.dl ((eqt t).map (· * g sb i))).getD y 0 = 0
    simp only [dl, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (eqt t)[y]? <;> simp [h.2 i m, n]
  · refine (D_tab ..).trans (Eq.trans ?_ (D_tab ..).symm)
    rw [List.map_set, show C.dl (List.map (· * g sb j) ((f.tailCl v (eqt t) rho rc rp).F.getD 5 [])) = C.dl (eqt t) from List.map_map.trans (List.map_congr_left fun x _ => by simp [h.2 j h.1])]; rfl
theorem HK.uni {e A} (k : C.HK (f.pick j) sb e A) : C.HK f sb e A := by
  have l : (f.pick j).clm.length = f.clm.length := by simp [Fmt.pick]
  have s : (f.pick j).clm.map (·.2) = f.clm.map (·.2) := by rw [Fmt.pick, List.map_map, ← List.zipIdx_map_fst 0 f.clm, List.map_map, List.zipIdx_map_fst]; rfl
  refine ⟨l ▸ k.num, fun a η fm x y w => (k.gr a η fm x y w).trans ?_, fun a η r be x y w => (k.kap a η r be x y w).trans (by rw [Fmt.kapT, l]; rfl)⟩
  simp only [Fmt.grT, l, s, List.map_map]
  generalize List.map (fun x : ℕ => tabT x _) _ = T
  refine congrArg _ (List.map_congr_left fun u _ => congrArg (· * _) ((D_prod ..).trans (Eq.trans (congrArg (· * _) ?_) (D_prod ..).symm)))
  refine (fm_sum C.tv C.ρ (default : ℕ × List (Option ℕ)) (·.2 = u) (fun q i => (g (eqt η f.clm.length) i, dot [] (g T q.1))) _).trans (Eq.trans ?_ (fm_sum C.tv C.ρ (default : ℕ × List (Option ℕ)) (·.2 = u)
    (fun q i => (g (eqt η f.clm.length) i, dot (f.al.zipIdx.map fun x => (g sb x.2, g T q.1 + g T (x.1.2.getD i 0))) (g T q.1))) _).symm)
  refine sum_congr (by rw [l]) fun i m => ?_
  rw [show (f.pick j).clm.getD i default = ((f.al.getD j default).2.getD i 0, (f.clm.getD i default).2) by simp [Fmt.pick, mem_range.mp m]]
  refine if_congr Iff.rfl (congrArg _ ?_) rfl
  rw [d_dot, d_dot, List.map_map]
  refine Eq.trans ?_ (congrArg (· + _) (hot h (fun a n => C.D (g sb n) * C.D (g T (f.clm.getD i default).1 + g T (a.2.getD i 0))) fun n m e => by rw [h.2 n m, if_neg e, zero_mul])).symm
  rw [h.2 j h.1, if_pos rfl, one_mul, D_add, add_right_comm, CharTwo.add_self_eq_zero]; rfl
end Cx
/-- the side condition of HT.uni for program tables -/
theorem tabP_zero (P : SlotProgramsModel.Prog) (F) (z : ∀ y, vx F 5 y = 0) : SlotProgramsModel.tabP P (vx F) (SlotProgramsModel.inner P.view (vx F)) = 0 := ml_zero (ProgramTables.tabP_ml P P.view) (by decide) z
#print axioms Cx.HT.uni
#print axioms Cx.HK.uni
end TowerProofs.ReferenceVerifier
