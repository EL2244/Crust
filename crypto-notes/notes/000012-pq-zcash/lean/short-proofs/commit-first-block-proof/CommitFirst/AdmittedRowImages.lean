import CommitFirst.KernelConstantsCheck
import CommitFirst.KernelLevelChecks
import CommitFirst.RoundRowCertificates
import CommitFirst.OneTreeCompleteness
import CommitFirst.OneTreeStep
import CommitFirst.ExecutableConstantsInstance
/-! The certified rows are admitted images: what is left to test on a dump is NI, RD, wfF, gwF. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace CommitFirst.ByteVerifier
open LayoutChecks
theorem lkM_ok {B Cn r0} (h : wfF B Cn r0 = true) : lkOk B (lkF (lkM B)) = true := by
  simp only [wfF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have n : (B.BT.map (·[3]!)).Nodup := (List.mergeSort_perm _ _).nodup_iff.1 ((zip_lt _ h.1.1.1.2).pairwise.imp ne_of_lt)
  have : ∀ (l : List (List ℕ)) (m : Std.HashMap ℕ (ℕ × ℕ)), (l.map (·[3]!)).Nodup →
      (∀ q ∈ l, lkF (l.foldl (fun m q => m.insert q[3]! (q[4]!, q[5]!)) m) q[3]! = (q[4]!, q[5]!)) ∧
      ∀ k ∉ l.map (·[3]!), lkF (l.foldl (fun m q => m.insert q[3]! (q[4]!, q[5]!)) m) k = lkF m k := fun l => by
    induction l with
    | nil => exact fun _ _ => ⟨nofun, fun _ _ => rfl⟩
    | cons a l ih =>
      intro m n
      rw [List.map_cons, List.nodup_cons] at n
      obtain ⟨x, y⟩ := ih (m.insert a[3]! (a[4]!, a[5]!)) n.2
      refine ⟨List.forall_mem_cons.2 ⟨(y _ n.1).trans Std.HashMap.getD_insert_self, x⟩, fun k e => ?_⟩
      rw [List.map_cons, List.mem_cons, not_or] at e
      exact (y k e.2).trans (Std.HashMap.getD_insert.trans (if_neg (by simpa using Ne.symm e.1)))
  exact List.all_eq_true.2 fun q m => decide_eq_true ((this _ _ n).1 q m)
open TowerField CompiledCircuits in
/-- the cid that the verifier computes is the cid that admitF tests (one tree) -/
theorem cid1_eq {l : List ℕ} {b c : ByteArray} {h cid i rk ht} (A : admitF (oOf h) cid l b c i rk ht = true) (mg : ∀ k < 10, l[15 + k]! = 0) (s : c.size < 2 ^ 32 ∧ b.size < 2 ^ 32) : lD (cid1 (shL (oneL l) (parseF b)) h c b) = cid := by
  simp only [admitF, fitF, leF, exactF, framed, Bool.and_eq_true, decide_eq_true_eq] at A
  obtain ⟨⟨rfl, a1, -, -, a2, a3, a4⟩, ⟨⟨⟨⟨-, ⟨⟨⟨⟨⟨a5, -⟩, -⟩, -⟩, -⟩, -⟩⟩, -⟩, ⟨⟨⟨⟨⟨⟨⟨⟨-, a6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := A
  have g : ∀ k < 5, l[10 + k]! = [1, 0, 0, 0, 4][k]! := fun k p => by rw [← a3]; simp [p, a1, show 10 + k < 31 by omega]
  rw [cidF, msgF, List.foldl_append, List.foldl_append, List.foldl_append, show cid1 (shL (oneL l) (parseF b)) = cid1 (shL l (parseF b)) by unfold cid1; simp [oneL], cid1,
    cch_eq h (w' := ([b.size / 8].getD · 0)) (n' := 1) (fun | 0 => rfl | _ + 1 => rfl) ⟨rfl, by omega, by omega, a2⟩, cch_eq h (u64_wd (by omega)) ⟨rfl, by omega, by omega, a2⟩,
    cch_eq h (u64_wd (by omega)) ⟨rfl, by omega, by omega, a2⟩, cch_eq h (w' := ((hdF l c).getD · 0)) (n := 40) (n' := 48) (fun j => ?_) ⟨rfl, by omega, by omega, a2⟩]
  · rfl
  refine congrArg UInt64.ofNat ?_
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  simp only [hdF, hdS, hdC, g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), mg 0 (by omega), mg 1 (by omega), mg 2 (by omega), mg 3 (by omega), mg 4 (by omega), mg 5 (by omega), mg 6 (by omega), mg 7 (by omega), mg 8 (by omega), mg 9 (by omega), a4]; rfl
#print axioms cid1_eq
attribute [local irreducible] parseF lvOk cOk lkM lkOk
theorem fMid_Ok (b) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = 103) : let m : Img := ⟨[14,11,6855,21,1490,16374,22,65,7,7,1,0,0,0,4,4,3,8,4230,19,34,34,181,16,1,4,1,1,0,0,3], b⟩
    wfF (parseF b) (cnOf m.l) 4 = true → gwF b (parseF b).d = true → m.Ok := fun w g => ⟨by
  have : Img.s ⟨[14,11,6855,21,1490,16374,22,65,7,7,1,0,0,0,4,4,3,8,4230,19,34,34,181,16,1,4,1,1,0,0,3], b⟩ = fMid := by unfold Img.s shL; dsimp only; rw [h.1, h.2]; rfl
  rw [this, Sh.adm, Sh.fit, cOk_true, show lvOk fMid.m fMid.J = true from lv14, show lvOk fMid.m2 fMid.J2 = true from lv4.1]
  dsimp only; rw [lkM_ok w]; decide +kernel, w, g, fMid_img _ h⟩
#print axioms fMid_Ok
theorem fFast_Ok (b) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = 103) : let m : Img := ⟨[14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4,1,1,0,0,3], b⟩
    wfF (parseF b) (cnOf m.l) 4 = true → gwF b (parseF b).d = true → m.Ok := fun w g => ⟨by
  have : Img.s ⟨[14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4,1,1,0,0,3], b⟩ = fFast := by unfold Img.s shL; dsimp only; rw [h.1, h.2]; rfl
  rw [this, Sh.adm, Sh.fit, cOk_true, show lvOk fFast.m fFast.J = true from lv14, show lvOk fFast.m2 fFast.J2 = true from lv4.1]
  dsimp only; rw [lkM_ok w]; decide +kernel, w, g, fFast_img _ h⟩
#print axioms fFast_Ok
theorem fShort_Ok (b) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = 110) : let m : Img := ⟨[13,10,6566,22,1525,17548,23,65,7,7,1,0,0,0,4,4,3,8,4165,19,33,34,181,16,1,4,1,1,0,0,3], b⟩
    wfF (parseF b) (cnOf m.l) 4 = true → gwF b (parseF b).d = true → m.Ok := fun w g => ⟨by
  have : Img.s ⟨[13,10,6566,22,1525,17548,23,65,7,7,1,0,0,0,4,4,3,8,4165,19,33,34,181,16,1,4,1,1,0,0,3], b⟩ = fShort := by unfold Img.s shL; dsimp only; rw [h.1, h.2]; rfl
  rw [this, Sh.adm, Sh.fit, cOk_true, show lvOk fShort.m fShort.J = true from lv13, show lvOk fShort.m2 fShort.J2 = true from lv4.1]
  dsimp only; rw [lkM_ok w]; decide +kernel, w, g, fShort_img _ h⟩
#print axioms fShort_Ok
theorem oOneTree_Ok (b) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = 328) : let m : Img := ⟨oneL [17,12,6533,19,364,4869,15,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,1,0,0,3], b⟩
    wfF (parseF b) (cnOf m.l) 4 = true → gwF b (parseF b).d = true → m.Ok1 := fun w g => by
  have : Img.s ⟨oneL [17,12,6533,19,364,4869,15,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,1,0,0,3], b⟩ = { oOneTree with J2 := 1, mt2 := 1, pE := 364 } := by unfold Img.s shL; dsimp only; rw [h.1, h.2]; rfl
  refine ⟨?_, w, g, by rw [this]; exact ⟨by decide +kernel, SampledLists.OneTreeRows.row⟩⟩
  rw [this, Sh.adm1, Sh.fit, cOk_true]
  dsimp only [oOneTree]; rw [lv17, lv4.2, lkM_ok w]; decide +kernel
#print axioms oOneTree_Ok
end CommitFirst.ByteVerifier
