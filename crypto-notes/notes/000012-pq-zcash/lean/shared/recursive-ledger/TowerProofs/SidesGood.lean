import TowerProofs.VerifierTermSafe
import TowerProofs.SideConditions
/-! ReferenceVerifier.sides (a Bool list) gives all fields of Good but the levels and the constants. -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt Rows
theorem ct_cb (P : SlotProgramsModel.Prog) {l y} (hl : l < 4) (hy : y < 128) (t k) : toK ((ctOf P (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y := by
  rw [ctOf, KL.cb, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and, BitVec.testBit_toNat,
    show (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4) / 8 = t * 128 + k * 2 + y / 32 % 2 by omega, show (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4) / 2 % 4 = y / 64 * 2 + y % 4 / 2 by omega,
    show y % 32 / 4 * 4 + l + 32 * ((8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4) % 2) = 32 * (y % 4 % 2) + 4 * (y / 4 % 8) + l by omega]
  refine congrArg toK ?_
  by_cases a : y < 64 <;> by_cases b : y % 4 < 2 <;> simp only [a, b, plane, Fin.val_ofNat, if_true, if_false]
  exacts [by rw [show y / 64 * 2 + y % 4 / 2 = 0 by omega]; rfl, by rw [show y / 64 * 2 + y % 4 / 2 = 1 by omega]; rfl, by rw [show y / 64 * 2 + y % 4 / 2 = 2 by omega]; rfl, by rw [show y / 64 * 2 + y % 4 / 2 = 3 by omega]; rfl]
theorem good_of_sides {f : Fmt} {P : SlotProgramsModel.Prog} (TB) {q r p s} (h : (sides f P).all id = true) (hc : f.cls = (P.cls.getD · 0)) (ht : f.ct = ctOf P)
    (lv : f.lv = q :: r ∧ q.fb = 1 ∧ Bot f q r s p) (con : f.CB = cbQ ∧ ∀ i < 4, lcQ.TH i = f.th i ∧ lcQ.RV i = f.v i) : Good f P TB q r p s := by
  simp only [sides, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
  obtain ⟨e, n, z, c, fa, run, sz, tm, cl, cm, num, nd, gb⟩ := h
  have lt : ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, q.2.1 < 2 ^ f.sp := fun q m => by have := (run q m).2.2; have := Nat.two_pow_pos (lg q.2.2); omega
  have at' : ∀ x ∈ P.clm, ∃ i < f.clm.length, P.clm.getD i default = x := fun x m => by
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m; exact ⟨i, num.2.2.2.2.2.2.2.2 ▸ l, by simp [l]⟩
  have fm : ∀ m < f.fac.length, f.fac.getD m (0, 0, 0) ∈ f.fac := fun m l => by simp [l]
  refine ⟨lv, con, ⟨⟨rfl, rfl, rfl, rfl, rfl, e.1, e.2.1⟩, ⟨rfl, e.2.2.1, congrFun hc⟩, n, ⟨z.1, fun k => ?_⟩, c, le_lg _, (run _ (.head _)).1, lt _ (.head _),
      fun q m => ⟨(fa q m).1, (fa q m).2, (run q (.tail _ m)).1, lt q (.tail _ m)⟩⟩,
    ⟨e.2.2.2, ⟨sz.1, (Nat.sub_lt n.2.1 one_pos).trans_le (le_lg _)⟩, ⟨sz.2.1, sz.2.2.1⟩, sz.2.2.2, fun i t m => ?_, ⟨cl.1, cl.2.1, fun s l => ⟨(cl.2.2 s l).1, Nat.dvd_of_mod_eq_zero (cl.2.2 s l).2.1⟩⟩, fun x m => ?_⟩,
    ⟨gb, le_lg _, fun x i m a => ?_⟩, fun s l => Nat.dvd_of_mod_eq_zero (cl.2.2 s l).2.2, fun q m => ⟨(run q m).1, Nat.dvd_of_mod_eq_zero (run q m).2.1, (run q m).2.2⟩, num, nd, fun l a y b t k => ht ▸ ct_cb P a b t k, fun x m i a l b => ?_⟩
  · by_cases l : k < 4
    · exact z.2 _ (by interval_cases k <;> simp [KL.sel])
    · rw [KL.sel, List.getD_eq_default _ _ (not_lt.mp l)]; exact Nat.zero_le _
  · by_cases l : i < P.form.size
    · have := List.all_eq_true.mp (Array.all_eq_true.mp tm i l) t (by simpa [l] using m)
      dsimp only [kl]; split_ifs at this ⊢ <;> simp only [decide_eq_true_eq] at this
      exacts [this, this, ⟨this.1, this.2.1, fun y => (Q.apl_congr y 128 this.2.2).trans (Q.apl_id y)⟩]
    · simp [l] at m
  · obtain ⟨i, l, rfl⟩ := at' x m
    obtain ⟨c1, c2, c3⟩ := cm i l
    have b : brev (lg f.clm.length) (brev (lg f.clm.length) i) = i := brev_brev (l.trans_le (le_lg _))
    have g : f.clm[i]? = some (f.clm.getD i default) := by simp [l]
    refine ⟨brev (lg f.clm.length) i, brev_lt _ _, by simp only [clms, b, g, c1]; rfl, by simp only [clms, b, c2]; rfl, ?_, fun j k => ?_⟩
    · have := (run _ (.head _)).2.2; have := le_lg f.clm.length; rw [c2]; show _ < 2 ^ f.sp; simp only at *; omega
    have := c3 _ (go_go j k).2
    simp only [clms, b, g, Option.bind_some, if_pos k]
    unfold FacOK at this; split at this
    · exact .inl ⟨‹_›, ‹_›⟩
    · obtain ⟨a1, a2, rfl, a4⟩ := this
      refine .inr ⟨_, _, ‹_›, ‹_›, fun y _ => ?_⟩
      have u := run _ (.tail _ (fm _ a1))
      rw [show (0 : ℕ × ℕ × ℕ) = (0, 0, 0) from rfl, a2]
      generalize brev _ y = w at *
      split_ifs with d
      · refine .inr ⟨_, by show _ < 2 ^ f.sp; omega, rfl, (lt_or_ge w _).imp (fun x => by rw [List.getElem?_range' x, one_mul]) fun x => ⟨List.getElem?_eq_none (by simpa using x), a4 w d x⟩⟩
      · exact .inl ⟨List.getElem?_eq_none (by rw [List.length_range']; exact (le_lg _).trans (not_lt.mp d)), rfl⟩
    · exact this.elim
  · obtain ⟨y, b, a⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨l, b⟩ := List.getElem?_eq_some_iff.mp b
    split_ifs at a with k
    have := (cm _ l).2.2 _ (go_go i k).2
    rw [show f.clm.getD _ default = y by simp [l, b], a] at this; unfold FacOK at this; split at this
    · contradiction
    · cases ‹some m = _›; exact ⟨this.1, (congrArg go this.2.1).trans (go_go i k).1⟩
    · exact this.elim
  · obtain ⟨j, k, rfl⟩ := at' x m
    have := (cm j k).2.2 _ (go_go i a).2
    rw [b] at this; unfold FacOK at this; split at this <;> rename_i u _
    · cases u
    · cases u; obtain ⟨a1, a2, rfl, -⟩ := this
      rw [List.length_range', ← a2]; exact (le_lg _).trans (Nat.pow_le_pow_right two_pos (fa _ (fm _ a1)).2)
    · exact this.elim
#print axioms good_of_sides
end TowerProofs.ReferenceVerifier
