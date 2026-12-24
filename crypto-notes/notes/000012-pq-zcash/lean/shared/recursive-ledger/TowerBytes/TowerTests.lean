import TowerProofs.SealTopByteCheck
/-! The tower tests without the cell. -/
set_option maxRecDepth 20000
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher ReferenceVerifier SlotProgramsModel Leaf ModelParams GSeal.ImagePinning
attribute [local irreducible] ReferenceVerifier.agree Tag.tagK okH Vk.schedB Vk.ref ReferenceVerifier.Bot Lf.parts in
theorem Bt.tow {τ ρ} {t : Bt} {b : AdB (t.n + 1)} {a : AdL τ ρ} (h : ∀ f ∈ t.norm.parts b a, f () = true) : t.norm.Ok := by
  simp only [parts, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true, decide_eq_true_eq] at h
  refine ⟨Lf.ok_of rfl h.1.2, ⟨h.1.1, fun x _ _ => tb1_one (rk := t.rk x) (dp := fun l => (t.tbl x l).elim id id)⟩, fun x o => ?_⟩
  have := h.2 x
  simp only [o, Bool.not_true, Bool.false_or, t2, t3, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a1, a2⟩, ⟨⟨a3, a4⟩, a5⟩, a6, a7, a8, a9⟩ := this
  exact ⟨⟨⟨by have := a6.1; revert this; unfold Bt.q; cases (t.norm.vk x).f.lv <;> simp, a6.2⟩, ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, Vk.sched_of _ a5, a7⟩, ⟨a8, rfl, a9⟩, ⟨a3, a4⟩, ⟨_, _, _, _, a1⟩, a2.1, _, _, a2.2⟩
attribute [local irreducible] SlotProgramsModel.check ReferenceVerifier.Bot sides Bt.ok Vk.schedB in
theorem TShort.tow {σ} {t : TShort} {A : Fin t.m → Adv σ × σ} (k : t.toBt.norm.Ok) (h : ∀ f ∈ t.norm.parts A, f () = true) : t.norm.Ok := by
  simp only [parts, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true] at h
  refine ⟨k, h.1, fun i => ?_⟩
  obtain ⟨a0, a1⟩ := h.2 i
  simp only [g2, Bool.and_eq_true, decide_eq_true_eq] at a1
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := a1
  have lv : (t.norm.F i).lv = t.norm.q0 i :: (t.norm.F i).lv.tail := by revert a2; unfold q0 F; cases (t.norm.gf i).vk.f.lv <;> simp
  refine ⟨a1, ?_⟩
  split_ifs at a4 ⊢ with o <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at a4
  · rw [o] at a0; exact ⟨fun _ => good_of_sides _ a4.1 rfl rfl ⟨lv, a3⟩ ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, a4.2, rfl, _, _, _, a0⟩
  · exact ⟨⟨⟨lv, a3⟩, ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, Vk.sched_of _ a4.1, a4.2.1⟩, rfl, a4.2.2⟩
theorem stmF_eq (t : TShort) (x : t.St) : stmF (t.gf x.i).top (t.F x.i).gg (t.bs x.i) (t.rk (t.gf x.i).ch) (t.pad x.i x.L) x.L = t.S x.i x.L := by
    have : (fun J => if h : J < x.L.toArray.size then x.L.toArray[J] else t.pad x.i x.L J) = t.slot x.i x.L := funext fun J => by
      unfold TShort.slot; split
      · exact (List.getD_eq_getElem _ _ ‹_›).symm
      · exact (List.getD_eq_default _ _ (Nat.not_lt.mp ‹_›)).symm
    unfold stmF; dsimp only; rw [this]; simp only [congrFun this]; rfl
end TowerProofs.SliceQuantum
