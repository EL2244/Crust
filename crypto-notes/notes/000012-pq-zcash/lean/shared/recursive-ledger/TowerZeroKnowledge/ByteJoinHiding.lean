import TowerBytes.TowerImageEnd
import TowerBytes.TowerHiding
import TowerZeroKnowledge.NodeHidingConditions
/-! The join on bytes: the image test and Im.hide give, for each node of the tower, all side conditions of hiding. -/
set_option maxRecDepth 20000
namespace TowerProofs.SliceQuantum.TU
open ReferenceVerifier
/-- node x is sealed (its verifier is VMX), and the hypotheses of mz, mrp, bdM hold at its format, program and pads -/
def Hz (t : TU) (x : Fin (t.n + 1)) (s0 : ℕ) (z : (ℕ → Bool) × (ℕ → ℕ) × (ℕ → Option (ℕ × ℕ))) : Prop := let f := t.f x; let P := t.P x; let D := t.pad x; let m := t.ms x
  (m.cs = true ∧ (t.q x).lk + lg (t.q x).nco ≤ 32) ∧ (∀ TB, GoodM f P TB D (t.q x) (t.q1 x) (f.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2) ∧ (mzOK f D m.lm.1.k (IndexMaps.brev f.sp s0) ∧ s0 < 2 ^ f.sp) ∧ rpOK f D ∧
  (∀ y ∈ D.rl, Leaf f P D (k2M f + y.2.1) (k2M f + y.2.2)) ∧ runOK f m.po ∧ PadCensus.cenB P f.C f.H z.1 z.2.1 z.2.2 f.sp s0 m.po ((iM f D).map D.lw) = true
attribute [local irreducible] PadCensus.cenB MaskedSides.leaf in
theorem hz_of {t : TU} {x ad s0 row} (o : t.Ok) (n : t.node x) (h : (ByteImages.MergeTowerImage.Im.hz1 ad t s0 row x).all id = true) : ∃ z, t.Hz x s0 z := by
  simp only [ByteImages.MergeTowerImage.Im.hz1, hzB, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_true] at h
  simp only [node, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at n
  exact ⟨_, ⟨h.1, h.2.1⟩, fun TB => ((if_neg n.2).mp ((o.2.2.1 x n.1).good TB)).1, h.2.2.1, h.2.2.2.1, fun y m => leaf_of (h.2.2.2.2.1 y m), h.2.2.2.2.2⟩
end TowerProofs.SliceQuantum.TU
namespace TowerProofs.ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression Leaf LedgerRules.Chain
open Rows (D In Out)
variable {I : Im} {σ τ ρ : Type} {a : Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ}
-- ok_all, stated for the tower
attribute [local irreducible] okN pg renOk hash fds lfOf TU.parts TL.parts rngs fmt cv KeccakPrograms.ByteWires.parse vk0 in
theorem ok_at {pin} (o : I.ok a f aL pin = true) : hash I.m = pin ∧ ∃ h, I.Sound f (I.tw a f h) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨o0, hd⟩, -⟩, o⟩ := o; split at o; swap; cases o
  next h =>
  simp only [parts, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies] at o
  obtain ⟨⟨o4, o5⟩, o1, o2⟩ := o
  have hd : hw I.m 15 = 2 ∧ 0 < I.r := by simp only [hdOk, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
  refine ⟨o0, h, ?_⟩; unfold tw; dsimp only
  generalize e : I.tl a f I.fds h = l at *; generalize mks a l = M at *
  have t := TU.parts_ok (TL.ok_of o1) o2
  have n : l.n = I.n := by rw [← e]; rfl
  have bat : ∀ x, (I.tu a l M).norm.bat x = decide (x.1 = 0) := by subst e; exact fun _ => rfl
  have lf : ∀ j < 2, (I.tu a l M).norm.lf j = (I.lf f j).norm := by subst e; exact fun | 0, _ | 1, _ => rfl
  have v : I.tv = (I.tu a l M).norm.tv := by
    rw [I.tv_eq l.toNt]; subst e; funext i y; rw [Nt.tv, Nt.tab, Nt.tv, Nt.tab]; split; rfl
    show tabO (I.T.getD (i - 11) ListProofImage.e0) _ = tabO { (I.T.mapIdx fun i => ren a.VT (a.ν i)).getD (i - 11) ListProofImage.e0 with view := a.VT } _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases e : I.T[i - 11]? with
    | none => simp [tabO, tabP, ListProofImage.e0]
    | some P => exact (tab_ren _ _ _ (Array.all_eq_true_iff_forall_mem.1 o4 (P, _) (Array.mem_zipIdx_iff_getElem?.2 e)) _).symm
  have run : ∀ k S p B, (I.run k S p).Runs B true → 0 < k → ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k ∧ ¬ (I.tu a l M).norm.bat x ∧ (((I.tu a l M).norm.f x).gg = I.gg x ∧
      (I.r < x → (I.tu a l M).norm.rk ((I.tu a l M).norm.ch x) = r32 (I.rc I.r) 0)) ∧ (S.length = 2 * 2 ^ I.gg k → (I.tu a l M).norm.PassN x B S) := fun k S p B r k0 => by
    unfold Im.run at r; split at r; swap; cases r
    next R q =>
    have := (Array.getElem?_eq_some_iff.1 q).1
    obtain ⟨x, rfl⟩ : ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k := ⟨⟨k, by show k < l.n + 1; unfold Im.n at n; omega⟩, rfl⟩
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => k0.ne' (of_decide_eq_true c)
    have o := o5 x; simp only [lastOk, q, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨o, w⟩ := o.resolve_left (by omega); have m := (t.1.2.2.1 x b).num
    have g : (I.tu a l M).norm.OkV x := (Classical.em _).elim (t.2 x b) fun c => t.1.2.2.2 x (by simp [TU.node, b, c])
    exact ⟨x, rfl, b, o, fun s => ⟨b, _, node_acc (x := 0) (g.regd m) rfl w (by rw [s, ← o.1]; exact m.1.2.2.2.2.symm) (v ▸ r)⟩⟩
  refine ⟨t, ⟨by show I.r - 1 + 1 = _; omega, by subst e; show hw I.m 15 / 2 % 2 + 1 = 2; omega, lf, rfl⟩, fun j u b B => row_of (by rw [lf j u]; unfold Im.lf lfOf; rfl), fun k N p B r => ?_, fun L p B r => ?_⟩
  · unfold Im.node at r; split at r; swap; cases r
    obtain ⟨x, rfl, b, g, w⟩ := run _ _ _ _ r (by omega)
    have c : ¬ (I.tu a l M).norm.top x := by show ¬ decide (I.r < x.1) = true; simp; omega
    have := ((if_neg c).mp ((t.1.2.2.1 x b).good ((I.tu a l M).norm.tb ((I.tu a l M).norm.f x)))).1.num.1
    exact ⟨x, by simp [TU.node, b, c], by show x.1 - 1 + 1 = _; omega, w (by rw [← g.1, this]; rfl)⟩
  · unfold Im.wrap at r; split at r; swap; cases r
    next k q =>
    split at r; cases r
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some q); have q : L.length ≤ 2 ^ I.gg k := by simpa using List.find?_some q
    obtain ⟨x, rfl, b, g, w⟩ := run _ _ _ _ r (by omega)
    have s : (I.pad x L).length = 2 ^ I.gg x := by simp [pad]; omega
    have : I.stmW x L = (I.tu a l M).norm.stm (x, I.pad x L) := by
      rw [TU.stm, g.1, g.2 (by omega), ← s, stmW, wds, List.flatMap_map]; generalize I.pad x L = P
      conv => lhs; rw [show P = (List.range P.length).map (P.getD · (0, 0)) from List.ext_getElem (by simp) fun i u _ => by simp [u], List.flatMap_map]
      rfl
    exact ⟨(x, I.pad x L), List.subset_append_left .., ⟨s ▸ Nat.pow_le_pow_right two_pos (Nat.min_le_right _ 10), List.append_subset.2 ⟨.refl _, fun _ u => by cases L; contradiction; exact List.eq_of_mem_replicate u ▸ .head _⟩⟩, by show decide (I.r < x.1) = true; simp; omega, s.trans (by rw [g.1]),
      this ▸ w (by rw [this, TU.stm, wds_len, List.length_map, List.length_range, g.1])⟩
attribute [local irreducible] tw hz1 fds in
theorem hide_all {pin ad} (o : I.ok a f aL pin = true) (z : I.hide a f ad = true) : hash I.m = pin ∧ ∃ t, I.Sound f t ∧ ∀ x, t.node x → ∃ s0 z, t.Hz x s0 z := by
  obtain ⟨e, h, s⟩ := ok_at o
  simp only [hide, dif_pos h, hzs, tasks_iff, List.forall_mem_map, List.mem_filter, List.mem_finRange, true_and] at z
  exact ⟨e, _, s, fun x n => ⟨_, TU.hz_of s.ok.1 n (z x n)⟩⟩
#print axioms hide_all
end TowerProofs.ByteImages.MergeTowerImage.Im
