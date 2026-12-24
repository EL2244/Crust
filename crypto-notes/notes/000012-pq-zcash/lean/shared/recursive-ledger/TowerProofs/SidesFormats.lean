import TowerProofs.MaskedTopLink
import TowerProofs.SidesGood
import TowerProofs.MaskedSideConditions
import TowerProofs.ClosedFormatLevels
/-! sides and MaskedSides.sides give GoodM, GoodX, GoodH, GoodR but for the levels. -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt Rows
structure GoodProof (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q) : Prop where
  fit : Fits f (kl f) P
  ok : (kl f).OK P (clms f TB) TB
  A : (clms f TB).OK
  up : ∀ s < 13, 2 ^ s ∣ KL.up P s
  run : ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, lg q.2.2 ≤ f.sp ∧ 2 ^ lg q.2.2 ∣ q.2.1 ∧ q.2.1 + 2 ^ lg q.2.2 ≤ 2 ^ f.sp
  num : f.X ≤ 12 ∧ lg f.clm.length + f.gg ≤ 16 ∧ f.sp + f.gg ≤ 30 ∧ f.NE ≤ 114 ∧ f.NT ≤ f.NE ∧ (f.pl → f.NT ≤ 10) ∧ 0 < f.C ∧ f.nm ≤ f.ns ∧ P.clm.length = f.clm.length
  nd : (f.clm.map (·.2)).eraseDups.Nodup
  ct : ∀ l < 4, ∀ y < 128, ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y
  len : ∀ x ∈ P.clm, ∀ i < 8, ∀ l, x.2.2[go i]? = some (some l) → l.length ≤ 2 ^ f.gb (go i)
theorem good0 {f : Fmt} {P : SlotProgramsModel.Prog} (TB) (h : (sides f P).all id = true) (hc : f.cls = (P.cls.getD · 0)) (ht : f.ct = ctOf P) : GoodProof f P TB := by
  simp only [sides, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
  obtain ⟨e, n, z, c, fa, run, sz, tm, cl, cm, num, nd, gb⟩ := h
  have lt : ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, q.2.1 < 2 ^ f.sp := fun q m => by have := (run q m).2.2; have := Nat.two_pow_pos (lg q.2.2); omega
  have at' : ∀ x ∈ P.clm, ∃ i < f.clm.length, P.clm.getD i default = x := fun x m => by
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m; exact ⟨i, num.2.2.2.2.2.2.2.2 ▸ l, by simp [l]⟩
  have fm : ∀ m < f.fac.length, f.fac.getD m (0, 0, 0) ∈ f.fac := fun m l => by simp [l]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, e.1, e.2.1⟩, ⟨rfl, e.2.2.1, congrFun hc⟩, n, ⟨z.1, fun k => ?_⟩, c, le_lg _, (run _ (.head _)).1, lt _ (.head _),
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
theorem simI_eq (D : Pads) (po k2 nf N tot) : ∀ l pre u s, MaskedSides.simI D.lw D.lp D.ui po k2 nf N tot pre l u s = simI D po k2 nf N tot pre l u s
  | [], _, _, _ => rfl
  | x :: l, pre, u, s => by simp only [MaskedSides.simI, simI, simI_eq D po k2 nf N tot l]; rfl
theorem simG_eq (D : Pads) (po k2 nf N tot) : ∀ l s, MaskedSides.simG D.lw D.lp D.ui po k2 nf N tot l s = simG D po k2 nf N tot l s
  | [], _ => rfl
  | [] :: _, _ => rfl
  | (x :: l) :: r, s => by simp only [MaskedSides.simG, simG, simI_eq, funext (simG_eq D po k2 nf N tot r)]
theorem vs_inj : ∀ {a b : LV}, MaskedSides.isV a = true → MaskedSides.isV b = true → MaskedSides.vs a = MaskedSides.vs b → a = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, u, v, e => by
    simp only [MaskedSides.isV, List.all_cons, Bool.and_eq_true] at u v; injection e with e1 e2
    rw [vs_inj u.2 v.2 e2]; cases x <;> cases u.1; cases y <;> cases v.1; cases e1; rfl
theorem walk_ok' {f P} {D : Pads} {k ok} (h : ∀ i j, ok i j = true → Leaf f P D (k + i) (k + j)) : ∀ l pre i, MaskedSides.walk D.ui ok D.rl pre i l = true → Cov D.rl i (chain D pre l) ∧ Leafs f P D k i (chain D pre l)
  | [], _, _, _ => ⟨trivial, trivial⟩
  | x :: l, pre, i, w => by
    simp only [MaskedSides.walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at w
    have := walk_ok' h l _ _ w.2
    exact ⟨by cases l; exacts [trivial, ⟨w.1.2.resolve_left nofun, this.1⟩], h _ _ w.1.1, this.2⟩
/-- the levels of the masked format -/
def BotM (f : Fmt) (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) : Prop := (p.ok = true ∧ (p.mn = 1 ∧ p.md = p.n) ∧ 10 ≤ p.nv ∧ Num f q p.X p.R p.nv p.n p.k p.t p.gq p.gf ∧ p.R = 8 ∧ p.nv = f.LN + 9 ∧ Up f p.k p.nv (u :: r) (v :: s)) ∧
  p.n + (p.D + 4 + ∑ h ∈ range p.R, max 1 (p.th.getD h 1)) * (p.d + 1) ≤ 2 ^ p.gf * (p.d + 1) ∧ q.fb = 1 ∧ q.np = 14
attribute [local irreducible] Mk.run MaskedSides.simG simG eqt eql in
theorem goodV {f : Fmt} {P : SlotProgramsModel.Prog} (TB) {po lw lp ui rl row q u r p v s} (h : (sides f P).all id = true) (hc : f.cls = (P.cls.getD · 0)) (ht : f.ct = ctOf P) (cb : f.CB = cbQ) (lv : BotM f q u r p v s)
    (k : (MaskedSides.sides f P po lw lp ui rl row).all id = true) : let D : Pads := ⟨lw, lp, ui, lg (rl.length + 12), rl⟩
    GoodM f P TB D q u r p v s ∧ GoodX f P ∧ GoodH f P po q ∧ GoodR f TB D po (pass1 f po) := by
  intro D
  have g := good0 TB h hc ht; have n := g.num
  have o : ([2, 1, 0, 5, 4, 3, 7, 6].map f.gb).sum = (clms f TB).off 8 := by simp [Clms.off, sum_range_succ, clms, go]; omega
  simp only [MaskedSides.sides, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, and_true, o, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, k2, k3, k4, k5, k6, k7, k8⟩ := k
  have lf : ∀ i j, MaskedSides.leaf f P lw lp row i j = true → Leaf f P D i j := fun i j x => by
    simp only [MaskedSides.leaf, decide_eq_true_eq] at x; exact ⟨x.1, x.2.1, x.2.2.1, _, x.2.2.2⟩
  have fc : ∀ k, (facs f TB k = [] ∧ (clms f TB).Tb k = 0) ∨ ∃ q ∈ f.clm, facs f TB k = MaskedSides.ks q.2 := fun k => by
    simp only [facs, clms]
    cases e : f.clm[brev (lg f.clm.length) k]?; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, List.mem_of_getElem? e, rfl⟩]
  have w := fun q m => walk_ok' (D := D) (fun i j => lf _ _) _ _ _ (k8 q m)
  have nt : f.NT = lg f.neu := by rw [NT, k6.1]; rfl
  obtain ⟨⟨sn, ce, _⟩, e, rfl⟩ := Option.map_eq_some_iff.mp k5
  refine ⟨⟨lv.1, lv.2.1, ⟨cb, g.ok, g.A⟩, ⟨k6.1, n.1, by omega, by omega, n.2.2.2.2.2.1 k6.2.1, by rw [nt, show f.neu = f.C from g.fit.e.2.2.2.2.2.1]; exact le_lg _, k6.2.2.2.2.2.2⟩,
      fun k => ?_, fun k z => ?_, fun l x => nt ▸ lf _ _ (k7 l x), fun k => ?_⟩, ⟨g.fit, g.up, g.run, n.2.2.2.2.1, g.len⟩,
    ⟨⟨k6.2.1, n.2.2.2.2.2.2.1, k6.2.2.1, k6.2.2.2.1, lv.2.2.1, lv.2.2.2, k6.2.2.2.2.1, k6.2.2.2.2.2.1⟩, g.nd, g.ct⟩,
    Prod.ext (vs_inj a3 a1 a5) (vs_inj a4 a2 a6), k2, ⟨k3, by simp [klp], k6.1, rfl⟩, k4.1, k4.2, sn, ce, (simG_eq D ..).symm.trans e⟩
  · obtain ⟨z, -⟩ | ⟨q, m, z⟩ := fc k <;> rw [z]; exacts [trivial, (w q m).1]
  · obtain ⟨-, y⟩ | ⟨q, m, y⟩ := fc k; exacts [y, ((g.fit.c q m).2 (y.symm.trans z)).elim]
  · obtain ⟨z, -⟩ | ⟨q, m, z⟩ := fc k <;> rw [z]; exacts [trivial, (w q m).2]
theorem bot_V (f : Fmt) (a : f.X = 4) (b : f.LN = 8) (c : f.mf = 240) : BotM f ⟨1, 256, 13, 24, 24, 13, 14⟩ ⟨4, 1024, 9, 20, 24, 13, 7⟩ [] lvlP[12] lvlP[13] [] :=
  ⟨⟨okP 12, by decide, by decide, by simp only [Num, a]; decide, rfl, by rw [b]; rfl, okP 13, by decide, by simp only [Num, a]; decide, rfl, rfl, by decide, rfl, c.symm, by rw [c]; decide⟩, by decide, rfl, rfl⟩
#print axioms goodV
#print axioms bot_V
end TowerProofs.ReferenceVerifier
