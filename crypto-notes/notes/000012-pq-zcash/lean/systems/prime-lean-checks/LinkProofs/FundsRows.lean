import LinkProofs.FundChains
/-! Funds rows. -/
namespace PrimeDesign.CircuitLink.FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.w Dv.val ev
theorem nte {a b : Form} (h : ev y a = ev y b) : nt y a = nt y b := congrArg BitVec.toNat h
theorem seg_out (k : X.Ok y) {o i j} {a b s : Dv} (h1 : nt y i < 2 ^ 20) (h2 : nt y j < 2 ^ 20) (d : Der E C base (.seg (a.w y) (nt y i) (nt y j) (b.w y) (s.w y))) :
    Sp (out X o ⟨X.k 8, i, j, [], a, b, s, d0, d0⟩) fun _ => Has E C base (o.val y) :=
  has_of k (ev_k k 8) ((fit8 (ev_k k 8)).mpr ⟨h1, h2, ev_nil, val_d0, val_d0⟩) (by rw [o8 (ev_k k 8)]; exact d)
theorem lvOut_ok (k : X.Ok y) {o e} {a id : Dv} (h1 : nt y e < 2 ^ 20) (d : Der E C base (.liveHd (id.w y) (nt y e) (a.w y))) :
    Sp (lvOut X o e a id) fun _ => Has E C base (o.val y) := has_of k (ev_k k 11) ((fit11 (ev_k k 11)).mpr h1) (by rw [o11 (ev_k k 11)]; exact d)
section
variable {x : HF}
theorem g8 (h : ev y x.t = 8 ∧ Has E C base (x.val y)) : nt y x.i < 2 ^ 20 ∧ nt y x.j < 2 ^ 20 ∧ Der E C base (.seg (x.a.w y) (nt y x.i) (nt y x.j) (x.b.w y) (x.c.w y)) :=
  ⟨((fit8 h.1).mp h.2.1).1, ((fit8 h.1).mp h.2.1).2.1, by rw [← o8 h.1]; exact h.2.2.2⟩
theorem g9 (h : ev y x.t = 9 ∧ Has E C base (x.val y)) : (x.b.val y ≠ 0 ∧ x.a.val y = x.b.val y) ∧ Der E C base (.secret (x.a.w y) (x.c.w y) (nt y x.j) (x.d.w y)) :=
  ⟨(fit9 h.1).mp h.2.1, by rw [← o9 h.1]; exact h.2.2.2⟩
theorem g10 (h : ev y x.t = 10 ∧ Has E C base (x.val y)) : (nt y x.i < 2 ^ 20 ∧ nt y x.j < 2 ^ 20 ∧ x.d.val y ≠ 0 ∧ x.c.val y = x.d.val y) ∧
    Der E C base (.clearHd (x.c.w y) (x.a.w y) (nt y x.i) (nt y x.j) (x.b.w y)) := ⟨(fit10 h.1).mp h.2.1, by rw [← o10 h.1]; exact h.2.2.2⟩
theorem g11 (h : ev y x.t = 11 ∧ Has E C base (x.val y)) : nt y x.i < 2 ^ 20 ∧ Der E C base (.liveHd (x.c.w y) (nt y x.i) (x.b.w y)) :=
  ⟨(fit11 h.1).mp h.2.1, by rw [← o11 h.1]; exact h.2.2.2⟩
end
theorem der_clearJoin {lo es en hi s en' hi' s' l s0 t} (dl : Der E C base (.seg lo es en hi s)) (dr : Der E C base (.seg hi en en' hi' s')) (e : en + l.length = en')
    (h0 : Hs E C .s0 [num en] s0) (h1 : Ok E C (chain s0 l) s') (h2 : Ok E C (chain s l) t) : Der E C base (.seg lo es en' hi' t) :=
  dl.two dr (wt := .clearJoin l) (ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr h0, h1⟩, ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, rfl, e, rfl⟩, ok_bind.mpr ⟨_, h2, ok_pure.mpr rfl⟩⟩⟩)
theorem add_small {a n : K} {j : Nat} (h : n = a + .ofNat 64 j) (ha : a.toNat < 2 ^ 20) (hj : j ≤ 169) : a.toNat + j = n.toNat := by
  rw [h, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem clearJoin_ok : Rule.Sound ⟨8, 8, clearJoin⟩ := fun X y E C base l r o w _ hl hr => by
  have k := w.toOk
  obtain ⟨a1, _, dl⟩ := g8 (hl (by decide))
  obtain ⟨b1, b2, dr⟩ := g8 (hr (by decide))
  refine (eqd_ok k).bind fun _ e1 => (eq1_ok k).bind fun _ e2 => (s0_ok w).bind fun s0 h0 => (chainJoinG_ok w).bind fun p hp => (unary_ok k).bind fun u ⟨j, hu⟩ =>
    (pick_ok k hu (by rw [List.length_map, hp.1])).bind fun s hs => (eqd_ok k).bind fun _ e3 => (plus_ok k).bind fun n hn => (eq1_ok k).bind fun _ e4 =>
    (pick_ok k hu (by rw [List.length_map, hp.1])).bind fun t ht => seg_out k a1 b2 ?_
  obtain ⟨m, e, c1, c2⟩ := hp.2 j hu.1
  rw [← weq hs, weq e3] at c1; rw [← weq ht] at c2; rw [weq e1, nte e2] at dl; rw [e4, numF_ok k hu] at hn
  exact der_clearJoin dl dr (by rw [e]; exact add_small hn b1 hu.1) h0 c1 c2
theorem noteStart_ok : Rule.Sound (r0 noteStart) := fun _ _ _ _ base _ _ _ w _ _ _ => (note_ok w).bind fun _ h =>
  has_of w.toOk (ev_k w.toOk 9) ((fit9 (ev_k w.toOk 9)).mpr ⟨h.2.2.1, rfl⟩) (by rw [o9 (ev_k w.toOk 9)]; exact h.2.2.2 base)
theorem der_bound {lo es hi s id pk v mk j l s0} (dl : Der E C base (.seg lo es (es + j) hi s)) (dr : Der E C base (.secret id pk v mk))
    (h0 : Hs E C .s0 [num es] s0) (h1 : All2 (fun a b => Ok E C (nf mk a) b) (List.range' es j) l) (h2 : Ok E C (chain s0 l) s) : Der E C base (.clearHd id lo es (es + j) hi) :=
  dl.two dr (wt := .bind) (ok_bind.mpr ⟨l, by rw [Nat.add_sub_cancel_left]; exact ok_mapM.mpr h1, ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr h0, h2⟩,
    ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_pure.mpr rfl⟩⟩⟩)
theorem bindRow_ok : Rule.Sound ⟨8, 9, bindRow⟩ := fun X y E C base l r o w _ hl hr => by
  have k := w.toOk
  obtain ⟨a1, a2, dl⟩ := g8 (hl (by decide))
  obtain ⟨z, dr⟩ := g9 (hr (by decide))
  refine (s0_ok w).bind fun s0 h0 => (bindG_ok w (by omega)).bind fun p hp => (unary_ok k).bind fun u ⟨j, hu⟩ =>
    (pick_ok k hu (by rw [List.length_map, hp.1])).bind fun s hs => (eqd_ok k).bind fun _ e1 => (pickz_ok k hu (by rw [List.length_map, hp.1])).bind fun t ht =>
    (eq1_ok k).bind fun _ e2 => has_of k (ev_k k 10) ((fit10 (ev_k k 10)).mpr ⟨a1, a2, z⟩) ?_
  obtain ⟨e, m, c1, c2⟩ := hp.2 j hu.1
  rw [← nte ht, nte e2] at e; rw [← weq hs, weq e1] at c2; rw [e] at dl
  have := der_bound dl dr h0 c1 c2
  rw [← e] at this; rw [o10 (ev_k k 10)]; exact this
theorem lvOpen_ok : Rule.Sound (r1 9 lvOpen) := fun X y E C base l r o w _ hl _ => by
  have k := w.toOk
  obtain ⟨⟨z, c⟩, dl⟩ := g9 (hl (by decide))
  rw [← c] at z
  refine (mem_ok w).bind fun m ⟨_, _, _, hm⟩ => (eqd_ok k).bind fun _ e => (st_ok w).bind fun q ⟨_, hq⟩ => (lec_ok k).bind fun _ (le : nt y o.i ≤ 1048575) =>
    lvOut_ok k (by omega) ?_
  rw [weq e, ← weq c] at hm
  exact der_born dl le (hm (w_ne z) 0 [] _ (Nat.zero_le _) (ok_pure.mpr rfl)) hq
theorem der_lvExtend {id e a en hi} (dl : Der E C base (.liveHd id e a)) (dr : Der E C base (.clearHd id a e en hi)) : Der E C base (.liveHd id en hi) :=
  dl.two dr (wt := .liveExtend) (ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, rfl, rfl⟩, ok_pure.mpr rfl⟩)
theorem lvExtend_ok : Rule.Sound ⟨11, 10, lvExtend⟩ := fun X y E C base l r o w _ hl hr => by
  have k := w.toOk
  obtain ⟨_, dl⟩ := g11 (hl (by decide))
  obtain ⟨b, dr⟩ := g10 (hr (by decide))
  refine (eqd_ok k).bind fun _ e1 => (eq1_ok k).bind fun _ e2 => (eqd_ok k).bind fun _ e3 => lvOut_ok k b.2.1 ?_
  rw [← weq e1, ← nte e2, ← weq e3] at dr
  exact der_lvExtend dl dr
theorem der_cross {id e a lo en hi} (dl : Der E C base (.liveHd id e a)) (dr : Der E C base (.clearHd id lo e en hi)) (h1 : en = e + 1) (h2 : en ≤ cf.emax)
    (h3 : Hs E C .ep [a, num en] hi) : Der E C base (.liveHd id en hi) :=
  dl.two dr (wt := .cross) (ok_bind.mpr ⟨_, ok_h.mpr h3, ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, rfl, h1, h2, rfl⟩, ok_pure.mpr rfl⟩⟩)
theorem lvCross_ok : Rule.Sound ⟨11, 10, lvCross⟩ := fun X y E C base l r o w _ hl hr => by
  have k := w.toOk
  obtain ⟨_, dl⟩ := g11 (hl (by decide))
  obtain ⟨b, dr⟩ := g10 (hr (by decide))
  refine (plus_ok k).bind fun n hn => (eq1_ok k).bind fun _ e0 => (h1_cl k).bind fun q hq => (eqd_ok k).bind fun _ e1 => (eq1_ok k).bind fun _ e2 =>
    (eqd_ok k).bind fun _ e3 => lvOut_ok k b.2.1 ?_
  have hq := c2 w (a := l.b) (b := int r.j) hq (val_intA _) fr_ep
  rw [weq e1] at hq; rw [← e0, ev_k k] at hn; rw [← weq e3] at dr; rw [nte e2] at dl
  exact der_cross dl dr (succ_nat hn (Nat.lt_trans b.1 (by decide))) (Nat.le_of_lt_succ b.2.1) hq
theorem spendAttach_ok : Rule.Sound ⟨11, 9, spendAttach⟩ := fun X y E C base l r o w _ hl hr => by
  have k := w.toOk
  obtain ⟨_, dl⟩ := g11 (hl (by decide))
  obtain ⟨_, dr⟩ := g9 (hr (by decide))
  refine (eqd_ok k).bind fun _ e1 => (lec_ok k).bind fun _ (le : _ ≤ MAX) => (nfs_ok w).bind fun f hf => out_has k (ev_k k 12) ?_
  rw [← weq e1] at dr; rw [o12 (ev_k k 12)]
  exact der_bind dl dr le hf
theorem outputAttach_ok : Rule.Sound (r0 outputAttach) := fun _ _ _ _ _ _ _ _ w _ _ _ => (lec_ok w.toOk).bind fun _ (le : _ ≤ MAX) => (eq1_ok w.toOk).mono fun _ e =>
  have t := e.trans (ev_k w.toOk 13); ⟨fit0 t, deep0 t, by rw [o13 t]; exact der_ouh le⟩
theorem two_in {a b s t : K} (e1 : s = 0 + a) (e2 : t = s + b) (l1 : a.toNat ≤ MAX) (l2 : b.toNat ≤ MAX) :
    BitVec.ofNat 72 a.toNat + .ofNat 72 b.toNat = .ofNat 72 (t.toNat + 2 ^ 64 * (0 : K).toNat) := by
  unfold MAX at *
  have z : (0 : K).toNat = 0 := rfl
  have e1 := add_nat e1 (by omega); have e2 := add_nat e2 (by omega)
  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, z]; omega)
theorem spendTwo_ok : Rule.Sound ⟨11, 11, spendTwo⟩ := fun X y E C base l r o w _ hl hr => by
  have k := w.toOk
  obtain ⟨_, dl⟩ := g11 (hl (by decide))
  obtain ⟨_, dr⟩ := g11 (hr (by decide))
  refine (eqd_ok k).bind fun _ e1 => (oldIn_ok w).bind fun a ha => (oldIn_ok w).bind fun b hb => (plus_ok k).bind fun s h1 => (plus_ok k).bind fun t h2 =>
    (oneChunk_ok w).bind fun n hn => actOut_ok k ?_
  rw [← weq e1] at dr; rw [ev_nil] at h1 ⊢
  have d := der_acts (ha.2.2 base _ dl) (hb.2.2 base _ dr) (by simp)
  rw [two_in h1 h2 ha.2.1 hb.2.1] at d
  exact hn (by simp only [List.map, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha.1.symm, hb.1.symm⟩) d rfl
end PrimeDesign.CircuitLink.FundsRows
