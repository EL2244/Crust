import LinkProofs.SigningCircuit
import LinkProofs.RangesIdentities
import LinkProofs.ReleasePayment
/-! Soundness of the check for the release circuit r. -/
namespace PrimeDesign.CircuitLink
open FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.val ev md
theorem tre_list {k : Kind} {j r m n} (h : Tre cf E C j r m) (hj : j ≤ 9) (c : Hs E C .list [k.w, num j, r] n) : ∃ u, Ok E C ((Op.list k u).name cf) n ∧ (nz u).Perm m := by
  obtain ⟨v, a, b⟩ := h
  refine ⟨v, ?_, b⟩
  simp only [Op.name, ok_bind, ok_need, ok_h, chunks_len a, Nat.mul_div_cancel_left _ cf_ok.2.1, lg_two]
  exact ⟨(), hj, _, a, c⟩
theorem chunk_tre (w : Wd X y E C) : Sp (chunk X) fun r => Ok E C (chunks cf 0 (r.1.map (·.w y))) (r.2.w y) := (chunk_ok w.toOk).mono fun _ h =>
  ok_bind.mpr ⟨(), ok_need.mpr (by rw [List.length_map, h.1]; rfl), ok_h.mpr (h.2.w w (by rw [h.1]; rfl))⟩
theorem list2_ok (w : Wd X y E C) : Sp (list2 X) fun r => ∃ u, Ok E C ((Op.list .act u).name cf) (r.2.w y) ∧ (nz u).Perm (nz (r.1.map (·.w y))) :=
  have o := w.toOk
  (chunk_tre w).bind fun a ha => (chunk_tre w).bind fun b hb => (h1_ok w).bind fun h hn => (gate_ok o).bind fun g hg => (tie1 o).bind fun _ t => (h1_cl o).bind fun n c => Sp.pure (by
    simp only [List.map_cons, List.map_nil, val2, ev_k o, val_add] at c hn hg
    rw [List.map_append, nz_append]
    rcases hg with ⟨e, v⟩ | ⟨e, v⟩ <;> rw [e, v] at c
    · obtain ⟨u, p, q⟩ := em_tre w (Nat.zero_le 12)
      rw [← w_eq (t e)] at p
      rw [chunks_inj w.G hb p, q.eq_nil, List.append_nil]; rw [xz] at c
      exact tre_list ⟨_, ha, .refl _⟩ (Nat.zero_le 9) (c.hs w (list_frame .act (Nat.zero_le 9) _))
    · rw [← BitVec.xor_assoc, xs, zx] at c
      exact tre_list (Tre.node ⟨_, ha, .refl _⟩ ⟨_, hb, .refl _⟩ hn) (by decide) (c.hs w (list_frame .act (j := 1) (by decide) _)))
theorem movG_ok (w : Wd X y E C) {p a q t} (hq : Anc y E C q t) : Sp (movG X p a q) fun _ => Moves E C (a.w y) (t.w y) := by
  cases p
  · exact (eqd_ok w.toOk).mono fun _ e _ _ _ d => by rw [← hq.2, ← w_eq e]; exact d
  · exact underG_ok w hq
theorem skip_ok (o : X.Ok y) : Sp (skipPay X) fun _ => True := (hh_ok o).bind fun _ _ => Sp.pure trivial
theorem approve_ok (w : Wd X y E C) {l : HF} {kid} (hk : kid = true → Der E C base (.auths (l.d.w y) (l.e.w y) (l.c.w y))) : Sp (approve X l kid) fun a => a.2.w y ≠ 0 ∧
    ∃ ws, ws.length ≤ 16 ∧ (nz (a.1.map (·.w y))).Perm ws ∧ Der E C base (.loose (.auths 0 (a.2.w y) 0) (ws.map .word)) := by
  have o := w.toOk
  refine (signedG_ok w).bind fun s sg => (walkG_ok w).bind fun r hr => (h1_ok w).bind fun u c => Sp.bind ?_ fun _ k => Sp.pure ⟨w.G.ne0 c, Der.last sg hr.2 c k⟩
  cases kid
  · exact (eq1_ok o).mono fun _ e => .inl (by rw [e, ev_k o]; rfl)
  · refine (hh_ok o).bind ?_
    rintro ⟨q, h⟩ ⟨⟨_, (rfl : q = _), _, rfl, _, rfl, n, _, rfl, rfl⟩, c2⟩
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    refine (eqd_ok o).bind fun _ e => (eqd_ok o).bind fun _ e2 => (le_ok o).mono fun _ b => .inr ⟨_, _, _, _, hk rfl, b, ?_⟩
    have := sg_hs w c2 e
    rw [ev_k o, show (1 : K).toNat = 1 from rfl] at this
    rw [← w_eq e2]; exact this
theorem closeR_ok (w : Wd X y E C) {h : HF} {A : Dv} {u} (d : Der E C base (.bun (h.b.w y) u (A.w y))) : Sp (closeR X h A) fun _ => Has E C base (h.val y) :=
  (h1_ok w).bind fun _ c => (oneChunk_ok w).bind fun _ f => stampOut_ok w.toOk (f (fun m => w.G.ne0 c (List.mem_singleton.mp m).symm) (d.close c) rfl)
theorem sumR_ok (w : Wd X y E C) {h : HF} {A : Dv} {ws : List Dv} (k : ∀ l, Ok E C ((Op.list .act l).name cf) (A.w y) →
    ∃ u p, Keyed E C p ∧ (p.flatMap (·.mem)).Perm (nz l ++ nz (ws.map (·.w y))) ∧ Der E C base (.loose (.bun (h.b.w y) u 0) p)) : Sp (sumR X h A ws) fun _ => Has E C base (h.val y) :=
  (list2_ok w).bind fun _ ⟨l, a1, a2⟩ => (list2_ok w).bind fun _ ⟨_, b1, b2⟩ => (eqd_ok w.toOk).bind fun _ e => (netG_ok w.toOk).bind fun _ n => by
    obtain ⟨u, p, k1, k2, d⟩ := k l (w_eq e ▸ a1)
    rw [List.map_append, nz_append] at n
    exact closeR_ok w (d.exact1 rfl k1 b1 (k2.trans (((a2.append_right _).trans n).trans b2.symm)))
theorem nz_of {l m : List W} (h : (nz l).Perm m) : (nz m).Perm (nz l) := by rw [nz_self fun z => nz_nz _ (h.symm.subset z)]; exact h.symm
theorem relJoin_ok (p) : (r1 18 (relJoin · · · p)).Sound := fun X y E C base l _ h w _ hl _ => (approve_ok (base := base) (l := l) (kid := false) w nofun).bind fun _ ⟨_, ws, n, q, d⟩ =>
  (less4_ok w.toOk).bind fun _ lt => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m => (skip_ok w.toOk).bind fun _ _ => sumR_ok w fun u hu =>
    ⟨_, _, (Keyed.lst hu).app .words, by
      rw [List.flatMap_append, lst_mem, words_mem, List.map_append, nz_append, List.map_replicate, w_d0, nz_zero, List.append_nil]; exact (nz_of q).append_left _,
    ((m (.bun · _ _) (fun _ _ _ => rfl) (kid18 hl)).loose u).join d (by rwa [sw, sw]) (by simp; omega)⟩
theorem relClose_ok (p) : (r1 18 (relClose · · · p)).Sound := fun _ _ _ _ _ _ _ _ w _ hl _ => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m =>
  closeR_ok w (m (.bun · _ _) (fun _ _ _ => rfl) (kid18 hl))
theorem Der.keep {a Y ch i s x} (h : Der E C base (.stamp a Y)) (c : Ok E C (Pth.name cf ⟨ch, i, s, 0, []⟩ .wd x) Y) : Der E C base (.loose (.stamp a 0) [.word x]) :=
  h.one (wt := .keep ⟨ch, i, s, 0, []⟩ x) (ok_bind.mpr ⟨_, c, ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, rfl⟩, ok_pure.mpr rfl⟩⟩)
theorem relKeep_ok (p) : (r1 15 (relKeep · · · p)).Sound := fun _ _ _ _ _ _ _ _ w _ hl _ => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m =>
  (skip_ok w.toOk).bind fun _ _ => (list2_ok w).bind fun _ _ => (list2_ok w).bind fun _ _ => (mem_ok w).bind fun _ ⟨_, _, _, k⟩ => (eqd_ok w.toOk).bind fun _ e =>
    (nzd_ok w.toOk).bind fun _ z => (oneChunk_ok w).bind fun _ f => stampOut_ok w.toOk (f (fun m => w_ne z (List.mem_singleton.mp m).symm)
      ((m (.stamp · _) (fun _ _ _ => rfl) (kid15 hl)).keep (k (w_ne z) 0 [] _ (Nat.zero_le _) (ok_pure.mpr (w_eq e)))) rfl)
theorem pay_join {a u : W} {p : List PrimeDesign.Part} {l rs ds ws vs : List W} (hp : Keyed E C p) (pl : p.length ≤ 1) (pm : p.flatMap (·.mem) = nz l) (z : u ≠ 0) (n1 : ws.length ≤ 16) (q1 : (nz rs).Perm ws)
    (d1 : Der E C base (.loose (.auths 0 u 0) (ws.map .word))) (n2 : vs.length ≤ 5) (q2 : (nz ds).Perm vs) (d2 : Der E C base (.loose (.bun a 0 0) (p ++ vs.map .word))) :
    ∃ u p, Keyed E C p ∧ (p.flatMap (·.mem)).Perm (nz l ++ nz (rs ++ ds)) ∧ Der E C base (.loose (.bun a u 0) p) :=
  ⟨_, _, (hp.app .words).app .words, by
    rw [List.flatMap_append, List.flatMap_append, pm, words_mem, words_mem, nz_append, List.append_assoc]
    exact (List.perm_append_comm.trans ((nz_of q1).append (nz_of q2))).append_left _, d2.join d1 (swap_pos z) (by simp; omega)⟩
theorem relPay_core (w : Wd X y E C) {l h : HF} {kid sp} (hk : kid = true → Der E C base (.auths (l.d.w y) (l.e.w y) (l.c.w y)))
    (hi : sp = true → Der E C base (.liveHd (l.c.w y) (nt y l.i) (l.b.w y))) : Sp (relPay X l h kid sp) fun _ => Has E C base (h.val y) :=
  (approve_ok w hk).bind fun _ ⟨z, _, n, q, d⟩ => (anchorG_ok w).bind fun _ hq => (payG_ok w hq hi).bind fun _ k => sumR_ok w fun u hu => by
    obtain ⟨_, n2, q2, d2⟩ := k 0 [] (.inl ⟨rfl, rfl, ev_nil, ev_nil⟩)
    rw [List.map_append]; exact pay_join .nil (Nat.zero_le 1) (nil_eps w hu rfl).symm z n q d n2 q2 d2
theorem relAct_ok (p) : (r1 14 (relAct · · · p)).Sound := fun X y E C base l _ h w _ hl _ =>
  (approve_ok (base := base) (l := l) (kid := false) w nofun).bind fun _ ⟨z, _, n, q, d⟩ => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m => (payG_ok (base := base) w hq (fun h => by cases h)).bind fun _ k =>
    sumR_ok w fun u hu => by
      obtain ⟨_, n2, q2, d2⟩ := k _ [_] (.inr ⟨rfl, (m (.act · _ _) (fun _ _ _ => rfl) (kid14 hl)).loose u⟩)
      rw [List.map_append]; exact pay_join (.lst hu) (Nat.le_refl 1) lst_mem z n q d n2 q2 d2
theorem relRule_ok (md p) : (relRule md p).Sound := by
  unfold relRule; split
  · exact relJoin_ok p
  · exact relClose_ok p
  · exact relKeep_ok p
  · exact fun _ _ _ _ _ _ _ _ w _ _ _ => relPay_core w (fun h => by cases h) (fun h => by cases h)
  · exact fun _ _ _ _ _ _ _ _ w _ hl _ => relPay_core w (fun _ => kid16 hl) (fun h => by cases h)
  · exact relAct_ok p
  · exact fun _ _ _ _ _ _ _ _ w _ hl _ => relPay_core w nofun fun _ => (g11 (hl (by decide : (11 : K) ≠ 0))).2
  · exact fun _ _ _ _ _ _ _ _ w _ hl _ => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m =>
      out_has (t := 15) w.toOk (hl (by decide : (15 : K) ≠ 0)).1 (by rw [hf15 (by exact (hl (by decide : (15 : K) ≠ 0)).1)]; exact m (.stamp · _) (fun _ _ _ => rfl) (kid15 hl))
  · exact fun _ _ _ _ _ _ _ _ w _ hl _ => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m =>
      out_has (t := 18) w.toOk (hl (by decide : (18 : K) ≠ 0)).1 (by rw [hf18 (by exact (hl (by decide : (18 : K) ≠ 0)).1)]; exact m (.bun · _ _) (fun _ _ _ => rfl) (kid18 hl))
  · exact fun _ _ _ _ _ _ _ _ w _ hl _ => (anchorG_ok w).bind fun _ hq => (movG_ok w hq).bind fun _ m =>
      out_has (t := 14) w.toOk (hl (by decide : (14 : K) ≠ 0)).1 (by rw [hf14 (by exact (hl (by decide : (14 : K) ≠ 0)).1)]; exact m (.act · _ _) (fun _ _ _ => rfl) (kid14 hl))
  all_goals exact id_ok
theorem planR_ok : planR.Sound := fun _ _ ha => List.mem_singleton.mp ha ▸ go1_ok (relRule_ok _ _)
theorem planSg_ok : planSg.Sound := fun _ _ ha => List.mem_singleton.mp ha ▸ sgApp_ok _ _
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.planR_ok
#print axioms PrimeDesign.CircuitLink.planSg_ok
