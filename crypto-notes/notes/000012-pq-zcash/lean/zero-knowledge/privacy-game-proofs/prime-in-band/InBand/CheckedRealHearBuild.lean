import InBand.CheckedRealPayRedo
/-! Pay, naming, showing; seen and unseen instructions, Hear, Build -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Par} {ω : K Tag Nat → Nat} {s t : Bool} {F : List Frm} {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "EV" => Tm.ev ω
local notation "SC" => scheme (U := U) P
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm × List Frm} {L : Led} {ld : List Nat} {τ : Nat}
  {Q : List (Nat × List (Fin U)) × Nat} {a : Aux} {V : View U}
local notation "RI" => RInv P ω s
theorem mapM_ex {α β γ δ} {f : α → Option β} {g : β → δ} {k : γ → δ} {l l'}
    (h : List.Forall₂ (fun a c => ∃ b, f a = some b ∧ g b = k c) l l') : ∃ m, l.mapM f = some m ∧ m.map g = l'.map k := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih => obtain ⟨b, c, d⟩ := a; obtain ⟨m, e, f⟩ := ih; exact ⟨b :: m, by simp [List.mapM_cons, c, e], by simp [d, f]⟩
theorem exec_pay (I : RC P ω s F C h a (view σ)) {u p r f} (ok : (C.K s).ok P.M C.L.length (.pay u p r f)) (lc : oneFee (C.K s) (.pay u p r f))
    (rm : (Ins.pay u p r f).room) :
    DenS ω t (execT P s t C h (.pay u p r f)) (Ran P ω s F C σ a (.pay u p r f) ⟨C.t, u, r, f⟩) := by
  obtain ⟨n, hon, w1, w2⟩ := of_decide_eq_true ok
  replace n : (C.K s).pays.lookup u = none := by simpa using n
  generalize he : entry s C h p (P.em p.info r) (some f) = e
  have i1 : List.Forall₂ (fun x y => h.notes.lookup x = some y) p.ins e.ins := he ▸ f2_look p.ins fun z m =>
    let ⟨_, _, b, _⟩ := w1.2.2 z m; (I.look b).imp fun _ => And.left
  have i2 : List.Forall₂ (fun x (y : NT U) => (∃ b, (σ.took.lookup x).map (·.2) = some b ∧
      (b.1, (note (Ho ω) σ.box.2 b).getD .zero) = (adv ω y.a y.k, y.N.map EV)) ∧
      (((C.K s).notes.lookup x).map (·.value)).getD 0 = y.N.v ∧ ((C.K s).notes.lookup x).map (·.owner) = some y.a ∧
      y.k ≤ (adrs (C.K s) y.a).length ∧ hn (Ho ω) .cm (y.N.map EV) = EV y.id ∧ born C.L (hn (Ho ω) .cm (y.N.map EV)) = y.b) p.ins e.ins :=
    ((List.forall₂_and_left _ _).2 ⟨w1.2.2, i1⟩).imp fun x z ⟨⟨_, r, b, _⟩, g⟩ => by
      obtain ⟨y', g', c, d, gd, k⟩ := I.look b
      cases g.symm.trans g'; rw [show _ = _ from b]; obtain ⟨o, g1, g2⟩ := I.tlook g
      exact ⟨⟨_, congrArg _ g1, by rw [show note (Ho ω) σ.box.2 _ = _ from g2]; rfl⟩, d.symm, congrArg _ c.symm, k, gd.id.symm, gd.bn⟩
  have i3 : (p.ins.map fun x => (((C.K s).notes.lookup x).map (·.value)).getD 0) = e.ins.map (·.N.v) ∧
      (C.K s).owners p.ins = e.ins.map (·.a) ∧ ∀ y ∈ e.ins, y.k ≤ (adrs (C.K s) y.a).length ∧
      hn (Ho ω) .cm (y.N.map EV) = EV y.id ∧ born C.L (hn (Ho ω) .cm (y.N.map EV)) = y.b := by
    generalize e.ins = l at i2; generalize p.ins = l' at i2
    induction i2 with
    | nil => simp [Book.owners]
    | cons a _ ih => exact ⟨by simp only [List.map_cons, a.2.1, ih.1],
        by simp only [Book.owners, List.filterMap_cons, a.2.2.1, List.map_cons, ← ih.2.1], List.forall_mem_cons.2 ⟨a.2.2.2, ih.2.2⟩⟩
  obtain ⟨il, i4, i5⟩ := mapM_ex (i2.imp fun _ _ => And.left)
  have o0 : ∀ o ∈ p.outs, resA σ.adr o.2.2.1 = some (EV (adrT (C.K s) o.2.2.1), EV (ekT (C.K s) o.2.2.1)) := fun o m => by
    cases c : o.2.1
    · obtain ⟨z, b, -⟩ := (out_name (u := 0) m).2.2 c; rw [b]; rfl
    · obtain ⟨w, b⟩ := Option.isSome_iff_exists.1 (hon o m c)
      have := I.adr _ _ b
      generalize o.2.2.1 = z at *
      cases z; rfl
      simp only [adrT, ekT, Sum.elim_inr, b, Option.elim]; exact this
  have o1 : List.Forall₂ (fun o y => y.2 = o.2.2.2 ∧ (resA σ.adr o.2.2.1).map (·.1) = some (y.1.ev ω)) p.outs e.outs :=
    he ▸ List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o m => ⟨rfl, congrArg _ (o0 o m)⟩)
  generalize hol : p.outs.map (fun o => ((EV (adrT (C.K s) o.2.2.1), EV (ekT (C.K s) o.2.2.1)), o.2.2.2)) = ol
  have o2 : ol.map (·.2) = p.outs.map (·.2.2.2) := by rw [← hol, List.map_map]; rfl
  have o3 : ol.length ≤ p.memo.length := by rw [← hol, List.length_map]; exact (of_decide_eq_true rm).2
  have ew : e.w = (p.rest (C.K s) 0).toNat := he ▸ rfl
  have bal : 0 ≤ p.rest (C.K s) 0 ∧ p.rest (C.K s) 0 ≤ P.M := by
    obtain ⟨-, w3, w4⟩ := w2; simp only [Side.rest] at w3 w4 ⊢; omega
  have al : σ.exec SC ω s C (.pay u p r f) = σ.run SC ω C (p.w :: (C.K s).owners p.ins)
      ((SC).pay ⟨C.t, u, r, f⟩ ⟨il, ol, p.v, p.info, p.memo, p.outs.map (p.txt ·.1)⟩) := by
    simp only [Priv.exec, Priv.alg]
    rw [i4, Option.bind_some, mapM_f2 (l' := ol) (hol ▸ List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o m => by
      rw [show σ.res o.2.2.1 = _ from o0 o m]; rfl))]
    rfl
  have pe : (SC).pay ⟨C.t, u, r, f⟩ ⟨il, ol, p.v, p.info, p.memo, p.outs.map (p.txt ·.1)⟩
      ω C.t C.L ((p.w :: (C.K s).owners p.ins).map (view σ).held) σ.box =
      if Shape P (C.K s) p ∧ (release (U := U) P (Ho ω) (e.ev ω) ⟨C.t, u, r, f⟩ C.L).isSome then
        (release P (Ho ω) (e.ev ω) ⟨C.t, u, r, f⟩ C.L,
        [{ (view σ).cur p.w with plans := ((view σ).cur p.w).plans ++ [(u, e.ev ω)] }], σ.box) else (none, [], σ.box) := by
    have g : (((e.ins.map fun y => (adv ω y.a y.k, y.N.map EV)).map (·.2.v)).sum : Nat) -
        ((ol.map (·.2)).sum : Nat) - p.v = p.rest (C.K s) 0 := by
      simp only [Side.rest, i3.1, o2, List.map_map, Nat.cast_zero, sub_zero]; rfl
    have q : (e.ins.map fun y => (mk (Ho ω) (y.N.map EV).rcm (nk (Ho ω) (ω (.atom (2 * y.a))) (((view σ).cur y.a).idx ω (adv ω y.a y.k)))
        (hn (Ho ω) .cm (y.N.map EV)), born C.L (hn (Ho ω) .cm (y.N.map EV)))) = (e.ev ω).ins :=
      List.map_congr_left fun y m => by rw [I.idx (i3.2.2 y m).1, (i3.2.2 y m).2.2, (i3.2.2 y m).2.1]; rfl
    have q' : (e.ins.map fun y => Row.mk y.a 0 (avk (Ho ω) y.a (ω (.atom (2 * y.a)))) (ak (Ho ω) y.a (ω (.atom (2 * y.a)))
        (((view σ).cur y.a).idx ω (adv ω y.a y.k))) (hn (Ho ω) .cm (y.N.map EV)) (y.N.map EV)) = e.I.map (Row.ev ω) := by
      rw [TE.I, List.map_map]; exact List.map_congr_left fun y m => by rw [I.idx (i3.2.2 y m).1, (i3.2.2 y m).2.1]; rfl
    have zo : (ol.map fun o => (o.1.1, o.2)) = (e.ev ω).outs := by rw [← hol, ← he]; simp only [TE.ev, TE.ev0, TE.ev0, entry, List.map_map, List.zip_map']; rfl
    have ze : (ol.map (·.1.2)).zip (p.outs.map (p.txt ·.1)) = (e.ev ω).eks := by
      rw [← hol, ← he]; simp only [TE.ev, TE.ev0, TE.ev0, entry, List.map_map, List.zip_map']; rfl
    have il' : il.length = e.ins.length := by simpa using congrArg List.length i5
    have z1 : payer (Ho ω) (ω (.atom (2 * C.t + 1))) (e.I.map (Row.ev ω)) p.w (ω (.atom (2 * p.w))) p.info = EV e.π :=
      he ▸ (pi_ev (entry s C h p (P.em p.info r) (some f))).symm
    have z2 : rkAt (Ho ω) (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)) p.info (e.rows.map (Row.ev ω) ++ [xrow (Ho ω) (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)) p.w (EV e.π)
        ((adv ω p.w 0).1, (p.rest (C.K s) 0).toNat - f)]) e.rows.length = (e.ev0 ω).cx := by
      simp only [TE.ev0, TE.rx, tm, rk_ev, List.map_append]; rw [← he]; rfl
    have z3 : rows (Ho ω) (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)) (e.I.map (Row.ev ω)) (e.ev ω).outs p.w (EV e.π)
      ((adv ω p.w 0).1, f) (P.em p.info r) f (fun k => ((e.ev ω).eks.getD k (0, 0)).2) = e.rows.map (Row.ev ω) := he ▸ (rows_ev _).symm
    have z : (⟨ω (.atom (2 * C.t + 1)), (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)), (e.ev ω).ins, (e.ev ω).outs, (e.ev ω).eks, (adv ω p.w 0).1, (adv ω p.w 0).2,
      f, p.v, p.info, p.memo, (e.ev0 ω).c, (e.ev0 ω).fw, P.em p.info r, f, (p.rest (C.K s) 0).toNat - f, (e.ev0 ω).cx, 0⟩ : Ent) = e.ev0 ω := by subst he; rfl
    have z' : (⟨ω (.atom (2 * C.t + 1)), (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)), (e.ev ω).ins, (e.ev ω).outs, (e.ev ω).eks, (adv ω p.w 0).1, (adv ω p.w 0).2,
      f, p.v, p.info, p.memo, (e.ev0 ω).c, (e.ev0 ω).fw, P.em p.info r, f, (p.rest (C.K s) 0).toNat - f, (e.ev0 ω).cx, txid (Ho ω)
        ⟨((e.ev0 ω).cx :: (perm (e.ev0 ω).c).map ((e.ev0 ω).c.getD · 0)).insertionSort (· ≤ ·), (e.ev0 ω).fw, p.v, p.info, (e.ev0 ω).cells (Ho ω)⟩⟩ : Ent) = e.ev ω := by subst he; rfl
    have z4 : (List.range (e.rows.length - 1)).map (rkAt (Ho ω) (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)) p.info (e.rows.map (Row.ev ω))) = (e.ev0 ω).c ∧
        fwAt (Ho ω) (root (Ho ω) (ω (.atom (2 * p.w))) (coin (Ho ω) (ω (.atom (2 * C.t + 1))) 3 0)) p.info (e.rows.map (Row.ev ω)) (e.rows.length - 1) = (e.ev0 ω).fw := by
      simp only [TE.ev0, TE.rk, TE.fw, tm, rk_ev, fw_ev, ← rows_len]; rw [← he]; exact ⟨rfl, rfl⟩
    have len : (e.ev ω).n = p.slots.length := by
      simp only [Ent.n, TE.ev, TE.ev0, TE.ev0, List.length_map, ← i1.length_eq, ← o1.length_eq]; exact sl_len p
    simp only [scheme, List.map_cons, List.head?_cons, Option.elim, List.tail_cons, i5, g]
    simp only [i3.2.1, List.map_map, List.zip_map', Function.comp_def, View.held, (I.wal _).1, q, q', zo, ze, z1, z2, z3, z4, z, z', len, bal, eq_true (show ∀ o ∈ ol, 0 < o.2 from hol ▸ List.forall_mem_map.2 (of_decide_eq_true lc).1),
      eq_true (show ol.length + 4 ≤ p.memo.length by rw [← hol, List.length_map]; exact (of_decide_eq_true lc).2), eq_true (show (f : _root_.Int) ≤ p.rest (C.K s) 0 by have := w2.2.1; simp only [Side.rest] at this ⊢; omega), il', o3,
      List.length_map, true_and, List.forall_mem_map]
    refine if_congr (and_assoc.symm.trans (and_congr (and_congr (by simp only [i3.2.1, List.forall_mem_map]) ?_) (and_iff_right fun y m => ?_))) rfl rfl
    · rw [← List.forall_mem_map (f := fun y : Ad × Nat => y.2) (P := (· ≤ P.M)), o2, List.forall_mem_map, outs_le w2.1]
    · rw [I.idx (i3.2.2 y m).1, (I.wal _).2]; exact (i3.2.2 y m).1
  simp only [execT, he]
  have em : e.em = P.em p.info r := he ▸ rfl
  have fc : f = e.fm := he ▸ rfl
  have sm := fun z m => Option.isSome_iff_exists.2 ((w1.2.2 z m).2.imp fun _ => And.left)
  split
  · rename_i c
    have v : Srv P ω σ.adr p e := ⟨he ▸ ⟨rfl, rfl, rfl, rfl⟩, i1.length_eq.symm, o1, ⟨by omega, (outs_le w2.1).2 c.2⟩,
      he ▸ List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o m => congrArg _ (o0 o m)), (of_decide_eq_true rm).2, (of_decide_eq_true lc).2⟩
    refine (I.free (y := ⟨C.t, u, r, f⟩) i1 ew w1 w2 (fun m g => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (em.symm.trans g); exact Nat.le_add_right ..) fc).bind fun _ g => .of (.pure rfl) ?_
    rw [if_pos ⟨c, by rw [g]; rfl⟩] at pe
    obtain ⟨e1, e2⟩ := run_eq (P := P) pe
    have l : (h.pend ++ [(u, e)]).lookup u = some e := look_new (I.w2 u n).1
    refine ⟨by rw [al, e1, g, l]; rfl, by rw [al]; rfl, ?_, fun c => by rw [l] at c; cases c⟩
    rw [al, e2]
    refine ((I.addPay (x := some e) n (by simpa using c) sm (fun _ c => by cases c; exact ⟨v, i1, ew, fun l => by rw [em, Par.em, l]; rfl, fun y m c => by have := (I.u2 y m).2.1; rw [c, n] at this; cases this⟩) (fun w => ?_) ?_
      fun w => ?_).addVer
      (y := ⟨C.t, u, r, f⟩) rfl (by simp only [look_new n]; rfl) (fe := fun _ d => by cases l.symm.trans d; exact fc) fun _ _ c d _ => by
        cases (look_new n).symm.trans c; cases l.symm.trans d; exact em).tick (by exact List.append_nil _) (by rfl) (by rfl) (by rfl) le_rfl
    · by_cases c : w = p.w
      · subst c; simpa using fun u' c => look_ne c
      · rw [look_none.2 (by simpa using c)]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · simpa using look_new ((I.w2 u n).2 p.w)
    · by_cases c : w = p.w
      · subst c; simp
      · rw [look_none.2 (by simpa using c)]; rfl
  · rename_i c
    rw [if_neg fun d => c d.1] at pe
    obtain ⟨e1, e2⟩ := run_ro (P := P) pe
    have l := (I.w2 u n).1
    refine .of (.pure rfl) ⟨by rw [al, e1, l]; rfl, by rw [al]; rfl, ?_, fun _ => by rw [al, e2]; exact I⟩
    rw [al, e2]
    have := (I.addPay (x := none) (cur' := (view σ).cur) n (by simpa using c) sm nofun (fun w => ⟨rfl, rfl, fun _ _ => rfl⟩)
      ((I.w2 u n).2 _) fun _ => rfl)
    simp only [Option.toList_none, List.map_nil, List.append_nil] at this
    exact (this.addVer (y := ⟨C.t, u, r, f⟩) rfl (by simp only [look_new n]; rfl) (fe := fun _ d => by cases l.symm.trans d) fun _ _ _ d => by cases l.symm.trans d).tick (by exact List.append_nil _)
      (by rfl) (by rfl) (by rfl) le_rfl
theorem RInv.tock {sn ρ} (I : RI K ps fs L ld τ (sn, ρ) h a V) {K' τ' sn'}
    (g : τ ≤ τ' := by first | exact le_rfl | exact Nat.le_succ _)
    (e1 : K'.adr = K.adr := by first | rfl | exact List.append_nil _) (e2 : K'.notes = K.notes := by rfl)
    (e3 : K'.pays = K.pays := by first | rfl | exact List.append_nil _)
    (e4 : K'.vers = K.vers := by first | rfl | exact List.append_nil _)
    (e5 : sn' = sn ∨ ∃ ws, sn' = sn ++ [(ρ, ws)] := by first | exact .inl rfl | exact .inr ⟨_, rfl⟩) :
    RI K' ps fs L ld τ' (sn', ρ + 1) h a V :=
  have J := I.tick e1 e2 e3 e4 g
  ⟨J.wal, J.w1, J.w2, J.box, J.took, J.nts, J.adr, J.adr0, J.nd, J.pend, J.live, J.live0, J.u1, J.u2, J.u3, J.a1, J.a2, J.gvn,
    I.q.next (fun x b => ⟨by rcases e5 with rfl | ⟨_, rfl⟩; exacts [rfl, look_ne b], rfl, fun _ => rfl⟩) fun ws _ => (by
      simp [I.q.1 ρ le_rfl]), J.ow, J.ti⟩
theorem look_nd {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x} (d : (l.map (·.1)).Nodup) (m : x ∈ l) :
    l.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem (f := (·.1)) m)
  rw [e, List.inj_on_of_nodup_map d m (look_mem e) rfl]
variable (ω) in
def Hon.fix (h : Hon U) : Hon U := { h with plans := h.plans.map fun x => (x.1, x.2.live ω) }
theorem RInv.plans (I : RI K ps fs L ld τ Q h a V) {l sg} (e : ∀ u, l.lookup u = h.plans.lookup u) :
    RI K ps fs L ld τ Q { h with plans := l } { a with sg := sg } V :=
  ⟨I.wal, I.w1, I.w2, I.box, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, fun u p b => by simpa only [e] using I.live u p b,
    fun u b => (e u).trans (I.live0 u b), I.u1, I.u2, I.u3, I.a1, I.a2, I.gvn, I.q, I.ow, I.ti.1,
    fun c b => (I.ti.2 c b).imp fun _ => .imp_left (ents_mono (e _).trans (fun _ => id) ·), I.ti.3, I.ti.4⟩
theorem RInv.fixed (I : RI K ps fs L ld τ Q h a V) {u e} (b : h.plans.lookup u = some e) : e.live ω = e := by
  cases c : ps.lookup u; cases b.symm.trans (I.live0 u c)
  obtain ⟨-, -, _, -, d⟩ := I.live u _ c; cases b.symm.trans d; rfl
theorem den_name : ∀ (l : List (Nat × (Bool → Side G))) {ps} {h : Hon U}, RI K ps fs L ld τ Q (h.fix ω) a V → (l.map (·.1)).Nodup →
    (∀ x ∈ l, ps.lookup x.1 = none ∧ K.pays.lookup x.1 = some (x.2 s) ∧ (x.2 false).common = (x.2 s).common ∧
      (h.pend.lookup x.1).isSome) →
    DenS ω t (nameT s t l h) fun h' => RI K (ps ++ l) fs L ld τ Q (h'.fix ω) a V ∧ h'.pend = h.pend ∧
      ∀ u e, h'.plans.lookup u = some e → h.plans.lookup u = some e ∨ u ∈ l.map (·.1) ∧ e = { e.live ω with sg := none }
  | [], _, _, I, _, _ => .of (.pure rfl) ⟨by rwa [List.append_nil], rfl, fun _ _ => .inl⟩
  | x :: l, ps, h, I, nd, g => by
    obtain ⟨g1, g2, g3, g4⟩ := g x (.head _)
    obtain ⟨e, c⟩ := Option.isSome_iff_exists.1 g4
    have v := ((I.pend _ _ g2).2.2 e c).1
    refine .got c (.den (Den.each _ _ fun _ _ => .dec _) ?_)
    rw [show (sl (x.2 s)).map _ = (e.live ω).c from List.ext_getElem (by simp [live_len, v.len, (sl_perm _).length_eq])
      fun i hi _ => by
        have hi : i < (sl (x.2 s)).length := by simpa using hi
        have : (sl (x.2 s))[i] < (x.2 false).slots.length :=
          (Prod.mk.inj g3).1 ▸ List.mem_range.1 ((sl_perm _).subset (List.getElem_mem hi))
        simp [TE.live, TE.ev, TE.ev0, TE.ev0, this, (sl_nd _).idxOf_getElem]]
    have nd := List.nodup_cons.1 nd
    refine (den_name l (ps := ps ++ [x]) (h := { h with plans := h.plans ++ [(x.1, { e.live ω with sg := none })] })
      (RInv.plans (h := { h with plans := (h.fix ω).plans ++ [(x.1, e.live ω)] }) ⟨I.wal, I.w1, I.w2, I.box, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, fun u p b => ?_, fun u b => ?_, I.u1, I.u2, I.u3,
        I.a1, I.a2, I.gvn, I.q, I.ow, I.ti.1, fun c b => (I.ti.2 c b).imp fun _ => .imp_left (ents_mono look_app (fun _ => id) ·),
        I.ti.3, I.ti.4⟩ fun _ => by rw [List.map_append]; rfl) nd.2 fun z m => (g z (.tail _ m)).imp_left fun b => ?_).imp
      fun _ b => ⟨by simpa using b.1, b.2.1, fun u e' c => (b.2.2 u e' c).elim (fun c => (look_cases c).imp_right fun c => by
        obtain ⟨rfl, rfl⟩ := look_one c.2; exact ⟨.head _, rfl⟩) fun c => .inr (c.imp_left (.tail _))⟩
    · rcases look_cases b with b | ⟨-, b⟩
      · obtain ⟨b, c, e, f, g⟩ := I.live _ _ b; exact ⟨b, c, e, f, look_app g⟩
      · obtain ⟨rfl, rfl⟩ := look_one b; exact ⟨g2, g3, e, c, look_new (I.live0 _ g1)⟩
    · have c : u ≠ x.1 := fun c => by rw [c, look_new g1] at b; cases b
      rw [look_ne c] at b ⊢; exact I.live0 _ b
    · rwa [look_ne fun c => nd.1 (List.mem_map.2 ⟨z, m, c⟩)]
variable (ω) in
def fU (pd : List (Nat × TE U)) (ℓ : Nat → Nat) (y : Frm) : Body :=
  (pd.lookup y.u).elim ⟨⟨[], 0, 0, [], []⟩, 0, [], 0, 0⟩ fun e => bodyR ω (e.ev ω) y (ℓ y.e)
variable (ω) in
def oU (K : Book G) (pd : List (Nat × TE U)) (u : Nat) : List (Nat × (Ad × Nat) × Op) :=
  (K.pays.lookup u).toList.flatMap fun p => (pd.lookup u).toList.flatMap fun e =>
    openR u p ((List.range (e.ev ω).outs.length).map fun k => .inl ((e.ev ω).out (Ho ω) k, coin (Ho ω) (e.ev ω).z 2 (k + 1)))
theorem f2_eq {α β} {f : α → β} {l l'} (g : List.Forall₂ (fun a b => b = f a) l l') : l' = l.map f := by
  induction g <;> simp_all
theorem f2_perm {α β γ} {f : α → List β} {k : γ → List β} {l l'} (g : List.Forall₂ (fun a b => List.Perm (k b) (f a)) l l') :
    (l'.flatMap k).Perm (l.flatMap f) := by
  induction g with
  | nil => exact .nil
  | cons a _ ih => exact a.append ih
theorem RInv.add_look (I : RI K C.pays fs L ld τ Q h a V) {q} (hK : K.pays = (C.pre s q).pays) {u p}
    (e : (C.add P.E q).pays.lookup u = some p) : K.pays.lookup u = some (p s) := by
  rcases look_cases e with e | ⟨-, e⟩
  exacts [(I.live _ _ e).1, hK ▸ (mem_news (look_mem e)).2.2 s]
theorem reveal_no (I : RI K C.pays fs L ld τ Q h a V) {q ℓ vs out xs ok y} (hK : K.pays = (C.pre s q).pays) (hp : C.P P.E q)
    (m : y ∈ C.vers false q) (n : h.pend.lookup y.u = none) (hN : K.notes = (C.K s).notes := by rfl) :
    revealT P s t C q ℓ vs out xs ok h a = pure (.fail, h, a) := by
  obtain ⟨p, b, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1 y m
  exact if_neg fun c => by simpa [n] using (I.pend _ _ (I.add_look hK b)).1.1 ((c y m p b).of (own_eq hN _))
theorem reveal_yes (I : RI K C.pays fs C.L ld τ Q h a V) {q ℓ vs out xs ok} (gs) (hK : K.pays = (C.pre s q).pays) (hp : C.P P.E q)
    (n : ∀ y ∈ C.vers false q, (h.pend.lookup y.u).isSome)
    (hv : ∀ y ∈ vs, y.u ∈ (C.vers false q).map (·.u) ∧ P.ix (ℓ y.e) = y.e ∧ ∃ x ∈ V.ups, form P x.1 = y ∧ x.1.form P.E ∈ gs)
    {T : Tab} (hT : ∀ z, z ∈ T ↔ ∃ y ∈ vs, ∃ e, h.pend.lookup y.u = some e ∧ z ∈ (e.ev ω).tab (Ho ω))
    (hN : (C.K s).notes = K.notes := by rfl) :
    let F := fU ω h.pend ℓ
    DenS ω t (revealT P s t C q ℓ vs out xs ok h a) fun r =>
      r.1 = .sent [] (out (vs.map F)) (((C.vers false q).map (·.u)).flatMap (oU ω K h.pend) : List _) false ∧
      RI K (C.add P.E q).pays (fs.1 ++ vs, fs.2 ++ gs) C.L ld τ Q r.2.1 r.2.2
        { V with box := (((xs ++ vs.map F).map (wd P) : List Obj) + V.box.1, V.box.2 ++ T) } ∧ ok (vs.map (bare <| F ·)) := by
  intro F
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  rw [revealT, if_pos (by exact fun y m p b => ((I.pend _ _ (I.add_look hK b)).1.2 (n y m)).of (own_eq hN _))]
  refine (den_name (a := a) _ (I.plans fun u => by
    rw [look_map]; cases c : h.plans.lookup u; rfl; exact congrArg some (I.fixed c)) (news_nodup C q) fun x m => ?_).bind ?_
  · obtain ⟨b, c, d⟩ := mem_news m
    obtain ⟨y, my, e⟩ := List.mem_map.1 b
    obtain ⟨p, f, g⟩ := hp y my
    have : (C.pays ++ C.news q).lookup x.1 = some x.2 := by simp [List.lookup_append, c, look_nd (news_nodup C q) m]
    rw [← e] at this; cases this.symm.trans f
    exact ⟨c, hK ▸ d s, by cases s; exacts [rfl, g], e ▸ n y my⟩
  rintro h0 ⟨J, e, nw⟩
  have l0 : ∀ u x, h0.plans.lookup u = some x → ∃ g, x = { x.live ω with sg := g } := fun u x c =>
    (nw u x c).elim (fun c => ⟨_, (I.fixed c).symm⟩) (⟨_, ·.2⟩)
  refine (DenS.each (Q := fun u b => b.1 = u ∧ ∀ x, h0.plans.lookup u = some x → b.2 = (x.ev ω).t) _ (List.forall_mem_map.2 fun y m => ?_)).bind fun ms hm => ?_
  · obtain ⟨p, f, -⟩ := hp y m
    obtain ⟨b, c, e0, g, k⟩ := J.live _ _ f
    obtain ⟨x, k1, k2⟩ := Option.map_eq_some_iff.1 ((look_map ..).symm.trans k)
    obtain ⟨_, k3⟩ := l0 _ _ k1; rw [k2] at k3; subst k3
    exact (den_cell f k1 ((J.pend _ _ b).2.2 _ g).1 c).imp fun _ d => d ▸ ⟨rfl, fun _ c => by cases k1.symm.trans c; rfl⟩
  replace J : RI K (C.pays ++ C.news q) fs C.L ld τ Q (h0.seal ms) { a with sg := a.sg ++ ms } V := J.plans fun u => by
    erw [seal_look, look_map]; cases c : h0.plans.lookup u; rfl
    refine congrArg some ((nw u _ c).elim (fun c => by rw [← I.fixed c]; rfl) fun ⟨m, d⟩ => ?_)
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨b, g, g', -⟩ := (f2_get hm).1 (List.mem_iff_getElem?.1 (mem_news m').1).choose_spec
    obtain ⟨τ, f⟩ := look_some (List.mem_map.2 ⟨b, List.mem_of_getElem? g, g'⟩)
    obtain ⟨_, -, rfl, k⟩ := (f2_get hm).2 (List.mem_iff_getElem?.1 (look_mem f)).choose_spec
    rw [f, show τ = _ from k _ c, d]; rfl
  replace e : (h0.seal ms).pend = h.pend := e
  generalize h0.seal ms = h' at *
  clear I
  generalize ({ a with sg := a.sg ++ ms } : Aux) = a at *
  unfold restT
  have lv : ∀ u ∈ (C.vers false q).map (·.u), ∃ p e0, (C.add P.E q).pays.lookup u = some p ∧ K.pays.lookup u = some (p s) ∧
      (p false).common = (p s).common ∧ h.pend.lookup u = some e0 ∧ h'.plans.lookup u = some (e0.live ω) ∧
      Srv P ω V.adr (p s) e0 := List.forall_mem_map.2 fun y m => by
    obtain ⟨p, f, -⟩ := hp y m
    obtain ⟨b, c, e0, g, k⟩ := J.live _ _ f
    exact ⟨p, e0, f, b, c, e ▸ g, k, ((J.pend _ _ b).2.2 _ g).1⟩
  refine (DenS.each (Q := fun y b => b = bare (F y)) _ fun y m => ?_).bind fun ys hy => (DenS.need _).bind fun _ hk =>
    (DenS.each (Q := fun u b => List.Perm b.1 (oU ω K h.pend u) ∧
      (∀ x ∈ b.2.1, ∃ e, h'.pend.lookup x.1 = some e ∧ ∀ y ℓ, x.2 ∈ vals [bodyR ω (e.ev ω) y ℓ]) ∧ b.2.2.2.1 = u ∧
      ∃ e, h'.pend.lookup b.2.2.2.1 = some e ∧ b.2.2.2.2 = (e.ev ω).cells (Ho ω)) _ fun u m => ?_).bind fun os ho => .of (.pure rfl) ?_
  · obtain ⟨p, e0, b, -, c, d, f, v⟩ := lv _ (hv y m).1
    simp only [F, fU, d, Option.elim]; exact den_show b f v c (by
      obtain ⟨x, j, rfl, -⟩ := (hv y m).2.2; exact J.fee (J.u1 x j).1 (e ▸ d))
  · obtain ⟨p, e0, b, k, -, d, f, v⟩ := lv _ m
    simp only [oU, k, d, Option.toList_some, List.flatMap_singleton]
    exact (den_open b f v).imp fun _ => .imp_right (.imp (fun g x m => ⟨e0, (g x m).1 ▸ e ▸ d, (g x m).2⟩)
      fun g => g ▸ ⟨rfl, e0, e ▸ d, rfl⟩)
  cases f2_eq hy
  have fo := fun b (m : b ∈ os) => (f2_get ho).2 (List.mem_iff_getElem?.1 m).choose_spec
  have me := List.forall_mem_append.2 ⟨J.ti.me, List.forall_mem_map.2 fun b m => (fo b m).elim fun _ g => g.2.2.2.2⟩
  have fy : ∀ y ∈ vs, ∃ e0, h.pend.lookup y.u = some e0 ∧ h'.plans.lookup y.u = some (e0.live ω) ∧
      F y = bodyR ω (e0.ev ω) y (ℓ y.e) := fun y m =>
    let ⟨_, e0, _, _, _, d, f, _⟩ := lv _ (hv y m).1; ⟨e0, d, f, by simp only [F, fU, d]; rfl⟩
  have fl : (vs.zip (vs.map (bare <| F ·))).map (fill (a.me ++ os.map (·.2.2.2))) = vs.map F := by
    rw [zip_map, List.map_map]; refine List.map_congr_left fun y m => ?_
    obtain ⟨i, g⟩ := List.mem_iff_getElem?.1 (hv y m).1
    obtain ⟨b, g, -, -, g', -⟩ := (f2_get ho).1 g
    obtain ⟨x, c⟩ := look_some (l := a.me ++ os.map (·.2.2.2)) (List.mem_map.2
      ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? g)), g'⟩)
    obtain ⟨e0, d, -, f⟩ := fy y m; obtain ⟨_, d', rfl⟩ := me _ (look_mem c); cases d.symm.trans (e ▸ d')
    simp only [Function.comp, fill, c, f]; rfl
  have ky : ∀ c, c ∈ T.map (·.1) ↔ c ∈ (((vs.map F).flatMap (·.sg.memo)).map (·, (none : Option (List Nat)))).map (·.1) := fun c => by
    simp only [List.map_map, Function.comp_def, List.map_id', List.flatMap_map, List.mem_flatMap, List.mem_map, hT]
    refine ⟨fun ⟨z, ⟨y, m, _, d, g⟩, r⟩ => ⟨y, m, ?_⟩, fun ⟨y, m, g⟩ => ?_⟩ <;> obtain ⟨e0, d', -, f⟩ := fy y m
    · cases d.symm.trans d'; rw [f]; exact mem_lay.2 (List.mem_map.2 ⟨z, g, r⟩)
    · rw [f] at g; exact (List.mem_map.1 (mem_lay.1 g)).imp fun _ g => ⟨⟨y, m, e0, d', g.1⟩, g.2⟩
  simp only [fold_eq, fl]
  refine ⟨congrArg (Ans.sent _ _ · _) (Quot.sound (f2_perm (ho.imp fun _ _ => And.left))), ⟨J.wal, J.w1, J.w2,
    by rw [J.box], took_app J.took, J.nts, J.adr, J.adr0, J.nd, J.pend, J.live, J.live0, J.u1, J.u2, J.u3,
    List.forall_mem_append.2 ⟨fun r m => (J.a1 r m).imp_left (List.mem_append_left _), ?_⟩,
    List.forall_mem_append.2 ⟨fun y m => (J.a2 y m).imp (fun ⟨Y, b⟩ => ⟨Y, List.mem_append_left _ b⟩)
      fun ⟨x, b, c, d⟩ => ⟨x, b, c, List.mem_append_left _ d⟩, fun y m =>
      ⟨⟨_, List.mem_append_right _ (by rw [zip_map]; exact List.mem_map_of_mem m)⟩,
        let ⟨x, b, c, d⟩ := (hv y m).2.2; ⟨x, b, c, List.mem_append_right _ d⟩⟩⟩, J.gvn, J.q,
    List.forall_mem_append.2 ⟨J.ow, fun x m => ?_⟩, J.ti.app rfl (List.subset_append_left ..) (fun c n => ?_) (fun c n => ?_)
      (fun r m => (List.mem_append.1 m).imp_right fun m x g => ?_) me⟩, hk⟩
  · rw [zip_map]
    exact List.forall_mem_map.2 fun y m => ⟨List.mem_append_right _ m, let ⟨e0, d, _, f⟩ := fy y m; ⟨e0, _, e ▸ d, f, (hv y m).2.1⟩⟩
  · obtain ⟨b, m, c⟩ := List.mem_flatMap.1 m
    obtain ⟨u, -, g⟩ := fo b m; exact g.2.1 x c
  · cases g : List.lookup c (List.map _ _); exact look_none.2 (mt (ky c).1 (look_none.1 g))
    obtain ⟨_, -, ⟨⟩⟩ := List.mem_map.1 (look_mem g); exact absurd g n
  · obtain ⟨z, g⟩ := look_some ((ky c).2 (List.mem_map.2 ⟨_, look_mem n, rfl⟩))
    obtain ⟨y, m, _, d, f⟩ := (hT _).1 (look_mem g)
    obtain ⟨e0, d', pl, -⟩ := fy y m; cases d.symm.trans d'
    obtain ⟨k, mk, f⟩ := List.mem_map.1 f
    exact ⟨(y.u, _, k), List.mem_flatMap.2 ⟨(y, F y), List.mem_append_right _ (zip_map F vs ▸ List.mem_map_of_mem m),
      List.mem_flatMap.2 ⟨_, Option.mem_toList.2 pl, List.mem_map_of_mem mk⟩⟩, z, f, g⟩
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, (List.of_mem_zip m).2, g⟩), rfl⟩
variable (P ω s F C σ) in
def Done (q : Query G) (r : Ans G × Hon U × Aux) : Prop := (answer P.E SC ω s C σ q).1 = r.1 ∧
  RC P ω s (nextF P F C q r.1) (C.after P.E q r.1) r.2.1 r.2.2 (view (answer P.E SC ω s C σ q).2)
local notation "RS" q:max => DenS ω t (stepT P s t F C h a q) (Done P ω s F C σ q)
theorem ver_common {i : Bool → Ins G} (c : (i false).common = (i true).common) (d) : (i false).ver τ = (i d).ver τ := by
  cases d; rfl
  cases a : i false <;> cases b : i true <;> simp_all [Ins.common, Ins.ver]
theorem den_addr (w) : DenS ω t (execT P s t C h (.addr w)) fun h' => h' = h ∧
    ∀ k ∈ List.range ((adrs (C.K s) w).length + 1), pkv ω w k ≠ pkv ω w ((adrs (C.K s) w).length + 1) := by
  refine (DenS.needAll (fun k => !decide (pkv ω w k = pkv ω w ((adrs (C.K s) w).length + 1))) fun k _ => ?_).bind
    fun _ g => .of (.pure rfl) ⟨rfl, fun k m => by simpa using g k m⟩
  exact (Den.eqT _ _).bind (.pure rfl)
theorem run_addr (I : RC P ω s F C h a (view σ)) (w) :
    (σ.run SC ω C [w] (SC).addr).1 = some (adv ω w ((adrs (C.K s) w).length + 1)) ∧ view (σ.run SC ω C [w] (SC).addr).2 =
      { view σ with cur := fun w' => ([(w, { (view σ).cur w with n := ((view σ).cur w).n + 1 })].lookup w').getD ((view σ).cur w') } :=
  run_eq (l := [_]) (by simp only [scheme, List.map_cons, List.head?_cons, Option.map_some, View.held]; rw [(I.wal w).1, ← (I.wal w).2]; rfl)
theorem exec_ask (I : RC P ω s F C h a (view σ)) {lo hi x} (ok : (C.K s).ok P.M C.L.length (.ask lo hi x)) :
    ∃ y q, h.key x = some y ∧ q = (List.range' lo (hi - lo)).map (fun f => (f, Ho ω .nf [y.mkv ω, f])) ∧
      (C.K s).who (.ask lo hi x) = [y.a] ∧ (σ.exec SC ω s C (.ask lo hi x)).1 = some ⟨[q], none⟩ ∧
      view (σ.exec SC ω s C (.ask lo hi x)).2 = { view σ with cur := fun w =>
        ([(y.a, { (view σ).cur y.a with reqs := ((view σ).cur y.a).reqs ++ [(C.t, q)] })].lookup w).getD ((view σ).cur w) } := by
  have ok := (of_decide_eq_true ok).2
  cases x with
  | out => exact absurd rfl ok
  | decoy w d =>
    exact ⟨_, _, rfl, rfl, rfl, run_eq (l := [_]) (by
      simp only [scheme, Book.who, List.map_cons, List.head?_cons, Option.elim, View.held, (I.wal w).1]; rfl)⟩
  | note x =>
    cases c : (C.K s).notes.lookup x with
    | none => simp [Book.who, Book.owners, c] at ok
    | some z =>
      obtain ⟨y, b, e, -, gd, k⟩ := I.look c
      refine ⟨y, _, b, rfl, ?_⟩
      obtain ⟨o, g1, g2⟩ := I.tlook b
      simp only [Priv.exec, Priv.alg, show σ.took.lookup x = _ from g1, Option.map_some, Option.elim, Book.who,
        Book.owners, List.filterMap_cons, c, ← e, List.filterMap_nil, true_and]
      exact run_eq (l := [_]) (by
        simp only [scheme, List.map_cons, List.head?_cons, Option.elim, View.held, (I.wal _).1, Sum.elim_inl, I.idx k,
          show note (Ho ω) σ.box.2 _ = _ from g2, Option.getD_some, ← gd.id]; rfl)
theorem RInv.ask {sn ρ} (I : RI K ps fs L ld τ (sn, ρ) h a V) (w q) (c : Bool) :
    RI K ps fs L ld τ (sn ++ cond c [(ρ, [w])] [], ρ + 1) h { a with asked := a.asked ++ cond c [(ρ, q)] [] }
      { V with cur := fun w' => ([(w, { V.cur w with reqs := (V.cur w).reqs ++ [(ρ, q)] })].lookup w').getD (V.cur w') } := by
  generalize hc : (fun w' => _ : Fin U → Wal U) = cur
  have e : ∀ w', cur w' = { V.cur w' with reqs := (V.cur w').reqs ++ if w' = w then [(ρ, q)] else [] } := fun w' => by
    rw [← hc]; split
    · simp [*]
    · simp only []; rw [look_none.2 (by simpa)]; simp
  refine ⟨by simpa only [e] using I.wal, by simpa only [e] using I.w1, by simpa only [e] using I.w2, I.box, I.took, I.nts,
    I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, I.u2, I.u3, I.a1, I.a2, I.gvn, I.q.next (fun x b => ?_) (fun ws b => ?_), I.ow,
    I.ti.1, I.ti.2, I.ti.3, I.ti.4⟩
  · refine ⟨by cases c; exacts [by simp, look_ne b], by cases c; exacts [by simp, look_ne b], fun w' => ?_⟩
    simp only [e]; split; exacts [look_ne b, by simp]
  · have := I.q.1 ρ le_rfl
    cases c
    · rw [cond_false, List.append_nil, this.1] at b; cases b
    · cases b.symm.trans (look_new this.1)
      simp only [List.head?_cons, Option.bind_some, e, if_true, cond_true, look_new this.2.1, look_new (this.2.2 w)]
theorem add_nil {q} (e : C.vers false q = []) : (C.add P.E q).pays = C.pays ∧ (C.add P.E q).forms = C.forms ∧ F ++ shown P C q = F := by
  simp only [Pub.add, Pub.news, shown, e]; exact ⟨by simp, by split <;> simp, by split <;> simp⟩
theorem seen_ver {i β y} (hp : C.P P.E (.seen i β)) (e0 : C.vers false (.seen i β) = [y])
    (ea : answer P.E SC ω s C σ (.seen i β) = (σ.exec SC ω s C (i s)).2.show SC (C.pre s (.seen i β)) (some y)
      ((σ.exec SC ω s C (i s)).1.map (·, false))) (r : Ran P ω s F C σ a (i s) y h) :
    DenS ω t (revealT P s t C (.seen i β) (fun _ => y.r) ((C.vers false (.seen i β)).map (form P))
      (·.head?.map .inl) [] (fun _ => true) h a) (Done P ω s F C σ (.seen i β)) := by
  obtain ⟨r1, r2, I, r4⟩ := r
  cases c : h.pend.lookup y.u with
  | none =>
    rw [reveal_no I rfl hp (e0 ▸ .head _) c]
    simp only [c, Option.map_none] at r1
    exact .of (.pure rfl) ⟨by rw [ea, r1]; rfl, by rw [ea, r1]; exact (r4 c).tock⟩
  | some e =>
    simp only [c, Option.map_some, Option.toList_some, List.map_singleton] at r1 I
    refine (reveal_yes I [y.form P.E] rfl hp (by simp only [e0, List.forall_mem_singleton, c]; rfl) (by
      simp only [e0, List.map_singleton, List.forall_mem_singleton]
      exact ⟨.head _, rfl, _, List.mem_append_right _ (.head _), rfl, .head _⟩)
      (T := (e.ev ω).tab (Ho ω)) (by simp [e0, form, c])).imp ?_
    rintro ⟨_, r⟩ ⟨rfl, J, -⟩
    have c' : h.pend.lookup (form P y).u = some e := c
    simp only [e0, List.map_singleton, fU, c', Option.elim, List.flatMap_singleton, List.nil_append] at J ⊢
    refine ⟨by rw [ea, r1]; simp only [Priv.show, Option.map_some, opened, oU, c, List.flatMap_singleton,
      Option.toList_some, List.zip_cons_cons, List.zip_nil_right]; rfl, ?_⟩
    rw [ea, r1]
    simp only [RC, nextF, Pub.after, Pub.book, Pub.add, shown, e0, Priv.show, Option.map_some, r2]
    exact J.tock
theorem rstep_seen (I : RC P ω s F C h a (view σ)) {i β}
    (al : C.allows P.E P.M (X P) (.seen i β)) : RS (.seen i β) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at al
  have li := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 al.1.1).1).2).1).1 s
  have lc := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 al.1.1).1).2).1).2 s
  obtain ⟨⟨rm, hp⟩, ok, -⟩ := al
  replace rm := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 rm).1).1).1 s
  have e0 : C.vers false (.seen i β) = ((i s).ver C.t).toList :=
    congrArg Option.toList (ver_common (of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2) s)
  have ok := ok s
  simp only [stepT]
  cases hi : i s <;> rw [hi] at ok li lc e0 rm
  · rename_i w
    refine (den_addr w).bind ?_
    rintro _ ⟨rfl, g⟩
    obtain ⟨e1, e2⟩ := run_addr I w
    refine .den (.shw _) (.den (.shw _) (.of (.pure rfl) ⟨by simp only [answer, hi, Prod.map, e1]; rfl, ?_⟩))
    simp only [answer, hi, Prod.map, id, e2, RC, nextF, Pub.after, Pub.book, pk_ev]
    exact (I.addAdr g (fun _ _ => id) (fun _ => rfl) fun _ _ => id).tock
  · rename_i w
    obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [w]) (m := (SC).wake) rfl
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp only [answer, hi]; rfl, ?_⟩)
    have : view (answer P.E SC ω s C σ (.seen i β)).2 = view σ := by
      simp only [answer, hi]; refine Eq.trans ?_ e2; simp [Priv.show, Priv.exec, Priv.alg, e1, Book.who, view]
    simp only [this, RC, nextF, Pub.after, Pub.book, add_nil (P := P) (F := F) e0, Pub.pre, hi]; exact I.tock
  · refine (exec_pay I ok lc rm).bind fun _ r => ?_
    have := seen_ver (t := t) hp e0 (by simp only [answer, hi]; rfl) (hi ▸ r)
    exact this
  · refine (exec_redo I ok li lc).bind fun _ r => ?_
    have := seen_ver (t := t) hp e0 (by simp only [answer, hi]; rfl) (hi ▸ r)
    exact this
  · obtain ⟨y, _, b, rfl, wh, e1, e2⟩ := exec_ask I ok
    refine .den (.pure rfl) (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.of (.pure rfl)
      ⟨by simp only [answer, hi, e1, zip_map, nf_ev]; rfl, ?_⟩)))
    have : view (answer P.E SC ω s C σ (.seen i β)).2 = view (σ.exec SC ω s C (i s)).2 := by
      simp only [answer, hi]; simp [Priv.show, e1, view]
    simp only [this, e2, RC, nextF, Pub.after, Pub.book, add_nil (P := P) (F := F) e0, Pub.pre, hi, wh, zip_map, nf_ev]
    exact (I.ask _ _ true).tick (by exact List.append_nil _) (by rfl) (by exact List.append_nil _)
      (by exact List.append_nil _) (Nat.le_succ _)
theorem serve_ro (ws) : ∀ (l : List (List (Nat × Nat))) (σ : Priv G), view (l.foldl (fun σ z =>
    let a := σ.run SC ω C [] ((SC).serve z); a.1.elim a.2 fun y => (a.2.run SC ω C ws ((SC).hear C.t y)).2) σ) = view σ
  | [], _ => rfl
  | z :: l, σ => (serve_ro ws l _).trans ((run_ro rfl).2.trans (run_ro (ws := []) (m := (SC).serve z) rfl).2)
theorem unseen_ver {i y} (ea : answer P.E SC ω s C σ (.unseen s i) = (.sent ((σ.exec SC ω s C i).1.elim [] (·.reqs)) none 0 false,
      { (σ.exec SC ω s C i).2 with ups := σ.ups ++ ((σ.exec SC ω s C i).1.bind (·.made)).toList.map (y, ·) }))
    (r : Ran P ω s F C σ a i y h) : Done P ω s F C σ (.unseen s i) (.sent [] none 0 false, h, a) := by
  obtain ⟨r1, -, I, -⟩ := r
  simp only [Done, ea, r1, RC, nextF, Pub.after, Pub.book, Function.update_self]
  cases c : h.pend.lookup y.u <;> rw [c] at I <;> exact ⟨rfl, I.tock⟩
theorem rstep_unseen (I : RC P ω s F C h a (view σ)) {d i}
    (al : C.allows P.E P.M (X P) (.unseen d i)) : RS (.unseen d i) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨li, lc⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 al.1.1).1).2).1
  obtain ⟨⟨rm, -⟩, ok⟩ := al
  replace rm := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 rm).1).1).1
  simp only [stepT]
  split
  swap
  · rename_i c
    refine .den (.pure rfl) (.of (.pure rfl) ?_)
    simp only [Done, answer, ne_eq, c, not_false_eq_true, if_true, RC, nextF, Pub.after, Pub.book, Function.update_of_ne (Ne.symm c)]
    exact ⟨trivial, I.tock⟩
  subst d
  cases i with
  | addr w =>
    refine (den_addr w).bind ?_
    rintro _ ⟨rfl, g⟩
    obtain ⟨e1, e2⟩ := run_addr I w
    refine .of (.pure rfl) ⟨by simp [answer], ?_⟩
    have : view (answer P.E SC ω s C σ (.unseen s (.addr w))).2 = { view (σ.run SC ω C [w] (SC).addr).2 with
        adr := σ.adr ++ [(C.t, adv ω w ((adrs (C.K s) w).length + 1))] } := by simp [answer, e1, view]
    simp only [this, e2, RC, nextF, Pub.after, Pub.book, Function.update_self]
    exact (I.addAdr g (fun r x => by cases r; exacts [id, look_app]) (fun c => look_new (I.adr0 _ c))
      fun x c b => (look_ne fun e => c (congrArg _ e)).trans b).tock
  | pay =>
    exact (exec_pay I ok lc rm).bind fun _ r =>
      .of (.pure rfl) (unseen_ver (by simp [answer, Ins.ver]) r)
  | redo =>
    exact (exec_redo I ok li lc).bind fun _ r =>
      .of (.pure rfl) (unseen_ver (by simp [answer, Ins.ver]) r)
  | wake w =>
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp [answer, Ins.ver], ?_⟩)
    simp only [answer, ne_eq, not_true_eq_false, if_false, Ins.ver, serve_ro, RC, nextF, Pub.after, Pub.book, Function.update_self]
    erw [(run_ro (ws := [w]) (m := (SC).wake) rfl).2]
    exact I.tock
  | ask =>
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp [answer, Ins.ver], ?_⟩)
    simp only [answer, ne_eq, not_true_eq_false, if_false, Ins.ver, serve_ro, RC, nextF, Pub.after, Pub.book, Function.update_self]
    obtain ⟨y, q, -, -, -, -, e⟩ := exec_ask I ok
    erw [serve_ro, e]
    have := I.ask y.a q false
    simp only [cond_false, List.append_nil] at this
    exact this.tick (by exact List.append_nil _) (by rfl) (by exact List.append_nil _) (by exact List.append_nil _)
      (Nat.le_succ _)
theorem rstep_hear (I : RC P ω s F C h a (view σ)) {x ws} (b : (C.K s).seen.lookup x = some ws) (y) : RS (.hear x y) := by
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := ((C.K s).seen.lookup x).getD [])
    (m := (SC).hear x y) rfl
  refine .of (.pure rfl) ⟨by simp [answer, b, Priv.run, scheme, Priv.show, opened, ← I.q.2 x ws b, Option.bind_map, view, Function.comp_def], ?_⟩
  have : view (answer P.E SC ω s C σ (.hear x y)).2 = view σ := by
    refine Eq.trans ?_ e2; simp [answer, Priv.show, e1, view]
  rw [this]; exact I.tock
theorem mapM_none {α β} {f : α → Option β} {x} : ∀ {l : List α}, x ∈ l → f x = none → l.mapM f = none
  | y :: l, m, e => by
    rcases List.mem_cons.1 m with rfl | m
    · simp [List.mapM_cons, e]
    · simp [List.mapM_cons, mapM_none m e]
theorem sum_perm {α β γ} (f : α → γ) (g : β → γ) : ∀ l : List (α ⊕ β),
    (l.map (·.elim f g)).Perm ((l.filterMap (·.getLeft?)).map f ++ (l.filterMap (·.getRight?)).map g)
  | [] => .nil
  | .inl _ :: l => (sum_perm f g l).cons _
  | .inr _ :: l => ((sum_perm f g l).cons _).trans List.perm_middle.symm
theorem find_all {vs : List Ver} : ∀ x : List (Body ⊕ Nat), (∀ z ∈ x.filterMap (·.getRight?), ∃ w,
      vs.find? (·.s = z) = some w.1 ∧ σ.ups.find? (·.1.s = z) = some w) → ∃ l, x.mapM σ.find = some l ∧
    l.filterMap (·.getLeft?) = x.filterMap (·.getLeft?) ∧ l.filterMap (·.getRight?) ⊆ σ.ups ∧
    (l.filterMap (·.getRight?)).map (·.1) = x.filterMap fun z => z.getRight?.bind fun s => vs.find? (·.s = s)
  | [], _ => ⟨[], rfl, rfl, nofun, rfl⟩
  | .inl y :: x, g => by
    obtain ⟨l, a, b, c, d⟩ := find_all x g
    exact ⟨.inl y :: l, by simp [List.mapM_cons, a, Priv.find], congrArg (y :: ·) b, c, d⟩
  | .inr z :: x, g => by
    obtain ⟨l, a, b, c, d⟩ := find_all x fun z m => g z (.tail _ m)
    obtain ⟨w, e1, e2⟩ := g z (.head _)
    exact ⟨.inr w :: l, by simp only [List.mapM_cons, a, Priv.find, Sum.elim_inr, e2]; rfl, b,
      List.cons_subset.2 ⟨List.mem_of_find?_eq_some e2, c⟩, by simp only [List.filterMap_cons, Sum.getRight?_inr, Option.bind_some, e1, ← d]; rfl⟩
theorem rstep_build (hE : 0 < P.E) (I : RC P ω s F C h a (view σ)) {k x β}
    (al : C.allows P.E P.M (X P) (.build k x β)) : RS (.build k x β) := by
  have po := perm_of al
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨-, hp⟩, bk, -⟩ := al
  obtain ⟨p1, p2⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2
  replace p1 : ((x false).filterMap (·.getLeft?)).Perm ((x s).filterMap (·.getLeft?)) := by cases s; exacts [.refl _, p1]
  have pf : k ≠ .none → ((C.vers false (.build k x β)).map (form P)).Perm ((C.vers s (.build k x β)).map (form P)) :=
    fun c => by cases s; exacts [.refl _, po c]
  have pg : k ≠ .none → ((C.vers s (.build k x β)).map (·.form P.E)).Perm ((C.vers false (.build k x β)).map (·.form P.E)) :=
    fun c => by rw [if_neg c] at p2; cases s; exacts [.refl _, p2.symm]
  clear po
  have pu : ((C.vers false (.build k x β)).map (·.u)).Perm ((C.vers s (.build k x β)).map (·.u)) := by
    by_cases c : k = .none
    · rw [if_pos c] at p2; cases s; exacts [.refl _, p2]
    · simpa [Function.comp_def, form] using (pf c).map (·.u)
  have same : ∀ z y w, (C.K s).vers.find? (·.s = z) = some y → σ.ups.find? (·.1.s = z) = some w → w.1 = y := fun z y w e1 e2 =>
    I.u3 _ (I.u1 w (List.mem_of_find?_eq_some e2)).1 _ (List.mem_of_find?_eq_some e1) (by
      have := List.find?_some e1; have := List.find?_some e2; simp_all)
  by_cases n : ∀ y ∈ C.vers false (.build k x β), (h.pend.lookup y.u).isSome
  swap
  · simp only [not_forall, Option.not_isSome_iff_eq_none] at n
    obtain ⟨y, m, n⟩ := n
    simp only [stepT, reveal_no I rfl hp m n, ite_self]
    obtain ⟨y', m', e⟩ := List.mem_map.1 (pu.subset (List.mem_map_of_mem m))
    obtain ⟨z, mz, b⟩ := List.mem_filterMap.1 m'
    have : (x s).mapM σ.find = none := mapM_none mz (by
      cases z; cases b
      rename_i z
      cases c : σ.ups.find? (·.1.s = z) with
      | none => simp only [Priv.find, Sum.elim_inr, c]; rfl
      | some w =>
        obtain ⟨-, _, d, -⟩ := I.u1 w (List.mem_of_find?_eq_some c)
        rw [same z y' w b c, e, n] at d; cases d)
    exact .of (.pure rfl) ⟨by simp only [answer, this]; rfl, by
      simp only [answer, this]; exact I.tock⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := find_all (σ := σ) (vs := (C.K s).vers) (x s) fun z m => by
    obtain ⟨y, b⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ y ∈ (C.K s).vers, decide (y.s = z) by
      simpa using bk s z m))
    obtain ⟨z', mz, e⟩ := List.mem_filterMap.1 m
    obtain ⟨y0, m0, e0⟩ := List.mem_map.1 (pu.symm.subset (List.mem_map_of_mem (List.mem_filterMap.2 ⟨z', mz, by rw [e]; exact b⟩)))
    obtain ⟨mm, c⟩ := (I.u2 y (List.mem_of_find?_eq_some b)).2.2 (e0 ▸ n y0 m0)
    obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ w ∈ σ.ups, decide (w.1.s = z) from
      ⟨_, c, by have := List.find?_some b; exact this⟩))
    exact ⟨w, same z y w b d ▸ b, d⟩
  replace l4 : _ = C.vers s (.build k x β) := l4
  have op : (opened (C.K s) (l.filterMap (·.getRight?))).Perm
      (((C.vers false (.build k x β)).map (·.u)).flatMap (oU ω (C.K s) h.pend)) := by
    refine (List.Perm.of_eq ?_).trans (pu.symm.flatMap_right _)
    rw [← l4, List.map_map, List.flatMap_map]
    refine List.flatMap_congr fun w m => ?_
    obtain ⟨-, e, b, c⟩ := I.u1 w (l3 m)
    simp only [oU, Function.comp, b, c, Option.toList_some, List.flatMap_singleton]; rfl
  simp only [stepT]
  split
  · subst k
    refine (reveal_yes I [] rfl hp n (vs := []) nofun (T := []) (by simp)).imp ?_
    rintro ⟨_, r⟩ ⟨rfl, J, -⟩
    simp only [Done, answer, l1, Option.elim, if_true]
    exact ⟨congrArg (Ans.sent _ _ · _) (Quot.sound op), by
      simp only [List.map_nil, List.nil_append, List.flatMap_nil, Multiset.coe_nil, zero_add, List.append_nil (view σ).box.2] at J; exact J.tock⟩
  rename_i c
  generalize hx : (x false).filterMap (·.getLeft?) = xs at p1
  generalize hv : (C.vers false (.build k x β)).map (form P) = vs at pf
  generalize hF : fU ω h.pend (top P C.L) = F
  have fv : ∀ y ∈ vs, ∃ e, h.pend.lookup y.u = some e ∧ F y = bodyR ω (e.ev ω) y (top P C.L y.e) :=
    hv ▸ List.forall_mem_map.2 fun y m => by
      obtain ⟨e, b⟩ := Option.isSome_iff_exists.1 (n y m)
      exact ⟨e, b, by simp only [← hF, fU, show h.pend.lookup (form P y).u = _ from b]; rfl⟩
  have pm : ((l.map (·.map id (·.2.up))).map fun z => lift P C.L (z.elim id (·.1))).Perm (xs.map (lift P C.L) ++ vs.map F) := by
    refine ((List.Perm.of_eq ?_).trans (sum_perm _ (fun w => lift P C.L w.2.up.1) l)).trans (((l2 ▸ p1).symm.map _).append
      ((List.Perm.of_eq ?_).trans ((pf c).symm.map F)))
    · rw [List.map_map]; exact List.map_congr_left fun z _ => by cases z <;> rfl
    · rw [← l4, List.map_map, List.map_map]
      refine List.map_congr_left fun w m => ?_
      obtain ⟨-, e, b, c⟩ := I.u1 w (l3 m)
      simp only [← hF, fU, Function.comp, show h.pend.lookup (form P w.1).u = _ from b, c]; rfl
  have be : (SC).build k (l.map (·.map id (·.2.up))) ω C.t C.L [] σ.box = if (∀ Y ∈ xs, Verifies P C.L a.B Y) ∧
      (k = .merged → ∀ r ∈ xs.map (P.ix ·.r) ++ vs.map (·.e), ∀ r' ∈ xs.map (P.ix ·.r) ++ vs.map (·.e),
        top P C.L r = top P C.L r') ∧ (vals (xs ++ vs.map F)).length ≤ P.cap ∧ (marks (xs ++ vs.map F)).Nodup ∧
      ((xs ++ vs.map F).map cf).Nodup then (some (Multiset.ofList (xs.map (lift P C.L) ++ vs.map F)), [],
      ((xs.map (lift P C.L) ++ vs.map F).map (wd P) : List Obj) + σ.box.1,
      σ.box.2 ++ ((l.map (·.map id (·.2.up))).filterMap (·.getRight?)).flatMap (·.2)) else (none, [], σ.box) := by
    simp only [scheme, Multiset.coe_eq_coe.2 pm, Multiset.coe_eq_coe.2 (pm.map (wd P)), pm.mem_iff]
    refine if_congr (and_congr ?_ (and_congr (imp_congr_right fun _ => ?_) (and_congr ?_ (and_congr ?_ ?_)))) rfl rfl
    · rw [show (l.map _).filterMap _ = l.filterMap (·.getLeft?) from
        List.filterMap_map.trans (List.filterMap_congr fun z _ => by cases z <;> rfl), l2, show σ.box.1 = a.B from I.box]
      simp only [p1.mem_iff]
    · have : (xs.map (lift P C.L) ++ vs.map F).map (·.r) = (xs.map (P.ix ·.r) ++ vs.map (·.e)).map (top P C.L) := by
        simp only [List.map_append, List.map_map]
        exact congrArg _ (List.map_congr_left fun y m => by obtain ⟨e, -, g⟩ := fv y m; simp only [Function.comp, g]; rfl)
      have := congrArg (fun l => ∀ r ∈ l, ∀ r' ∈ l, r = r') this
      simpa only [List.forall_mem_map, eq_iff_iff] using this
    · rw [vals, (pm.flatMap_right _).length_eq, vals, List.flatMap_append, List.flatMap_append, List.flatMap_map]; rfl
    · rw [marks, (pm.flatMap_right _).nodup_iff, marks, List.flatMap_append, List.flatMap_append, List.flatMap_map]; rfl
    · rw [(pm.map _).nodup_iff, List.map_append, List.map_append, List.map_map]; rfl
  have cp : (vals (xs ++ vs.map F)).length = (vals xs).length + (vs.map fun y => ((add P C (.build k x β)).pays.lookup y.u).elim 0
      fun p => 2 * (p false).slots.length + 3).sum := by
    rw [vals, List.flatMap_append, List.length_append, List.flatMap_map, List.length_flatMap (l := vs)]
    refine congrArg (fun l : List Nat => _ + l.sum) (List.map_congr_left fun y m => ?_)
    obtain ⟨e, d, g⟩ := fv y m
    obtain ⟨z, b, rfl⟩ := List.mem_map.1 (hv ▸ m)
    obtain ⟨p, f, c⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1 z b
    have := ((I.pend _ _ (I.add_look rfl f)).2.2 e d).1.len
    rw [show (p s).slots.length = (p false).slots.length by cases s; exacts [rfl, (Prod.mk.inj c).1.symm]] at this
    simp [g, bodyR, body, (ord_perm _ _).length_eq, mul_add, this, show List.lookup (form P z).u (add P C _).pays = _ from f, List.length_flatMap, Function.comp_def, mul_comm]
  split
  · rename_i bd
    refine (reveal_yes I ((C.vers false (.build k x β)).map (·.form P.E)) rfl hp n (fun y m => ⟨?_, top_ep hE .., ?_⟩)
      (T := ((l.map (·.map id (·.2.up))).filterMap (·.getRight?)).flatMap (·.2)) fun z => ?_).imp ?_
    · obtain ⟨z, b, rfl⟩ := List.mem_map.1 (hv ▸ m); exact List.mem_map_of_mem b
    · have := (pf c).subset m
      rw [← l4, List.map_map] at this
      obtain ⟨w, b, d⟩ := List.mem_map.1 this; exact ⟨w, l3 b, d, (pg c).subset (List.mem_map_of_mem (l4 ▸ List.mem_map_of_mem b))⟩
    · rw [show (l.map _).filterMap _ = (l.filterMap (·.getRight?)).map (·.2.up) from List.filterMap_map.trans
        ((List.filterMap_congr fun z _ => by cases z <;> rfl).trans List.map_filterMap.symm)]
      simp only [(pf c).mem_iff, ← l4, List.map_map, List.flatMap_map, List.mem_flatMap, List.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun w => and_congr_right fun m => ?_
      obtain ⟨-, e, b, c⟩ := I.u1 w (l3 m)
      rw [c]; exact ⟨fun g => ⟨e, b, g⟩, fun ⟨_, d, g⟩ => by cases b.symm.trans d; exact g⟩
    rintro ⟨_, r⟩ ⟨rfl, J, ok⟩
    rw [hF] at J ok ⊢
    rw [if_pos ⟨bd.1.1, bd.1.2.1, cp ▸ bd.1.2.2.1.2.2, by
      have := of_decide_eq_true ok; simp only [marks, List.flatMap_append, List.flatMap_map, List.map_append, List.map_map] at this ⊢; exact this⟩] at be
    obtain ⟨e1, e2⟩ := run_ro (P := P) (ws := []) be
    simp only [Done, answer, l1, Option.elim, if_neg c, Prod.map, e1, id, e2]
    refine ⟨congrArg (Ans.sent _ _ · _) (Quot.sound op), ?_⟩
    subst hv
    cases k; exact absurd rfl c
    all_goals exact J.tock
  rename_i bd
  rw [if_neg] at be
  · obtain ⟨e1, e2⟩ := run_ro (P := P) (ws := []) be
    refine .of (.pure rfl) ?_
    simp only [Done, answer, l1, Option.elim, if_neg c, Prod.map, e1, id, e2]
    exact ⟨trivial, I.tock⟩
  refine fun ⟨b1, b2, b0, b3, b4⟩ => bd ?_
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  have fe : ∀ y ∈ vs, ∀ {e}, h.pend.lookup y.u = some e → y.f = e.fm := fun y m e d => by
    have := (pf c).subset m
    rw [← l4, List.map_map] at this
    obtain ⟨w, b, rfl⟩ := List.mem_map.1 this; exact I.fee (I.u1 w (l3 b)).1 d
  have vl : ∀ {y : Frm} {p e}, (add P C (.build k x β)).pays.lookup y.u = some p → h.pend.lookup y.u = some e → ∀ (_ : y.f = e.fm) ℓ, _ :=
    fun {y p e} b d => I.words b (I.add_look rfl b) (by
      rcases look_cases b with g | ⟨-, g⟩
      · exact (I.live _ _ g).2.1
      · obtain ⟨z, m, e⟩ := List.mem_map.1 (mem_news (look_mem g)).1
        obtain ⟨p', f, g⟩ := hp z m
        cases b.symm.trans (show _ = _ from (show z.u = y.u from e) ▸ f); cases s; exacts [rfl, g]) d
  have pv : (marks (vs.map F)).Perm ((vs.flatMap (syms s (add P C (.build k x β)))).map (valR ω (C.K s) h)) := by
    rw [marks, List.flatMap_map, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun y m => ?_
    obtain ⟨e, d, g⟩ := fv y m
    obtain ⟨z, b, rfl⟩ := List.mem_map.1 (hv ▸ m)
    obtain ⟨p, f, -⟩ := hp z b
    rw [g]; exact vl f d (fe _ m d) _
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 (marks_app .. ▸ b3)
  obtain ⟨m1, m2, m3⟩ := List.nodup_append.1 (List.map_append ▸ b4)
  have cq : ∀ y ∈ vs, ∀ {z : Frm} {e ℓ}, h.pend.lookup z.u = some e → (y.u, y.f) = (z.u, z.f) → cf (F y) = cf (bodyR ω (e.ev ω) z ℓ) :=
    fun y m z e ℓ d' u => by
      obtain ⟨e', d, f⟩ := fv y m
      cases d.symm.trans ((Prod.mk.inj u).1 ▸ d'); rw [f]; exact Prod.ext rfl (Prod.mk.inj u).2
  rw [List.map_map, List.Nodup, List.pairwise_map] at m2
  refine ⟨⟨b1, b2, ⟨n1, ⟨m1, List.pairwise_map.2 (m2.imp_of_mem fun m m' g u => by
    obtain ⟨e, d, f⟩ := fv _ m'; exact g ((cq _ m d u).trans (congrArg cf f.symm))), fun r m u g => by
    obtain ⟨y, b, u⟩ := List.mem_map.1 u; obtain ⟨-, e', ℓ, d', f', -⟩ := I.a1 r m
    exact m3 _ g _ (List.mem_map_of_mem (List.mem_map_of_mem b)) (f' ▸ (cq y b d' u).symm)⟩, cp ▸ b0⟩, fun z m u g => ?_, fun r m u g => ?_⟩, (pv.nodup_iff.1 n2).of_map _, fun r m e y u g => ?_⟩
  · obtain ⟨y, b, u⟩ := List.mem_map.1 u
    obtain ⟨e, d, f⟩ := fv y b; obtain ⟨e', d', f'⟩ := I.ow z m
    cases d.symm.trans (u ▸ d')
    exact n3 _ g _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem b, List.mem_append_right _ (f ▸ f' _ _)⟩) rfl
  · obtain ⟨y, u, c⟩ := List.mem_map.1 u; simp only [ny, Frm.mk.injEq] at c
    obtain ⟨e, d, f⟩ := fv _ u; obtain ⟨-, e', ℓ, d', f', -⟩ := I.a1 r m
    cases d.symm.trans (c.1 ▸ d')
    refine n3 _ g _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem u, List.mem_append_right _ (.head _)⟩) ?_
    simp only [f, f', bodyR, body, Ent.word, change, c.2, fe _ u d, I.feeA m d']
  · obtain ⟨-, e', ℓ, d, f, -⟩ := I.a1 r m
    obtain ⟨Z, z, e0, e1, -, e2, -⟩ := of_decide_eq_true e
    obtain ⟨p, b, -⟩ := List.mem_flatMap.1 u
    have := (vl (Option.mem_toList.1 b) d (I.feeA m d) ℓ).symm.subset (List.mem_map_of_mem u)
    exact n3 _ (List.mem_flatMap.2 ⟨Z, z, marks_srt e0 e1 e2 (f ▸ this)⟩) _
      (pv.symm.subset (List.mem_map_of_mem g)) rfl
end PrivacyGame.PrimeChecked
