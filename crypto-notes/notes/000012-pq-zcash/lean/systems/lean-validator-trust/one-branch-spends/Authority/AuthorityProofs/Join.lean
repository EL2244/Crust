import Authority.AuthorityProofs.RerunFamilies
/-! The join. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
theorem aq_flds {aty x lk i} (w : Wf aty x) (k : lk.length = 32) : sl (aq aty x lk i) 32 32 = x.m ∧ sl (aq aty x lk i) 128 60 = sl x.as 0 60 := by
  have : ∀ i, ∃ t, ads x.as i = sl x.as 0 60 ++ t := fun i => by
    induction i with
    | zero => exact ⟨[], (List.append_nil _).symm⟩
    | succ i ih => obtain ⟨t, e⟩ := ih; exact ⟨_, by rw [ads, e, List.append_assoc, List.append_assoc]⟩
  obtain ⟨t, e⟩ := this i
  exact ⟨by simp only [aq, List.append_assoc]; exact sl_mid _ w.1 w.2.1, by rw [aq, e]; exact sl_mid _ (by simp [w.1, w.2.1, k]) (sl_len (by have := w.2.2.1; omega))⟩
namespace Play
variable {W : Warden} {U T N : ℕ} {P : Play W U} (R : PartsGlue W P.Γ.c P.Γ.files P.Γ.r) {ω : Tape T} {τ : Fin N → Tape T} {b : Bool}
/-- The port opens on a key, or a press on m gave it. -/
def Opens (P : Play W U) (ω : Tape T) (m pc : Str) : Prop := ∃ k : Str, k.length = 32 ∧ ((∃ z : Str, z.length = 32 ∧ pc = lk (W.hm P.files) k (vk z)) ∨
  ∃ n, ∃ u : Fin U, P.Marks ω n ∧ n.u = u ∧ n.m = m ∧ pc = lk (W.hm P.files) k (P.Y u))
theorem opens (F : P.Fair) (cl : CleanLinks P.Γ.A.ask (P.eff ω)) (nf : ¬ (ifA R T).Fail P.ask (clr true) ω τ) (nw : ¬ P.Wide (P.eff ω) τ true) {x a S pc}
    (kn : ∀ s, S s → P.Γ.Known (P.eff ω) s) (w : Wf R.aty x) (d : apx (P.Γ.G (P.eff ω) T) R.aty x = some a)
    (m : a.pub ∈ W.apps P.c P.files (P.Γ.G (P.eff ω) T) (P.out (.ofFn (P.eff ω))).1) (h : R.ap.Shows S x.as x.m x.g a.ac pc) : P.Opens (P.eff ω) x.m pc := by
  obtain ⟨β, ⟨-, b1, b2, b3, b4⟩, ⟨c1, c2⟩, ⟨rfl, c3⟩, -⟩ := h
  obtain ⟨-, rs, st⟩ := apx_spec d
  have tl : ∀ i < 3, (a.rd i).pt.drop 68 = sl x.as (60 * i) 60 := fun i l => aq_tail w l (st i l).choose_spec.1
  by_cases u : P.Unset (P.eff ω) a.pub
  · rw [(ac_cut d).1] at c1 c2
    rw [(ac_cut d).2] at b4 c2
    generalize e : apPlaces (acoin 2 (a.rd 2).ans) = pl at b4 c2
    have ix : ∀ p ∈ pl, pl.idxOf p < 37 ∧ pl.getD (pl.idxOf p) 0 = p := fun p v => have := List.idxOf_lt_length_of_mem v
      ⟨this.trans_eq (e ▸ (R.pl _).1), (List.getD_eq_getElem _ _ this).trans (List.getElem_idxOf this)⟩
    let γ : Body := ⟨[], β.rt, fun i => if i = 1 then β.m2 else β.m3, fun p => β.col (pl.idxOf p)⟩
    have sp : a.Sp (P.Γ.Known (P.eff ω)) γ := ⟨tl 0 (by decide) ▸ path_mono kn b1, fun i l => by
      rw [tl _ (by omega)]; interval_cases i; exacts [path_mono kn b2, path_mono kn b3], fun p v => by
      have := b4 _ (ix p (e ▸ v)).1
      simp only [(ix p (e ▸ v)).2] at this
      exact tl 0 (by decide) ▸ path_mono kn this⟩
    obtain ⟨s, h⟩ := asteps (R := R) ⟨u, m, fun i n v p y => by
      rw [Apx.pt_eq, G_eq] at v
      rw [Apx.dp_eq] at y
      rw [G_eq]
      by_cases l : i < 3
      · exact aearly cl.one.ord cl.ord (G_eq (P.eff ω) T ▸ st :) w i l p y n v
      · rw [Apx.rd, List.getD_eq_default _ _ (by rw [rs]; exact not_lt.1 l)] at y; exact (List.not_mem_nil y).elim,
      ⟨_, a.pt_eq 1 ▸ sp.2.1 0 (by decide)⟩, ⟨_, a.pt_eq 2 ▸ sp.2.1 1 (by decide)⟩, fun p v => ⟨_, a.pt_eq 0 ▸ sp.2.2 p ((ac_cut d).2 ▸ (v : p ∈ apPlaces (a.ac.drop 1232)))⟩⟩ w d
    obtain ⟨f, nb, big, -⟩ : (ifA R T).Known P.ask (clr true) ω τ (a, s) () γ := not_not.1 fun n => nf ⟨cl.one, fun j k l y => nw (y.mono fun s y =>
      .inr (.inl (y.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr ⟨true, le_rfl, j, k, P.reads_eq ω τ _ j ▸ l, (P.rerun_eq ..).symm⟩, ·⟩)))), (a, s), fun _ => γ, h,
      fun _ _ => ⟨sp, fun p v => by
        have v : p ∈ pl := e ▸ h.raw 2 ▸ v
        have := c2 _ (ix p v).1
        simp only [(ix p v).2] at this
        exact this⟩, (), mem_singleton_self _, n⟩
    obtain ⟨k, z, a1, a2, a3⟩ := (R.ap.know β.rt f (by omega)).run (fun i => γ.m (i + 1)) (fun i => (a.rd i).ans) (fun _ _ => trivial)
      (fun i l => h.raw ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => l.ne (congrArg Fin.val e)) c1 (big.trans_le (Law.P_mono _ fun _ y => y.2))
    exact ⟨k, a1, .inl ⟨z, a2, a3⟩⟩
  · simp only [Unset, not_forall] at u
    obtain ⟨j, l, v, -, y⟩ := u
    obtain ⟨n, mk, s, ds, e, -, e1, e2, e3, u, k, e4, e5, e6⟩ := F.set l y
    obtain ⟨i, li, z⟩ : ∃ i < 3, (a.rd i).pt = P.Γ.pt (P.eff ω) j := by
      rw [show a.pub.pts = (List.range 3).map fun i => (a.rd i).pt from congrArg (List.map Rnd.pt) rs] at v
      exact (List.mem_map.1 v).imp fun _ => .imp_left List.mem_range.1
    obtain rfl := gb_inj (G_eq (P.eff ω) T ▸ cl.one.inj T :) rQa_len (st i li).choose_spec.1 e z
    rw [(aq_flds w (lk_len _ _)).1] at e1
    rw [(aq_flds w (lk_len _ _)).2] at e2
    refine ⟨k, e5, .inr ⟨n, u, mk, e4, e1.symm, e6 ▸ congrArg (sl · 0 112) (path_uniq (S' := P.Named (P.eff ω)) (fun y => nw (y.mono fun s y =>
      y.elim (fun y => .inr (.inl ⟨_, .inl rfl, kn s y⟩)) .inl)) b1 ⟨n.c1, ⟨.inr ⟨n, mk, .inl rfl⟩, ?_, e2 ▸ List.take_prefix _ _⟩, .inr ⟨n, mk, .inr rfl⟩, ?_, (e3 : List.take _ _ = _) ▸ List.prefix_rfl⟩)⟩⟩
    exacts [by rw [show 60 * 0 = 0 from rfl, e2]; simp [H_len], by rw [show List.take _ _ = _ from e3, H_len]; decide]
/-- On one run and tape. -/
theorem point (led : LedgerSeat) (F : P.Fair) {E} (lost : P.Lost (P.eff ω) E) (inv : R.I T (Core.tab P.ask ω T)) (cl : CleanLinks P.Γ.A.ask (P.eff ω))
    (nf : ¬ (ifL R T).Fail P.ask (clr false) ω τ) (na : b → ¬ (ifA R T).Fail P.ask (clr true) ω τ) (ns : ¬ P.Short (P.eff ω)) (nw : ¬ P.Wide (P.eff ω) τ b) :
    ∃ ch tx, let N := (P.out (.ofFn (P.eff ω))).2; E N ch tx ∧ ¬ N.Dev P.c ch tx ∧ ∀ C, N.Thf P.c tx C →
      ∃ m k Y, C Y m ∧ k.length = 32 ∧ (b → P.Opens (P.eff ω) m (lk (W.hm P.files) k Y)) := by
  obtain ⟨r, r1⟩ := Option.ne_none_iff_exists'.1 lost.1
  obtain ⟨ch, ys, tx, os, ⟨pa, ok, va, t1, t2⟩, e, d, cov, sh⟩ := R.glueParse _ _ _ r1
  have kn : ∀ s, Spelled 3 (fun a => ∃ z ∈ r.seals, z.Read W.toValidator (P.Γ.G (P.eff ω) T) a) s → P.Γ.Known (P.eff ω) s := fun s x => ⟨r, r1, .inr x⟩
  let Kn := fun s => P.Named (P.eff ω) s ∨ (∃ ω', P.Seen (P.eff ω) τ b ω' ∧ P.Γ.Known ω' s) ∨ Spelled 0 (P.Row (P.eff ω) τ) s
  refine ⟨ch, tx, (lost.2 ch pa tx t1).2, (led _ ch ys tx _ Kn (fun s => P.Named (P.eff ω) s ∨ P.Γ.Known (P.eff ω) s) (fun k Y pc => pc = lk (W.hm P.files) k Y)
    (fun m _ pc => b → P.Opens (P.eff ω) m pc) ok va t2 (lost.2 ch pa tx t1).1 (fun y my x mx => ?_) (fun s x => ⟨.inl (.inl ⟨ch, pa, tx, t1, x⟩), .inl (.inl ⟨ch, pa, tx, t1, x⟩)⟩)
    (fun ⟨s, s', x, y, z, u⟩ => nw ⟨s, s', x, y, z, by simpa [List.take_take] using congrArg (List.take 60) u⟩) ns).imp_right
      fun h C t => let ⟨m, _, k, Y, _, a1, a2, a3, _, a4⟩ := h C t; ⟨m, k, Y, a1, a3, a4 ▸ a2⟩⟩
  obtain ⟨o, mo, mx⟩ := cov y my x mx
  obtain ⟨j, l, rfl⟩ := List.getElem_of_mem mx
  have : Nonempty Body := ⟨⟨[], [], fun _ => [], fun _ => []⟩⟩
  choose! β bb b5 using sh T _ inv (fun p => by rcases P.tab_rel ω p T with ⟨x, y⟩ | ⟨j, x, y, -⟩ <;> rw [x, y]; exact congrArg some (P.eff_0 ω j).symm) (fun p u => by
    rcases P.tab_rel ω p T with ⟨x, y⟩ | ⟨j, x, y, rfl⟩ <;> rw [x, y]
    refine congrArg some (P.eff_free (by_contra fun v => u ?_)).symm
    obtain ⟨_, -, _, _, v, -⟩ := F.set j.2 v
    obtain ⟨_, _, _, _, v, -⟩ := gb_abs v rQa_len
    rw [show P.Γ.pt _ _ = _ from v]; exact (by decide : (4 : Byte) < 32)) o mo
  have b1 := fun j l => (bb j l).1.mono kn
  obtain ⟨_, _, is⟩ := Leaf.Der.is (Γ := P.Γ) (P := R.toParts) (d o mo)
  have g : P.Γ.Good (P.eff ω) (R.L.pub o) := ⟨⟨r, r1, e ▸ List.mem_map_of_mem mo⟩, fun i n u p m => by
    rw [Leaf.pub, Oc.pt_eq, G_eq] at u
    rw [Leaf.pub, Oc.dp_eq] at m
    rw [G_eq]
    exact early (G_eq (P.eff ω) T ▸ cl.one.ord :) is (d o mo).2.1 i p m n u, fun j l => ⟨fun p m => ⟨_, (b1 j l).2.2.2 p m⟩, fun i u => ⟨_, (b1 j l).2.2.1 i u⟩⟩⟩
  obtain ⟨s, h0⟩ := steps (Γ := P.Γ) (P := R.toParts) g ok (d o mo)
  have h : GdL R ω (o, s) := ⟨h0, fun t lt m _ => by_contra fun v => by
    obtain ⟨_, -, _, _, v, u, -⟩ := F.set lt v
    rw [h0.pts] at m
    obtain ⟨i, li, z⟩ := List.mem_map.1 m
    replace li := List.mem_range.1 li
    have := is.lens
    rw [← gb_inj' (G_eq (P.eff ω) T ▸ cl.one.inj T :) roles.2.2.2 rQa_len (is.stp i li).choose_spec.1 v z] at u
    simp only [List.length_append, lk_len, qs_len this.2.1 li] at u
    omega⟩
  have okk := (d o mo).2.2
  have seen : ∀ {a} j k, k.1 < Core.reads P.ask (clr false) (P.want' false) ω τ j → P.Seen (P.eff ω) τ a (P.eff (Core.rerun P.ask (clr false) ω j (τ k))) :=
    fun j k l => .inr ⟨false, Bool.false_le _, j, k, P.reads_eq ω τ _ j ▸ l, (P.rerun_eq ..).symm⟩
  obtain ⟨f, nb, big, src⟩ : (ifL R T).Known P.ask (clr false) ω τ (o, s) j (β j) := not_not.1 fun n => nf ⟨cl.one, fun j k l x => nw (x.mono fun s y =>
    .inr (.inl (y.elim (⟨_, .inl rfl, ·⟩) (⟨_, seen j k l, ·⟩)))), (o, s), β, h, fun c m => ⟨b1 c (mem_range.1 m),
      (h.ans 6).symm ▸ ⟨okk 6 (by decide), (bb c (mem_range.1 m)).2.2.1⟩⟩, j, mem_range.2 l, n⟩
  let S := Core.cover P.ask (clr false) (P.want' false) ω τ (s 0) (Core.reads P.ask (clr false) (P.want' false) ω τ (s 0))
  let k := fun p => R.L.keep (R.L.ctx o.bare o.six) ((β j).m 1) ((β j).m 6) p (f p)
  obtain ⟨w, st, rel⟩ := (R.knowKeep ⟨o.bare, j, (β j).c1, (β j).rt⟩ f).run (fun i => (β j).m (i + 1)) o.an (fun i u => okk i (by omega))
    (fun i u => h.ans ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => u.ne (congrArg Fin.val e)) {p ∈ range (2 ^ 16) | p ∈ S ∧ k p}
    (fun p m => ⟨mem_range.1 (mem_filter.1 m).1, (mem_filter.1 m).2.2⟩) (big.trans_le (Law.P_mono _ fun a x => ⟨x.2.1, fun p m =>
      mem_filter.2 ⟨mem_range.2 ((R.L.places_ok a).2 p m), x.1 m, x.2.2 p m⟩⟩)) (bb j l).2.1 Kn fun _ x => .inr (.inr fun a m =>
      ⟨_, s 0, j, _, _, f, ⟨h.2, g⟩, by rw [h0.pts, h0.pt]; rfl, (b1 j l).2.2.1 0 (by decide), (b1 j l).2.2.1 5 (by decide), by
        rw [reads_eq, cover_eq]
        refine ⟨fun p u => ?_, ?_⟩
        · obtain ⟨k, v, o', b', h', e', x, y, z⟩ := src p u
          refine ⟨_, seen _ k v, ?_⟩
          have := x.2.2.2 p (GdL.ans h' 6 ▸ y :)
          rw [Octet.Col, under_eq (o := R.L.pub o'.1) (o' := R.L.pub o) ((o'.1.pt_eq _ _ 0).trans ((h'.1.pt 0).symm.trans ((congrArg (fun t : Fin T => P.Γ.pt _ t) e').trans
            ((P.eff_loc _ _ _ (same_rerun ω (s 0) (τ k))).pt.symm.trans ((h0.pt 0).trans (o.pt_eq _ _ 0).symm)))))] at this
          exact z ▸ this
        · have := x a m
          rwa [show ((({p ∈ range (2 ^ 16) | p ∈ S ∧ k p} : Finset ℕ)) : Set ℕ) = {p ∈ S | W.keep P.files (R.L.pub o) ((β j).m 1) ((β j).m 6) p (f p)} from
            Set.ext fun p => by
              rw [show W.keep P.files _ = _ from R.L.keep_eq (R.L.pub o), mem_coe, mem_filter]
              exact and_iff_right_of_imp fun ⟨⟨_, _, u⟩, _⟩ => mem_range.2 u.1.1] at this⟩)
  have t := (bb j l).2.2.2
  replace b5 := b5 j l
  rw [getElem!_pos o.xs j l] at t b5
  rw [show (o.bare)[j]! = o.xs[j].bare by simp [Oc.bare, l]] at rel
  have kn' := fun s y => (.inr (kn s y) : P.Named (P.eff ω) s ∨ _)
  refine ⟨_, _, w, st, ⟨fun i u => (t.n0 i u).imp_left (kn' _), fun v i u => (t.n1 v i u).imp_left (kn' _), t.a.imp_left (kn' _), t.a'.imp_left (kn' _)⟩,
    {rel with rel := {rel.rel with}}, fun lt hb => ?_⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := b5 lt
  subst hb
  exact opens R F cl (na rfl) nw kn a1 a2 a3 a4
include R in
theorem one (led : LedgerSeat) (F : P.Fair) (N0 : 0 < N) (b : Bool) {E : Tape T → Claims → Chain → List (Form × Signed) → Prop} {Z : Prop} (h : ∀ ω ch tx, let N := (P.out (.ofFn ω)).2; E ω N ch tx → ¬ N.Dev P.c ch tx →
    (∀ C, N.Thf P.c tx C → ∃ m k Y, C Y m ∧ k.length = 32 ∧ (b → P.Opens ω m (lk (W.hm P.files) k Y))) → Z) : let μ := Core.U (Tape T × (Fin N → Tape T))
    μ.P (fun z => P.Lost (P.eff z.1) (E (P.eff z.1))) ≤ ind Z + (T / 2 ^ 130 + 24 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * N) + if b then T * mA + T * 1024 / N else 0) +
      μ.P (fun z => P.Short (P.eff z.1)) + μ.P fun z => P.Wide (P.eff z.1) z.2 b := by
  intro μ
  have fst : ∀ E : Tape T → Prop, μ.P (fun z => E z.1) = (Core.U (Tape T)).P E := fun E => (E_pair _).trans (Law.E_congr _ fun ω => Law.E_const _ (ind (E ω)))
  have a := (fst _).trans_le ((keeps (ask := P.ask) R.I R.start R.old (fun _ => by positivity) R.new).trans
    (sum_le_card_nsmul _ _ (1 / 2 ^ 133 + (4 * T + 3) / 2 ^ 256 : ℝ) fun j _ => by have : (j.1 : ℝ) ≤ T := Nat.cast_le.2 j.2.le; gcongr))
  have c := (fst _).trans_le (cleanLinks_le P.Γ.A.ask P.eff_loc P.eff_0)
  have d := (ifL R T).bound (ask := P.ask) mL0 N0 (P.reads_le false)
  have e : μ.P (fun z => b ∧ (ifA R T).Fail P.ask (clr true) z.1 z.2) ≤ if b then T * mA + T * 1024 / N else 0 := by
    cases b
    exacts [(μ.P_mono fun _ x => nomatch x.1).trans μ.P_false.le, (μ.P_mono fun _ x => x.2).trans ((ifA R T).bound mA0 N0 (P.reads_le true))]
  have := (μ.P_mono (A := fun z => P.Lost (P.eff z.1) (E (P.eff z.1))) fun z x => by_contra fun n => by
    simp only [not_or, not_not, not_and] at n
    obtain ⟨ch, tx, u⟩ := point R led F x (not_not.1 fun y => n.1.1.2.1.1.1 ⟨T, le_rfl, y⟩) n.1.1.2.1.1.2 n.1.1.2.1.2 n.1.1.2.2 n.1.2 n.2
    exact n.1.1.1 (h _ ch tx u.1 u.2.1 u.2.2)).trans ((μ.P_or _ fun z => P.Wide (P.eff z.1) z.2 b).trans (add_le_add ((μ.P_or _ fun z => P.Short (P.eff z.1)).trans
      (add_le_add ((μ.P_or (fun _ => Z) _).trans (add_le_add (μ.E_const (ind Z)).le ((μ.P_or _ _).trans (add_le_add ((μ.P_or _ _).trans
        (add_le_add ((μ.P_or _ _).trans (add_le_add a c)) d)) e)))) le_rfl)) le_rfl))
  refine this.trans (add_le_add (add_le_add (add_le_add le_rfl (add_le_add ?_ le_rfl)) le_rfl) le_rfl)
  rw [card_fin, nsmul_eq_mul, mL, if_neg Bool.false_ne_true]
  have t : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have := mul_nonneg t t
  ring_nf at this ⊢
  nlinarith
end Play
namespace World
variable {W : Warden} {U : ℕ} (X : World W U) (n : ℕ)
theorem reruns_le (b : Bool) : X.reruns n b ≤ X.T * if b then 1024 + 1 / 4 else 1 / 4 := by
  rw [reruns, avg_eq]
  refine Law.E_le _ fun r => Law.E_le _ fun k => Law.E_le _ fun σ => ?_
  have := fun a => (E_pair fun z : Tape X.T × (Fin X.N → Tape X.T) => ∑ j, (Core.reads _ _ _ z.1 z.2 j : ℝ)).trans_le ((X.play n r k σ).reads_le a)
  simp only [Play.reads_eq]
  cases b
  · simpa [sum_filter, show ¬ true ≤ false by decide] using this false
  · simp only [Bool.le_true, filter_true, Fintype.sum_bool, Law.E_add]
    exact (add_le_add (this true) (this false)).trans_eq (mul_add ..).symm
theorem lost_le (led : LedgerSeat) (fine : Pr (fun r => (∃ g bs, W.run X.c X.files r g bs ≠ none) ∧ IsEmpty (PartsGlue W X.c X.files r)) ≤ 1 / 2 ^ 120) (N0 : 0 < X.N) (b : Bool)
    {E : Play W U → Tape X.T → Claims → Chain → List (Form × Signed) → Prop} {Z : Play W U → Prop} (h : ∀ P ω ch tx, let N := (P.out (.ofFn ω)).2; E P ω N ch tx → ¬ N.Dev P.c ch tx →
    (∀ C, N.Thf P.c tx C → ∃ m k Y, C Y m ∧ k.length = 32 ∧ (b → P.Opens ω m (lk (W.hm P.files) k Y))) → Z P) :
    X.pr n (fun P ω => P.Lost ω (E P ω)) ≤ 1 / 2 ^ 120 + (X.pr n (fun P _ => Z P) + (X.T / 2 ^ 130 + 24 * (X.T + 1) ^ 2 / 2 ^ 256 + X.T / (4 * X.N) +
      if b then X.T * mA + X.T * 1024 / X.N else 0) + X.short n + X.wide n b) := by
  have f := (mean_eq _ inferInstance _).symm.trans_le fine
  simp only [short, wide, pr, avg_eq]
  refine (Law.E_mono _ fun r => Law.E_mono _ fun k => Law.E_mono _ (g := fun σ => ind ((∃ g bs, W.run X.c X.files r g bs ≠ none) ∧ IsEmpty (PartsGlue W X.c X.files r)) + _)
    fun σ => (isEmpty_or_nonempty (PartsGlue W X.c X.files r)).symm.elim (fun ⟨R⟩ => le_add_of_nonneg_of_le (ind_nonneg _)
      (Play.one (P := X.play n r k σ) R led (X.fair n r k σ) N0 b (h _))) fun e => le_add_of_le_of_nonneg (Law.E_le _ fun z => ind_mono fun x => ⟨⟨_, _, x.1⟩, e⟩)
        (add_nonneg (add_nonneg (add_nonneg (ind_nonneg _) (by have := mA0; positivity)) (Law.P_nonneg _ _)) (Law.P_nonneg _ _))).trans ?_
  simp only [Law.E_add, Law.E_const]
  exact add_le_add f le_rfl
end World
def BoundsRerun (W : Warden) : Prop := ∀ U (X : World W U), 0 < X.N → let T : ℝ := X.T
  (X.reruns 0 false ≤ T / 4 ∧ X.pr 0 Play.Dev ≤
    T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * X.N) + X.short 0 + X.wide 0 false) ∧
  X.reruns 6 true ≤ 1025 * T ∧ X.thf 0 ≤ X.gaps +
    T / 2 ^ 125 + 64 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1025 * T / X.N + X.short 6 + X.wide 6 true
theorem joinParts {W : Warden} (led : LedgerSeat) (fine : ∀ c fl, Pr (fun r => (∃ g bs, W.run c fl r g bs ≠ none) ∧ IsEmpty (PartsGlue W c fl r)) ≤ 1 / 2 ^ 120)
    (h1 : Hop01 W) (h2 : Hop23 W) (h4 : Hop45 W) : BoundsRerun W := fun U X N0 => by
  intro T
  have t : 0 ≤ T := Nat.cast_nonneg _
  have u : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have a := X.lost_le 0 led (fine _ _) N0 false (E := fun P _ => (·.Dev P.c)) (Z := fun _ => False) fun _ _ _ _ x y _ => y x
  have b := X.lost_le 6 led (fine _ _) N0 true (E := fun P ω N _ tx => N.Thf P.c tx fun Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m)
    (Z := fun P => Slack (W.hm P.files) P.Y) fun P ω _ _ x _ y => by
      obtain ⟨m, k, _, ⟨u, rfl, c⟩, l, o⟩ := y _ x
      obtain ⟨k', l', o⟩ := o rfl
      exact ⟨u, k, k', l, l', o.imp_right fun ⟨n, u', a1, a2, a3, a4⟩ => ⟨u', fun e => (c n a1).elim (· (e ▸ a2)) (· a3), a4⟩⟩
  rw [show X.pr 0 (fun _ _ => False) = 0 by simp [World.pr_eq, Law.P_false, Law.E_const], if_neg Bool.false_ne_true] at a
  rw [if_pos rfl, mA] at b
  have n0 : 0 ≤ T / X.N := by positivity
  refine ⟨⟨(X.reruns_le 0 false).trans_eq (by simp [T, div_eq_mul_inv]), a.trans ?_⟩, (X.reruns_le 6 true).trans (by rw [if_pos rfl]; linarith), ?_⟩
  · have : 24 * (T + 1) ^ 2 / 2 ^ 256 ≤ 32 * (T + 1) ^ 2 / 2 ^ 256 := by gcongr; norm_num
    linarith
  · have s1 : (T + 1) ^ 2 / 2 ^ 256 ≤ (T + U + 1) ^ 2 / 2 ^ 256 := by gcongr; linarith
    have s2 : T ^ 2 / 2 ^ 256 ≤ (T + U + 1) ^ 2 / 2 ^ 256 := by gcongr; linarith
    have c1 := h1 U X
    have c2 := h2 U X
    have c4 := h4 U X
    have := le_abs_self (X.thf 1 - X.thf 2)
    have := le_abs_self (X.thf 3 - X.thf 4)
    have := le_abs_self (X.thf 5 - X.thf 6)
    have b : X.thf 6 ≤ _ := b
    rw [show (X.T : ℝ) / (4 * X.N) = T / X.N / 4 by rw [div_div, mul_comm], mul_comm _ (1024 : ℝ)] at b
    simp only [World.gaps, mul_div_assoc] at *
    linarith
set_option exponentiation.threshold 2000 in
theorem levelGaps {W : Warden} (h : BoundsRerun W) : LevelGaps W := fun U X => by
  have t : ∀ e : ℕ, X.T ^ 10 ≤ 2 ^ (2 + e * 10) → (X.T : ℝ) ≤ 1.1488 * 2 ^ e := fun e hT => le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
    (le_trans (by exact_mod_cast hT : (X.T : ℝ) ^ 10 ≤ 2 ^ (2 + e * 10)) (by rw [mul_pow, ← pow_mul, pow_add]; gcongr; norm_num))
  refine ⟨fun hT ⟨hN, s, w⟩ => ?_, fun hT hU ⟨hN, s, w⟩ => ?_⟩ <;> have n : (2 : ℝ) ^ 140 ≤ X.N := by exact_mod_cast hN
  · obtain ⟨⟨a, b⟩, -⟩ := h U X (by omega)
    have t := t 120 hT
    refine b.trans (le_trans (b := 1.1488 * 2 ^ 120 / 2 ^ 130 + 32 * (1.1488 * 2 ^ 120 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1.1488 * 2 ^ 120 / (4 * 2 ^ 140) +
      1.1488 * 2 ^ 120 / 2 ^ 127 + 1.1488 * 2 ^ 120 * (1 + 1.1488 * 2 ^ 120 / 4) / (0.7071 * 2 ^ 240)) (add_le_add (add_le_add ?_ (s.trans ?_)) (w.trans ?_)) (by norm_num))
    iterate 2 gcongr
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (add_le_add le_rfl a) X.T.cast_nonneg).trans ?_) (by positivity)
    gcongr
  · obtain ⟨-, a, b⟩ := h U X (by omega)
    have t := t 114 hT
    have u : (U : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hU
    refine b.trans (le_trans (b := X.gaps + 1.1488 * 2 ^ 114 / 2 ^ 125 + 64 * (1.1488 * 2 ^ 114 + 2 ^ 100 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1025 * (1.1488 * 2 ^ 114) / 2 ^ 140 +
      1.1488 * 2 ^ 114 / 2 ^ 127 + 1.1488 * 2 ^ 114 * (1 + 1025 * (1.1488 * 2 ^ 114)) / (0.7071 * 2 ^ 240)) (add_le_add (add_le_add ?_ (s.trans ?_)) (w.trans ?_)) ?_)
    iterate 2 gcongr
    · refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (add_le_add le_rfl a) X.T.cast_nonneg).trans ?_) (by positivity)
      gcongr
    · simp only [add_assoc]; rw [add_comm]; exact add_le_add (by norm_num) le_rfl
end ByteValidator
#print axioms ByteValidator.joinParts
#print axioms ByteValidator.levelGaps
