import UnprovedHeights.Proofs.PartsGame
import UnprovedHeights.Proofs.GameHops
/-! The game of Other: the join again, under Held. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
variable {W : Warden} {Hd : Cfg → W.Files → Claims → Chain → (Str → Str → Prop) → Prop}
namespace Play
variable {U T N : ℕ} {P : Play W.1 U} (R : PartsO W Hd) {ω : Tape T} {τ : Fin N → Tape T} {b : Bool}
def Fine (P : Play W.1 U) (Hd : Cfg → W.Files → Claims → Chain → (Str → Str → Prop) → Prop) (ω : Tape T) (b : Bool) (x : Out W.1) (ch : Chain) : Prop := x.N.Fits → ∀ C, Hd x.c x.files x.N ch C →
  ¬ (ch.Sup x.c x.N.notes ∨ ch.Dbl x.c x.N.notes ∨ x.N.Dev x.c ch) ∧ (x.N.Thf x.c ch C → ∃ m k Y, C Y m ∧ k.length = 32 ∧ (b → P.Opens ω (W.hm x.files) m (lk (W.hm x.files) k Y)))
theorem opensO (F : P.Fair) (cl : CleanLinks P.ask0 (P.eff ω)) (nf : ¬ (ifAO P R T).Fail P.ask (clr true) ω τ) (nw : ¬ P.Wide (P.eff ω) τ true) {o r} (en : P.Ends (P.eff ω) o r)
    {a : Ap0} (dr : a.Der (P.G (P.eff ω) T)) (m : a.pub ∈ r.apps) (hm : sl a.κ 76 144 = W.hm o.files) {β : ABody} (h : let pl := ((apPlaces (a.ac.drop 1232)).getD · 0)
      β.Sp (P.Known (P.eff ω)) a.x.as pl ∧ R.achk (W.hm o.files) (a.ac.take 1232) β.rt β.m2 β.m3 ∧
      ∀ q < 37, R.akeep (W.hm o.files) (a.ac.take 1232) β.m2 β.m3 (pl q) (β.col q)) : P.Opens (P.eff ω) (W.hm o.files) a.x.m (sl β.rt 0 112) := by
  obtain ⟨⟨-, b1, b2, b3, b4⟩, c1, c2⟩ := h
  obtain ⟨w, d, -⟩ := id dr
  obtain ⟨-, rs, st⟩ := apx_spec d
  have tl : ∀ i < 3, (a.rd i).pt.drop 68 = sl a.x.as (60 * i) 60 := fun i l => aq_tail w l (st i l).choose_spec.1
  by_cases u : P.Unset (P.eff ω) a.pub
  · rw [← hm] at c1 c2 ⊢
    rw [(ac_cut d).1] at c1 c2
    rw [(ac_cut d).2] at b4 c2
    generalize e : apPlaces (acoin 2 (a.rd 2).ans) = pl at b4 c2
    have ix : ∀ p ∈ pl, pl.idxOf p < 37 ∧ pl.getD (pl.idxOf p) 0 = p := fun p v => have := List.idxOf_lt_length_of_mem v
      ⟨this.trans_eq (e ▸ (R.pl _).1), (List.getD_eq_getElem _ _ this).trans (List.getElem_idxOf this)⟩
    let γ : Body := ⟨[], β.rt, fun i => if i = 1 then β.m2 else β.m3, fun p => β.col (pl.idxOf p)⟩
    have sp : a.Sp (P.Known (P.eff ω)) γ := ⟨tl 0 (by decide) ▸ b1, fun i l => by
      rw [tl _ (by omega)]; interval_cases i; exacts [b2, b3], fun p v => by
      have := b4 _ (ix p (e ▸ v)).1
      simp only [(ix p (e ▸ v)).2] at this
      exact tl 0 (by decide) ▸ this⟩
    obtain ⟨s, h⟩ := asteps ⟨⟨o, r, en, m⟩, u, fun i n v p y => by
      rw [Ap0.pt_eq, P.G_eq] at v
      rw [dr.dp] at y
      rw [P.G_eq]
      split_ifs at y with l
      exacts [Ap0.Der.early cl.one.ord cl.ord (P.G_eq (P.eff ω) T ▸ dr :) i l p y n v, (List.not_mem_nil y).elim],
      ⟨_, a.pt_eq 1 ▸ sp.2.1 0 (by decide)⟩, ⟨_, a.pt_eq 2 ▸ sp.2.1 1 (by decide)⟩, fun p v => ⟨_, a.pt_eq 0 ▸ sp.2.2 p ((ac_cut d).2 ▸ (v : p ∈ apPlaces (a.ac.drop 1232)))⟩⟩ dr
    obtain ⟨f, nb, big, -⟩ : (ifAO P R T).Known P.ask (clr true) ω τ (a, s) () γ := not_not.1 fun n => nf ⟨cl.one, fun j k l y => nw (y.mono fun s y =>
      .inl (y.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr ⟨true, le_rfl, j, k, P.reads_eq ω τ _ j ▸ l, (P.rerun_eq ..).symm⟩, ·⟩))), (a, s), fun _ => γ, h,
      fun _ _ => ⟨sp, fun p v => by
        have v : p ∈ pl := e ▸ h.raw 2 ▸ v
        have := c2 _ (ix p v).1
        simp only [(ix p v).2] at this
        exact this⟩, (), mem_singleton_self _, n⟩
    obtain ⟨k, z, a1, a2, a3⟩ := (R.aknow _ β.rt f).run (fun i => γ.m (i + 1)) (fun i => (a.rd i).ans) (fun _ _ => trivial)
      (fun i l => h.raw ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => l.ne (congrArg Fin.val e)) c1 (big.trans_le (Law.P_mono _ fun _ y => y.2))
    exact ⟨k, a1, .inl ⟨z, a2, a3⟩⟩
  · simp only [Unset, not_forall] at u
    obtain ⟨j, l, v, -, y⟩ := u
    obtain ⟨n, mk, s, ds, e, -, e1, e2, e3, u, k, e4, e5, e6⟩ := F.set en l y
    obtain ⟨i, li, z⟩ : ∃ i < 3, (a.rd i).pt = P.pt (P.eff ω) j := by
      rw [show a.pub.pts = (List.range 3).map fun i => (a.rd i).pt from congrArg (List.map Rnd.pt) rs] at v
      exact (List.mem_map.1 v).imp fun _ => .imp_left List.mem_range.1
    obtain rfl := gb_inj (P.G_eq (P.eff ω) T ▸ cl.one.inj T :) rQa_len (st i li).choose_spec.1 e z
    rw [(aq_flds w (lk_len _ _)).1] at e1
    rw [(aq_flds w (lk_len _ _)).2] at e2
    refine ⟨k, e5, .inr ⟨n, u, mk, e4, e1.symm, e6 ▸ congrArg (sl · 0 112) (path_uniq (fun y => nw (y.mono fun s y => .inl ⟨_, .inl rfl, y.elim id id⟩)) b1
      ⟨n.c1, ⟨⟨o, r, en, .inr (.inl ⟨n, mk, .inl rfl⟩)⟩, ?_, e2 ▸ List.take_prefix _ _⟩, ⟨o, r, en, .inr (.inl ⟨n, mk, .inr rfl⟩)⟩, ?_, (e3 : List.take _ _ = _) ▸ List.prefix_rfl⟩)⟩⟩
    exacts [by rw [show 60 * 0 = 0 from rfl, e2]; simp [H_len], by rw [show List.take _ _ = _ from e3, H_len]; decide]
/-- On one run and tape. -/
theorem pointO (F : P.Fair) {x r} (en : P.Ends (P.eff ω) x r) (sd : R.Sound x.c x.files) (inv : R.I T (Core.tab P.ask ω T)) (cl : CleanLinks P.ask0 (P.eff ω))
    (nf : ¬ (ifLO P R T).Fail P.ask (clr false) ω τ) (na : b → ¬ (ifAO P R T).Fail P.ask (clr true) ω τ) (ns : ¬ P.Short (P.eff ω)) (nw : ¬ P.Wide (P.eff ω) τ b) :
    ∃ ch ∈ parse x.c x.bs, P.Fine Hd (P.eff ω) b x ch := by
  obtain ⟨ch, os, ⟨pa, e⟩, d, -, sh, led⟩ := R.glue _ _ _ _ _ _ en.2
  let Kn := fun s => (∃ ω', P.Seen (P.eff ω) τ b ω' ∧ P.Known ω' s) ∨ Spelled 0 (P.Row (P.eff ω) τ) s
  refine ⟨ch, pa, fun ft => led _ Kn (P.Known (P.eff ω)) (fun m pc => b → P.Opens (P.eff ω) (W.hm x.files) m pc) ft (fun o mo j l => ?_)
    (fun s y => ⟨.inl ⟨_, .inl rfl, x, r, en, .inl ⟨ch, pa, y⟩⟩, x, r, en, .inl ⟨ch, pa, y⟩⟩)
    (fun ⟨s, s', x, y, z, u⟩ => nw ⟨s, s', x, y, z, by simpa [List.take_take] using congrArg (List.take 60) u⟩) ns⟩
  have : Nonempty Body := ⟨⟨[], [], fun _ => [], fun _ => []⟩⟩
  choose! β bb b5 using sh T _ inv (fun p => by rcases P.tab_rel ω p T with ⟨x, y⟩ | ⟨j, x, y, -⟩ <;> rw [x, y]; exact congrArg some (P.eff_0 ω j).symm) (fun p u => by
    rcases P.tab_rel ω p T with ⟨x, y⟩ | ⟨j, x, y, rfl⟩ <;> rw [x, y]
    refine congrArg some (P.eff_free (by_contra fun v => u ?_)).symm
    obtain ⟨_, -, _, _, v, -⟩ := F.set en j.2 v
    obtain ⟨_, _, _, _, v, -⟩ := gb_abs v rQa_len
    rw [show P.pt _ _ = _ from v]; exact (by decide : (4 : Byte) < 32)) sd (P.Known (P.eff ω)) (fun s y => ⟨x, r, en, .inr (.inr y)⟩) o mo
  have b1 := fun j l => (bb j l).1
  obtain ⟨_, _, is⟩ := (d o mo).1.is
  have g : P.Good (P.eff ω) false (R.L.pub o) := ⟨⟨x, r, en, (e ▸ List.mem_map_of_mem mo : _ ∈ r.octets)⟩, fun t lt m _ => by_contra fun v => by
    obtain ⟨_, -, _, _, v, u, -⟩ := F.set en lt v
    obtain ⟨i, li, z⟩ := List.getElem_of_mem m
    rw [← List.getD_eq_getElem _ [], Leaf0.pt_eq] at z
    replace li : i < 7 := li.trans_eq ((List.length_map _).trans is.len.2)
    have := is.lens
    rw [← gb_inj' (P.G_eq (P.eff ω) T ▸ cl.one.inj T :) roles.2.2.2 rQa_len (is.stp i li).choose_spec.1 v z] at u
    simp only [List.length_append, lk_len, qs_len this.2.1 li] at u
    omega, fun i n u p m => by
    rw [Leaf0.pt_eq, P.G_eq] at u
    rw [(d o mo).1.dp] at m
    rw [P.G_eq]
    split_ifs at m with l
    exacts [(d o mo).1.early (P.G_eq (P.eff ω) T ▸ cl.one.ord :) i l p m n u, (List.not_mem_nil m).elim],
    fun j l => ⟨fun p m => ⟨_, (b1 j l).2.2.2 p m⟩, fun i u => ⟨_, (b1 j l).2.2.1 i u⟩⟩⟩
  obtain ⟨s, h⟩ := stepsO g (d o mo).1
  have okk := (d o mo).1.2.2
  have seen : ∀ {a} j k, k.1 < Core.reads P.ask (clr false) (P.want' false) ω τ j → P.Seen (P.eff ω) τ a (P.eff (Core.rerun P.ask (clr false) ω j (τ k))) :=
    fun j k l => .inr ⟨false, Bool.false_le _, j, k, P.reads_eq ω τ _ j ▸ l, (P.rerun_eq ..).symm⟩
  obtain ⟨f, nb, big, src⟩ : (ifLO P R T).Known P.ask (clr false) ω τ (o, s) j (β j) := not_not.1 fun n => nf ⟨cl.one, fun j k l x => nw (x.mono fun s y =>
    .inl (y.elim (⟨_, .inl rfl, ·⟩) (⟨_, seen j k l, ·⟩))), (o, s), β, h, fun c m => ⟨b1 c (mem_range.1 m),
      (h.raw 6).symm ▸ ⟨okk 6 (by decide), (bb c (mem_range.1 m)).2.2.1⟩⟩, j, mem_range.2 l, n⟩
  let S := Core.cover P.ask (clr false) (P.want' false) ω τ (s 0) (Core.reads P.ask (clr false) (P.want' false) ω τ (s 0))
  let k := fun p => R.L.keep o.κ o.six ((β j).m 1) ((β j).m 6) p (f p)
  refine ⟨_, _, (bb j l).2.2.2, (R.L.know o.κ _ (β j).c1 (β j).rt f).run (fun i => (β j).m (i + 1)) o.an (fun i u => okk i (by omega))
    (fun i u => h.raw ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => u.ne (congrArg Fin.val e)) {p ∈ range (2 ^ 16) | p ∈ S ∧ k p}
    (fun p m => ⟨mem_range.1 (mem_filter.1 m).1, (mem_filter.1 m).2.2⟩) (big.trans_le (Law.P_mono _ fun a x => ⟨x.2.1, fun p m =>
      mem_filter.2 ⟨mem_range.2 ((R.L.places_ok a).2 p m), x.1 m, x.2.2 p m⟩⟩)) (bb j l).2.1 Kn fun _ y => .inr fun a m =>
      ⟨x, r, _, s 0, j, _, _, f, en, g, by rw [h.pts, h.pt]; rfl, (b1 j l).2.2.1 0 (by decide), (b1 j l).2.2.1 5 (by decide), by
        rw [reads_eq, cover_eq]
        refine ⟨fun p u => ?_, ?_⟩
        · obtain ⟨k, v, o', b', h', e', x, y, z⟩ := src p u
          refine ⟨_, seen _ k v, ?_⟩
          have := x.2.2.2 p (GdO.raw h' 6 ▸ y :)
          rw [Octet.Col, under_eq (o := R.L.pub o'.1) (o' := R.L.pub o) ((R.L.pt_eq o'.1 0).trans ((h'.pt 0).symm.trans ((congrArg (fun t : Fin T => P.pt _ t) e').trans
            (((P.eff_loc _ _ _ (same_rerun ω (s 0) (τ k))).pt (ask := P.ask0)).symm.trans ((h.pt 0).trans (R.L.pt_eq o 0).symm)))))] at this
          exact z ▸ this
        · have := y a m
          rwa [show ((({p ∈ range (2 ^ 16) | p ∈ S ∧ k p} : Finset ℕ)) : Set ℕ) = {p ∈ S | W.keep x.files (R.L.pub o) ((β j).m 1) ((β j).m 6) p (f p)} from
            Set.ext fun p => by
              rw [(d o mo).2, mem_coe, mem_filter]
              exact and_iff_right_of_imp fun ⟨⟨_, _, u⟩, _⟩ => mem_range.2 u.1.1] at this⟩, fun lt hb => ?_⟩
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, _, a5, a6, a7, a8⟩ := b5 j l lt
  subst hb
  exact a1 ▸ a8 ▸ opensO R F cl (na rfl) nw en a2 a3 a4 ⟨a1 ▸ a5, a6, a7⟩
theorem oneO (F : P.Fair) (N0 : 0 < N) (b : Bool) {E Z : Tape T → Prop} (h : ∀ ω, E ω → ∃ x r, P.Ends ω x r ∧ ∀ ch ∈ parse x.c x.bs, P.Fine Hd ω b x ch → Z ω) :
    let μ := Core.U (Tape T × (Fin N → Tape T)); μ.P (fun z => E (P.eff z.1)) ≤ μ.P (fun z => ∃ x r, P.Ends (P.eff z.1) x r ∧ ¬ R.Sound x.c x.files) + μ.P (fun z => Z (P.eff z.1)) + (T / 2 ^ 130 + 28 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * N) + if b then T * mA + T * 1024 / N else 0) +
      μ.P (fun z => P.Short (P.eff z.1)) + μ.P fun z => P.Wide (P.eff z.1) z.2 b := by
  intro μ
  have fst : ∀ E : Tape T → Prop, μ.P (fun z => E z.1) = (Core.U (Tape T)).P E := fun E => (E_pair _).trans (Law.E_congr _ fun ω => Law.E_const _ (ind (E ω)))
  have a := (fst _).trans_le ((keeps (ask := P.ask) R.I R.start R.old (fun _ => by positivity) R.new).trans
    (sum_le_card_nsmul _ _ (1 / 2 ^ 133 + (4 * T + 3) / 2 ^ 256 : ℝ) fun j _ => by have : (j.1 : ℝ) ≤ T := Nat.cast_le.2 j.2.le; gcongr))
  have c := (fst _).trans_le (cleanLinks_le P.ask0 P.eff_loc P.eff_0)
  have d := (ifLO P R T).bound (ask := P.ask) mL0 N0 (P.reads_le false)
  have e : μ.P (fun z => b ∧ (ifAO P R T).Fail P.ask (clr true) z.1 z.2) ≤ if b then T * mA + T * 1024 / N else 0 := by
    cases b
    exacts [(μ.P_mono fun _ x => nomatch x.1).trans μ.P_false.le, (μ.P_mono fun _ x => x.2).trans ((ifAO P R T).bound mA0 N0 (P.reads_le true))]
  have := (μ.P_mono (A := fun z => E (P.eff z.1)) fun z y => by_contra fun n => by
    obtain ⟨x, r, en, y⟩ := h _ y
    simp only [not_or, not_not, not_and, not_exists] at n
    obtain ⟨ch, pa, u⟩ := pointO R F en (n.1.1.1.1 x r en) (n.1.1.2.1.1.1 T le_rfl) n.1.1.2.1.1.2 n.1.1.2.1.2 n.1.1.2.2 n.1.2 n.2
    exact n.1.1.1.2 (y ch pa u)).trans ((μ.P_or _ fun z => P.Wide (P.eff z.1) z.2 b).trans (add_le_add ((μ.P_or _ fun z => P.Short (P.eff z.1)).trans
      (add_le_add ((μ.P_or _ _).trans (add_le_add (μ.P_or (fun z => ∃ x r, P.Ends (P.eff z.1) x r ∧ ¬ R.Sound x.c x.files) fun z => Z (P.eff z.1)) ((μ.P_or _ _).trans (add_le_add ((μ.P_or _ _).trans
        (add_le_add ((μ.P_or _ _).trans (add_le_add a c)) d)) e)))) le_rfl)) le_rfl))
  refine this.trans (add_le_add (add_le_add (add_le_add le_rfl (add_le_add ?_ le_rfl)) le_rfl) le_rfl)
  rw [card_fin, nsmul_eq_mul, mL, if_neg Bool.false_ne_true]
  have t : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have := mul_nonneg t t
  ring_nf at this ⊢
  nlinarith
end Play
namespace World
variable {U : ℕ} (X : World W U) (n : ℕ) (R : PartsO W Hd)
theorem unsoundO : X.pr n (fun P ω => ∃ x r, P.Ends ω x r ∧ ¬ R.Sound x.c x.files) ≤ 1 / 2 ^ 110 := by
  rw [pr_eq, Law.E_comm]
  refine Law.E_le _ fun k => (Law.E_comm ..).trans_le (Law.E_le _ fun σ => (Law.E_comm ..).trans_le (Law.E_le _ fun ω => ?_))
  obtain ⟨_ | y, h⟩ := X.blind n k σ (.ofFn ω)
  · exact Law.E_le _ fun r => (ind_neg fun ⟨x, _, e, _⟩ => nomatch h r x ((Play.ends_iff _ ω).1 e).1).trans_le (by positivity)
  · refine le_trans (Law.E_mono _ fun r => ind_mono fun ⟨x, _, e, u⟩ => ?_) ((mean_eq _ inferInstance _).symm.trans_le (R.few y.1 y.2))
    cases h r x ((Play.ends_iff _ ω).1 e).1
    exact ⟨⟨_, _, fun v => nomatch v.symm.trans e.2⟩, u⟩
include R in
theorem lostO (N0 : 0 < X.N) (b : Bool) {E Z : Play W.1 U → Tape X.T → Prop} (h : ∀ P ω, E P ω → ∃ x r, P.Ends ω x r ∧ ∀ ch ∈ parse x.c x.bs, P.Fine Hd ω b x ch → Z P ω) :
    X.pr n E ≤ 1 / 2 ^ 110 + X.pr n Z + (X.T / 2 ^ 130 + 28 * (X.T + 1) ^ 2 / 2 ^ 256 + X.T / (4 * X.N) +
      if b then X.T * mA + X.T * 1024 / X.N else 0) + X.short n + X.wide n b := by
  have f := X.unsoundO n R
  simp only [short, wide, pr, avg_eq] at f ⊢
  refine (Law.E_mono _ fun r => Law.E_mono _ fun k => Law.E_mono _ fun σ => Play.oneO R (X.fair n r k σ) N0 b (h _)).trans ?_
  simp only [Law.E_add, Law.E_const]
  exact add_le_add (add_le_add (add_le_add (add_le_add f le_rfl) le_rfl) le_rfl) le_rfl
end World
theorem gameO : GameO := fun W lax R hW dz lk U X M N0 m => by
  intro T p
  have t : 0 ≤ T := Nat.cast_nonneg _
  have u : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  let D : Out (W.other lax).1 → (Str → Str → Prop) → Prop := fun o C => ∀ ch ∈ parse o.c o.bs, (o.N.Fits ∧ o.N.Thf o.c ch C) ∧ o.N.Held o.c ch o.files.1 C
  have q : ∀ n, p n = X.pr n (Play.Ev D) := fun n => congrArg (X.pr n) (funext₂ fun P ω => propext ⟨fun ⟨⟨o, r, e, x⟩, _, _, e', y⟩ => by
    cases e.1.symm.trans e'.1; exact ⟨o, r, e, fun ch k => ⟨x ch k, by simpa only [true_and] using y ch k⟩⟩,
    fun ⟨o, r, e, x⟩ => ⟨⟨o, r, e, fun ch k => (x ch k).1⟩, o, r, e, fun ch k => by simpa only [true_and] using (x ch k).2⟩⟩)
  have a := X.lostO 0 R N0 false (E := fun P ω => P.Broken ω ∧ P.Held False ω) (Z := fun _ _ => False) fun P ω ⟨⟨o, r, e, x⟩, _, _, e', y⟩ => by
    cases e.1.symm.trans e'.1; exact ⟨o, r, e, fun ch k f => (f (x ch k).1 _ (y ch k)).1 (x ch k).2⟩
  have b := X.lostO 6 R N0 true (E := Play.Ev D) (Z := fun P ω => ∃ o R, P.Ends ω o R ∧ Loose vk ((W.other lax).hm o.files) P.Y) fun P ω ⟨o, r, e, x⟩ => ⟨o, r, e, fun ch k f => by
    obtain ⟨m, k, _, ⟨u, rfl, c⟩, l, o⟩ := (f (x ch k).1.1 _ (x ch k).2).2 (x ch k).1.2
    obtain ⟨k', l', o⟩ := o rfl
    exact ⟨_, r, e, u, k, k', l, l', o.imp_right fun ⟨n, u', a1, a2, a3, a4⟩ => ⟨u', fun e => (c n a1).elim (· (e ▸ a2)) (· a3), a4⟩⟩⟩
  rw [show X.pr 0 (fun _ _ => False) = 0 by simp [World.pr_eq, Law.P_false, Law.E_const], if_neg Bool.false_ne_true] at a
  rw [if_pos rfl, mA] at b
  have n0 : 0 ≤ T / X.N := by positivity
  refine ⟨⟨(X.reruns_le 0 false).trans_eq (by simp [T, div_eq_mul_inv]), (X.reruns_le 6 true).trans (by rw [if_pos rfl]; linarith)⟩, a.trans ?_, ?_⟩
  · have : 28 * (T + 1) ^ 2 / 2 ^ 256 ≤ 32 * (T + 1) ^ 2 / 2 ^ 256 := by gcongr; norm_num
    linarith
  have s1 : (T + 1) ^ 2 / 2 ^ 256 ≤ (T + U + 1) ^ 2 / 2 ^ 256 := by gcongr; linarith
  have s2 : T ^ 2 / 2 ^ 256 ≤ (T + U + 1) ^ 2 / 2 ^ 256 := by gcongr; linarith
  have s3 : 0 ≤ T ^ 2 / 2 ^ 256 := by positivity
  have c1 := ev01 (W.other lax) D hW U X
  have c2 := ev23 D U X
  have c4 := ev45 D dz U X
  have c5 := lk U X M m
  have := le_abs_self (p 1 - p 2)
  have := le_abs_self (p 3 - p 4)
  have := le_abs_self (p 5 - p 6)
  rw [show (X.T : ℝ) / (4 * X.N) = T / X.N / 4 by rw [div_div, mul_comm], mul_comm _ (1024 : ℝ)] at b
  simp only [← q] at b c1 c2 c4
  simp only [mul_div_assoc] at *
  linarith
end ByteValidator
#print axioms ByteValidator.gameO
