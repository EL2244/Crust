import FeeChannel.TagReader
import FeeChannel.KeyCalls
/-! If every press under avk ran Check with tagd, each mined pressed bundle is own in the record of the lists alone. No premise on inputs or hosts. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (k : Nat) (au vr : W) (bs : List (Rwf W)) (ms : Ms W) (zf : SReq W → List (W × W × Ev W))
abbrev RcO := (X.sysO o P Hs au vr).Rec (baseH o P X au vr k bs []) (bs.map (vw o P X k))
def OwnO (b : Rwf W) : Prop := ∀ x ∈ Ft.own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o), RcO o P Hs X k au vr bs x
/-- l has the entry of payment g, for its place in b -/
def Entered (b : Body W) (g : GoF W) (l : List (Fat W × W)) : Prop := ∃ e ∈ l, ∃ a p, e.1 = X.fatE o (X.ovk o vr) e.2 a g p ∧ b.at p = some (X.cm o g, g.psi)
/-- b is own; its fee note and change are held; its thin payment is sent; a fat one has an entry, and is sent if that is among the first k -/
def Whole (b : Rwf W) (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) : Prop := let R := RcO o P Hs X k au vr bs
  R (.own (X.hed o b)) ∧ (∀ n, dp.chg = some n → ∃ y, R (.hld b.1 (y, atFee n b.2.fee.toNat))) ∧
  ∀ x ∈ dp.outs.zip ls, x.2.fp = zero o ∧ (∃ y, R (.hld b.1 (y, x.1))) ∨ ∃ g, x.2 = X.face o (some g) ∧ x.1 = X.note o g ∧
    (g.fat = true → Entered o X vr b.2 g (X.ents o b.2.toHd)) ∧
    ((g.fat = true → Entered o X vr b.2 g ((X.ents o b.2.toHd).take k)) → R (.snt b.1 (b.2.A o) { g with j := 0 }))
def zC (q : SReq W) : List (Safe.Call W) := (zf q).flatMap fun y => lnkC o X au vr y.1 y.2.1 ++ howC o P X au (X.lnk o au vr y.1 y.2.1) (.inr y.2.2)
variable {o P Hs X k au vr bs ms zf} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {lv vs} {Z : List (WB W)} {M} {d : Nat} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {b : Rwf W} {x : Ft W}
local notation "YO" => FeePay.sysO o P Hs X au vr
local notation "V" => vw o P X k
theorem hitO (u : (YO).hit x (V b) = true) : (X.sysH o P Hs au vr).hit x (V b) = true := by
  simp only [Sys.hit, sysO, sysH, id, Bool.and_eq_true, Bool.or_eq_true] at u ⊢
  refine ⟨u.1.1, .inr u.2.1, ?_⟩
  split; exact u.2.2
  exact contains_iff_mem.2 (mem_of_mem_head? (w0_hed.symm.trans (beq_iff_eq.1 (Bool.and_eq_true_iff.1 u.2.2).2)))
theorem rcO_H (r : RcO o P Hs X k au vr bs x) : RcH o P Hs X au vr k bs ms x := by
  induction r with
  | base m => exact .base (mem_append_left _ ((mem_append.1 m).resolve_right nofun))
  | next _ m u v ih => obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact .next ih m (hitO u) v
variable (X Fm d k au vr zf) in
/-- a checked press under au has view vr, passes tagd and meets Lead -/
def Pf.Tag (x : Pf W) : Prop := x.Ok X Fm d ∧ (x.1.c.avk o d x.1.sd = au → x.1.c.view o x.1.sd = vr ∧ X.tagd o (Fm.at' x.1.t) au vr (zf x.1.q) x.1.q = true ∧
  ∃ ys, x.2.1 = .inl ys ∧ Lead o (Fm.at' x.1.t) X k ys au vr x.1.q)
variable (X Fm d k au vr zf) in
/-- the honest-device condition with tagd: presses that leave the fee note on a card address may be logged too -/
def Pf.TagH (x : Pf W) : Prop := x.Ok X Fm d ∧ (x.1.c.avk o d x.1.sd = au → ∀ ys, x.2.1 = .inl ys → x.1.c.view o x.1.sd = vr ∧
  X.tagd o (Fm.at' x.1.t) au vr (zf x.1.q) x.1.q = true ∧ Lead o (Fm.at' x.1.t) X k ys au vr x.1.q)
variable (X Fm d k au vr bs ms) in
/-- each logged press that is mined is whole, and, given c0, each row that spends a held note or mint is own -/
def AllOwn (Lg : List (Pf W)) (c0 : Prop := True) : Prop := (∀ y ys ss, (y, .inl ys, ss) ∈ Lg → y.c.avk o d y.sd = au → ∀ chk ln dp ls, Runs o (Fm.at' y.t) X ys chk →
    press o (Fm.at' y.t) d y.sd chk y.c y.en ln y.q = some (dp, ls, ss) → ∀ b ∈ bs, y.q.hd.m o P = b.2.m o P → Whole o P Hs X k au vr bs b dp ls) ∧
  ∀ t y, RcH o P Hs X au vr k bs ms (.hld t y) → ∀ b ∈ bs, X.wordF o P Hs (.hld t y) (b.1 / P.E) ∈ filed P b → (c0 → OwnO o P Hs X k au vr bs b)
theorem tag_gen (c : Cx o P D) (L : PS.Law o X.toPS) {Ver ad p} {Lg : List (Pf W)} (H : Fm.Ok (SgQ o ad 1 Ver D) D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch)
    (kr : readC o P X au vr Hs (Fm.N 0).nfC (ch.length / P.E + 1) (rows ch) ms ⊆ D) (kk : keysC o P Hs X au vr (rows ch) ms ⊆ D) (lt : Lit o P Hs X ms a ch au vr)
    (fl : Filed o a ch (ms.map (·.2))) (lg : ∀ x ∈ Lg, Pf.TagH X k au vr zf Fm d x ∧ x.calls X Fm d ⊆ D ∧ zC o P X au vr zf x.1.q ⊆ D) (pc : polQ o ad 1 p ⊆ D) (pa : p.au o ad = au)
    (n : ¬ Forged o P Ver Lg p (Z.map (·.b))) : AllOwn X k au vr (rows ch) ms Fm d Lg (∀ x ∈ Lg, x.1.c.avk o d x.1.sd = au → ∃ ys, x.2.1 = .inl ys) := by
  have on := c.ok.on
  have run {y lo hi} (my : y ∈ Z) (s : SgQ o ad 1 Ver D (au, msgOf (val o) P (y.b.m o P) lo hi)) : ∃ x ∈ Lg, ∃ ks, Dev o P D (x.1.c.avk o d x.1.sd) x.1.q ks ∧ x.1.q.tau = none ∧
      x.1.q.msg o P = msgOf (val o) P (y.b.m o P) lo hi ∧ (x.1.q.hd = y.b.toHd → Fee o P X D (x.1.c.avk o d x.1.sd) x.1.q y.b ∧ Sh Fm y x.1.q) := Classical.byContradiction fun u => n ⟨_, mem_map_of_mem my, lo, hi, (s p pc pa).imp fun _ v =>
    ⟨v, fun x mx m => let ⟨ks, a, b, e, f⟩ := Pf.run c (lg x mx).1.1 (lg x mx).2.1 m; u ⟨x, mx, ks, a, b, e, f y (H.body y my).1⟩⟩⟩
  have two {x} (mx : x ∈ Lg) : (∃ ys, x.2.1 = .inl ys) ∨ ∀ n, x.1.q.chg o P = some n → Derived o P D n := by
    obtain ⟨⟨⟨_, _, _, _, _, ru⟩, _⟩, kc, _⟩ := lg x mx
    obtain ⟨l, ys | j, ss⟩ := x; exact .inl ⟨ys, rfl⟩
    exact .inr fun n e => derived (append_subset.1 kc).2 (ru n e)
  have one {x y} (mx : x ∈ Lg) (my : y ∈ Z) (ea : x.1.c.avk o d x.1.sd = au ∧ ∃ ys, x.2.1 = .inl ys) (hd : x.1.q.hd = y.b.toHd) : Sh Fm y x.1.q ∧ ∃ m, X.prs y.b.toHd = some m ∧ ∀ n, x.1.q.chg o P = some n →
      (DomainTagNumber.k, [n.rcm, n.pk]) ∈ D ∧ ((∃ u, IsChg o P X au vr y.b m u ∧ n = X.innN o P au vr u.psi 10 (y.b.A o) (X.mine o vr y.b.toHd m).1 ∧ Derived o P D n) ∨
      ∃ g, (Paid o P X D au vr x.1.q y.b g ∧ First o P X k vr y.b g) ∧ n = bat o g.l (X.cm o g) g.x (y.b.A o) (X.mine o vr y.b.toHd m).1 ∧ n.v.toNat = (x.1.q.display o P).cap) := by
    obtain ⟨⟨ok, t⟩, kc, _⟩ := lg x mx
    obtain ⟨l, _, ss⟩ := x
    obtain ⟨ea, ys, ⟨⟩⟩ := ea
    obtain ⟨ev, _, ld⟩ := t ea ys rfl
    obtain ⟨_, _, _, _, pr, ru⟩ := ok
    have kc := append_subset.1 kc
    subst ea ev
    obtain ⟨_, _, s, _, m, v⟩ := pressed c (cx c l.t) (H.body y my).1 ru pr kc.1 kc.2 (congrArg (Hd.m o P) hd)
    exact ⟨s, m, v.prs, fun n e => ⟨(v.fee n e).1, led c L (cx c l.t) (H.body y my).1 pr kc.1 kc.2 hd ld v.prs e⟩⟩
  have hon : HonV o P X D (fun b q v g => (∃ x ∈ Lg, (x.1.c.avk o d x.1.sd = au ∧ ∃ ys, x.2.1 = .inl ys) ∧ x.1.q = q) ∧ v = vr ∧ First o P X k vr b g) Fm (SgQ o ad 1 Ver D) Z au := fun y my lo hi s =>
    let ⟨x, mx, ks, a, b, e, f0⟩ := run my s
    ⟨_, _, ks, a, b, e, fun ea hd => ⟨fun n u => ⟨((f0 hd).1 n u).1, .inr ((two mx).elim (fun il => let ⟨_, _, _, f⟩ := one mx my ⟨ea, il⟩ hd; (f n u).2.imp (fun ⟨_, _, _, d⟩ => d)
      fun ⟨g, ⟨pd, fs⟩, u, _⟩ => ⟨_, g, _, ⟨pd, ⟨x, mx, ⟨ea, il⟩, rfl⟩, rfl, fs⟩, hd ▸ u⟩) fun w => .inl (w n u))⟩, (f0 hd).2⟩⟩
  have all : ∀ t, ∀ z ∈ Z, z.t = t → ∀ x ∈ Lg, (x.1.c.avk o d x.1.sd = au ∧ ∃ ys, x.2.1 = .inl ys) → x.1.q.hd = z.b.toHd → OwnO o P Hs X k au vr (rows ch) (z.t, z.b) ∧
      (∀ g, Paid o P X D au vr x.1.q z.b g → First o P X k vr z.b g → ∀ y ∈ X.sntI o P au vr (z.t, z.b) { g with j := 0 }, RcO o P Hs X k au vr (rows ch) (y.ft o)) ∧
      ∀ n, x.1.q.chg o P = some n → ∃ y, RcO o P Hs X k au vr (rows ch) (.hld z.t (y, atFee n z.b.fee.toNat)) ∧ (Derived o P D n ∨ y.hk = ChainCircuits.key o vr 3 1) := fun t => by
    induction t using Nat.strongRecOn with
    | _ t ih =>
    rintro z mz rfl x mx ea hd
    have mb : (z.t, z.b) ∈ rows ch := er ▸ mem_map_of_mem mz
    obtain ⟨s, m, pm, fe⟩ := one mx mz ea hd
    have ow : OwnO o P Hs X k au vr (rows ch) (z.t, z.b) := fun w u => by
      have tg : X.tagd o P au vr (zf x.1.q) x.1.q = true := let ⟨ys, e⟩ := ea.2; ((lg x mx).1.2 ea.1 ys e).2.1
      simp only [tagd, atZero, on, Bool.false_or, Bool.or_eq_true, any_eq_true, cks_cons on, Bool.and_eq_true, beq_iff_eq, contains_iff_mem, Option.mem_toList, marked, hd] at tg
      obtain ⟨y, my, e⟩ | ⟨ev, me, ⟨e4, n3, _⟩, n, mn, e5, e6, _⟩ := tg
      · obtain ⟨i, ei⟩ := getElem?_of_mem my
        refine .base (mem_append_left _ (mem_flatMap.2 ⟨(_, y, i), mem_ix.2 ⟨mb, mem_zipIdx_iff_getElem?.2 ei⟩, ?_⟩))
        rw [seedH, seedM_vw on, ite_eq_left (beq_iff_eq.2 e)]; exact mem_append_right _ u
      have kz := append_subset.1 fun _ v => (lg x mx).2.2 (mem_flatMap.2 ⟨ev, me, v⟩)
      simp only [howC, append_subset, batC, lnkC, cons_subset] at kz
      obtain ⟨i, ma, rfl, h0⟩ := s.2 n mn
      obtain ⟨hz, an⟩ := H.body z mz
      obtain ⟨y, my, lo, _, _, _, _, sg, r⟩ := H.baton c hz an ma kz.2.2 e4 e6
      obtain ⟨x', mx', _, dv, t0, e, f'⟩ := run my sg
      obtain ⟨ea', hd', _, n', en', kq, ps, vv⟩ := r _ _ _ dv t0 e
      obtain ⟨ma', sp⟩ := mem_filter.1 ma
      obtain ⟨_, _, pa⟩ := hz.ap ma'
      obtain ⟨r1, r2⟩ := c.two ((f' hd').1 n' en').1 ((cx (F := Fm) c z.t).ap_note pa.pos sp (.tail _ (.head _))) kq
      have nd : ¬ Derived o P D n' := fun ⟨K, kc, pk, t, nt, tg⟩ => by
        simp only [keyC, cons_subset] at kc
        have r2 := r2.trans (congrArg Note.pk e5)
        rw [pk, PK.pk, Safe.u_on on] at r2
        exact nt (c.tag tg ⟨_, kz.1.2.2.2.1, (c.two kc.1 kz.1.2.2.2.2.1 (c.two kc.2.2.1 kz.2.1.1 r2).1).2⟩)
      obtain ⟨K, rk, w⟩ := (ih _ lo y my rfl x' mx' ⟨ea', (two mx').resolve_right fun w => nd (w n' en')⟩ hd').2.2 n' en'
      have w := w.resolve_left nd
      have en : atFee n' y.b.fee.toNat = i.note o P := by
        show (⟨n'.pk, n'.psi, n'.rcm, (atFee n' _).v⟩ : Note W) = _
        rw [r1, r2, ps, vv]; rfl
      obtain ⟨x0, r', e⟩ | ⟨_, _, _, ⟨⟩⟩ := rcH_sound on (rcO_H (ms := ms) rk)
      cases x0 <;> cases e
      have mk := mk_of c (fun _ u => kr (mem_append_right _ (mem_flatMap.2 ⟨_, (lt.hld _ _ r').1, mem_append_left _ u⟩))) (lt.hld _ _ r').2.1 sp pa.pos (en ▸ (note_cm sp).symm)
      refine .next rk (mem_map_of_mem mb) (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 w, Bool.and_eq_true_iff.2 ⟨decide_eq_true lo, Bool.and_eq_true_iff.2 ⟨n3, beq_iff_eq.2 ?_⟩⟩⟩)
        (show _ ∈ (X.ownM o P au vr _).getD [] by rw [ownM_vw]; exact u)
      refine w0_hed.trans ?_
      rw [filed, head?_map, h0]; exact congrArg some ((word_of c H mz ma).2.trans (congrArg (Hs.Nf (val o) · _) mk))
    have st : ∀ g, Paid o P X D au vr x.1.q z.b g → First o P X k vr z.b g → ∀ y ∈ X.sntI o P au vr (z.t, z.b) { g with j := 0 }, RcO o P Hs X k au vr (rows ch) (y.ft o) := fun g h fs w u => by
      cases f : g.fat
      · obtain ⟨y, my, lo, _, _, g', hd', _, pd, ⟨⟨x', mx', ea', rfl⟩, ev, fs'⟩, _, r⟩ := downV c L H hon mz hd s h f
        have v := Bool.and_eq_true_iff.1 (r 0).1
        rw [ev] at pd; rw [on, Bool.false_or] at v
        refine .next ((ih _ lo y my rfl x' mx' ea' hd').2.1 g' pd fs' _ (.head _)) (mem_map_of_mem mb) (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨v.1, rfl⟩,
          Bool.and_eq_true_iff.2 ⟨decide_eq_true lo, lead_vw.trans v.2⟩⟩) ?_
        erw [next_vw on (x := .snt (y.t, y.b) { g' with j := 0 }) (hits_hit (au := au) (vr := vr) (r 0).1)]
        exact mem_map_of_mem (mem_flatMap.2 ⟨_, Option.mem_toList.2 (Option.filter_eq_some_iff.2 (r 0).symm), u⟩)
      · exact ow _ (.tail _ (mem_map_of_mem (mem_append_right _ (mem_flatMap.2 ⟨_, fs f, u⟩))))
    refine ⟨ow, st, fun n u => ?_⟩
    have t := (congrArg Prod.fst (cons.inj (s.1.chg n u).2.2.1).1).symm
    obtain ⟨_, b, u, w⟩ | ⟨g, ⟨p, f⟩, u, _⟩ := (fe n u).2
    · exact ⟨_, ow _ (.tail _ (mem_map.2 ⟨.hld z.t (_, atFee n z.b.fee.toNat), mem_append_left _ (mem_map_of_mem ((mem_kept on).2
        ⟨m, pm, congrArg Note.pk u, .inl ⟨_, b.1, .inr ⟨Prod.ext rfl (congrArg (atFee · _) u), t⟩⟩⟩)), rfl⟩)), .inl w⟩
    · exact ⟨_, st g p f (.hld z.t (X.batK o au vr g, atFee n z.b.fee.toNat)) (.tail _ (mem_map_of_mem ((mem_kept on).2 ⟨m, pm, (congrArg Note.pk u).trans (by
        rw [PK.pk, Safe.u_on on]; exact congrArg (o.H DomainTagNumber.pk [·, _]) (congrArg Lnk.h p.lnk.1)), .inr ⟨_, .head _, Prod.ext rfl (congrArg (atFee · _) u), t⟩⟩))), .inr rfl⟩
  refine ⟨fun y ys ss my ea chk ln dp ls ru pr b hb e => ?_, fun t y r b mb u c0 => ?_⟩
  · obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ hb)
    have kc := append_subset.1 (lg _ my).2.1
    have ev := ((lg _ my).1.2 ea ys rfl).1
    obtain ⟨rfl, hd, s, _, m, v⟩ := pressed c (cx c y.t) (H.body z mz).1 ru pr kc.1 kc.2 e
    obtain ⟨ow, st, fe⟩ := all _ z mz rfl _ my ⟨ea, ys, rfl⟩ hd
    rw [show y.c.avk o d y.sd = au from ea, show y.c.view o y.sd = vr from ev] at v
    refine ⟨ow _ (.head _), fun n u => (fe n u).imp fun _ => (·.1), fun x mx => (v.out x mx).imp (·.imp_right fun t => let ⟨_, u⟩ := v.chg on t
      ⟨_, ow _ (.tail _ (mem_map.2 ⟨.hld z.t _, mem_append_left _ (mem_map_of_mem u), rfl⟩))⟩) fun ⟨g, f, n, p⟩ => ⟨g, f, n, fun f => ?_, fun t => st g p (fun f => ?_) _ (.head _)⟩⟩
    · obtain ⟨a, _, u, _, _, _, _, me, pr⟩ := p.fat c hd f
      exact ⟨_, me, a, u, rfl, pr⟩
    · obtain ⟨⟨e, s⟩, me, a, u, ee, pr⟩ := t f
      dsimp only at ee; subst ee
      exact mem_filterMap.2 ⟨_, me, f ▸ out_entry L pr (congrArg Lnk.K p.lnk.1)⟩
  · obtain ⟨x0, r', e⟩ | ⟨_, _, _, ⟨⟩⟩ := rcH_sound on r
    cases x0 <;> cases e
    have m := (lt.hld t y r').1
    obtain ⟨z, mz, rfl, w, mw, _, v⟩ := spend_of c H er (xs := [y.1.nk, y.1.hd o, y.2.rcm, y.2.psi]) (fun _ v => kr (mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_right _ v⟩))) mb
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (rows_lt mb)))) (contains_iff_mem.2 (by simp only [wordF, keyF, PK.mkk, mkOf, Safe.u_on on] at u; exact u))
    simp only [cons.injEq, and_true] at v
    obtain ⟨_, _, lo, hi, _, sg, ru⟩ := Fam.authority c (H.body z mz).1 mw (fun _ v => kk (mem_append_left _ (mem_flatMap.2 ⟨_, m, v⟩))) (by
      rw [PK.pk, Safe.u_on on, v.1, v.2.1]; exact (sp_eq (o := o) on (mem_filter.1 mw).2 w.rho).1)
    rw [(found_sound on fl m).1] at sg ru
    obtain ⟨x, mx, _, dv, t0, e, _⟩ := run mz sg
    exact (all _ z mz rfl x mx ⟨(ru _ _ _ dv t0 e).1, c0 x mx (ru _ _ _ dv t0 e).1⟩ (ru _ _ _ dv t0 e).2.1).1
theorem tag_any (c : Cx o P D) (L : PS.Law o X.toPS) {Ver ad p} {Lg : List (Pf W)} (H : Fm.Ok (SgQ o ad 1 Ver D) D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch)
    (kr : readC o P X au vr Hs (Fm.N 0).nfC (ch.length / P.E + 1) (rows ch) ms ⊆ D) (kk : keysC o P Hs X au vr (rows ch) ms ⊆ D) (lt : Lit o P Hs X ms a ch au vr)
    (fl : Filed o a ch (ms.map (·.2))) (lg : ∀ x ∈ Lg, Pf.Tag X k au vr zf Fm d x ∧ x.calls X Fm d ⊆ D ∧ zC o P X au vr zf x.1.q ⊆ D) (pc : polQ o ad 1 p ⊆ D) (pa : p.au o ad = au)
    (n : ¬ Forged o P Ver Lg p (Z.map (·.b))) : AllOwn X k au vr (rows ch) ms Fm d Lg :=
  (tag_gen c L H er kr kk lt fl (fun x m => (lg x m).imp_left (·.imp_right fun t ea _ e => let ⟨a, b, _, u, v⟩ := t ea; ⟨a, b, Sum.inl.inj (u.symm.trans e) ▸ v⟩)) pc pa n).imp_right
    fun h t y r b m u _ => h t y r b m u fun x m ea => ((lg x m).1.2 ea).2.2.imp fun _ => (·.1)
variable (X Fm d ms zf) in
def tagC (ad : Nat) (Lg : List (Pf W)) (p : Quo W) (bl : List (Blk W)) (au vr : W) := sendC X ms Fm d ad Lg p bl au vr ++ Lg.flatMap (zC o P X au vr zf ·.1.q)
theorem tag_wit {ch : List (Blk W × List (Mt W))} {Ver ad D2 p} {Lg : List (Pf W)} (law : PS.Law o X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch)
    (fl : Filed o a (ch.map (·.1)) (ms.map (·.2))) (lg : ∀ x ∈ Lg, Pf.TagH X k au vr zf Fm d x) (pa : p.au o ad = au)
    (av : a.views = viewsM o P (ch.map (mb o))) (kc : tagC X ms zf Fm d ad Lg p (ch.map (·.1)) au vr ⊆ D) (w : WitClean Fm (SgQ o ad 1 Ver D) ch D D2) :
    AllOwn X k au vr (rows (ch.map (·.1))) ms Fm d Lg (∀ x ∈ Lg, x.1.c.avk o d x.1.sd = au → ∃ ys, x.2.1 = .inl ys) ∨ Forged o P Ver Lg p (Safe.bodies (ch.map (·.1))) := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  have er := rows_eq H zb
  have s0 := append_subset.1 kc; have s1 := append_subset.1 s0.1; have sb := append_subset.1 s1.1; have sc := append_subset.1 sb.1
  exact Classical.or_iff_not_imp_right.2 fun n => tag_gen (Fm := Fm.split _ nc2) c law H er sb.2 s1.2 (lit_any c H er av sb.2 fun m u => by simpa only [length_map] using mem_mintsT (mm m u)) fl
    (fun x m => ⟨lg x m, fun _ u => sc.1 (mem_flatMap.2 ⟨x, m, u⟩), fun _ u => s0.2 (mem_flatMap.2 ⟨x, m, u⟩)⟩) sc.2 pa (zb ▸ n)
theorem tagC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) {ad Lg p bl} : Tg (tagC X ms zf Fm d ad Lg p bl au vr) :=
  Tg_app.2 ⟨sendC_tg t, Tg_flat fun _ => Tg_flat fun _ => by unfold howC lnkC batC evC; tg⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES: any host, any inputs -/
theorem bytes_tag {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {X : FeePay W4} {ms : Ms W4} (law : PS.Law oK X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch) {d n : Nat} {au vr : W4} {zf}
    {Lg : List (Pf W4)} (lg : ∀ x ∈ Lg, Pf.TagH X n au vr zf FF d x) {p : Quo W4} (pa : p.au oK ad = au) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ tagC X ms zf FF d ad Lg p (ch.map (·.1)) au vr))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (AllOwn X n au vr (rows (ch.map (·.1))) ms FF d Lg (∀ x ∈ Lg, x.1.c.avk oK d x.1.sd = au → ∃ ys, x.2.1 = .inl ys) ∨ Forged oK P Ver Lg p (Safe.bodies (ch.map (·.1))))) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, tagC_tg (scQuad k)⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (tag_wit law mm (filed_of h.split.1.toNode.split.1.arch.2.2
      (by rw [map_map]; exact forall_mem_map.2 fun m u => mintsT_sub (m := (m.1, m.2.2)) (mm m u))) lg pa h.split.1.toNode.split.1.arch.2.1
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_tag
