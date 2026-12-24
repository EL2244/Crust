import WalletProgram.HeldSentThin
import PaymentPages.SentLaw
import WalletProgram.LineKnowledge
/-! LawT on linkK: texts and Sent records. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits
variable {S : Setup}
theorem allN_of {k e g} : ∀ {c}, e ∈ evs (N := net S) c → g ∈ raw S k e.1.length e.2.2 → g ∈ allN S k c
  | _ :: _, m, u => (mem_append.1 m).elim (fun m => by obtain ⟨x, v, rfl⟩ := mem_map.1 (mem_reverse.1 m); exact mem_append_right _ (mem_flatMap.2 ⟨x, v, u⟩)) fun m => mem_append_left _ (allN_of m u)
theorem look {α β} {f : α → W4} {g : α → β} {r x} : ∀ {l : List α}, (l.map (fun a => (f a, g a)) ++ r).lookup x = ((l.find? (f · == x)).map g <|> r.lookup x)
  | [] => by simp | a :: l => by by_cases h : x = f a; simp [h]; simp [lookup_cons, beq_false_of_ne h, beq_false_of_ne (Ne.symm h), look (l := l)]
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} {ks : Ks} {c : List OnceLinks.Blk} {g : HushGames.Cfg (netW cf X)} {a : OnceLinks.Cs} (t : FitH cf X F sp)
theorem view_ch {S : Sys} {k} {L : Ch S} : (viewOf k L).chain = L.map (·.2) := by rw [viewOf_eq]
theorem gotL_mint {y g i v} {q : Lane.Out Nat} (n : y.n = 0) (e : mintRow y = (q.d + 2 ^ 96 * q.kind, i, .ofNat q.w, v)) (l : q.d < 2 ^ 96 ∧ q.w < 2 ^ 256) :
    gotL cf y g = ⟨false, g.nt.cm cf.d.o, [(lnW q, g.nt.v.toNat, if g.j < 2 ^ 127 then g.text else [])]⟩ := by
  have z {a b c} (x : a = q.kind) (y : b = q.d) (w : c = q.w) : lnW ⟨a, 0, b, c⟩ = lnW q := by subst x y w; unfold lnW; with_reducible rfl
  unfold gotL; rw [if_neg (by simp [n])]; exact congrArg (fun f => Ln.mk false _ [(f, _, _)]) (z (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; exact W4.toNat_ofNat l.2))
theorem lfp_eq {q} : OnceLinks.lfp (setup cf X) q = lnW q := by rw [OnceLinks.lfp, lnW]
include t
theorem got_raw {b B} (s : Shp cf X c b B) {k : AK} {l} : (∃ y ∈ B.blk.flatten, ∃ g ∈ got cf k y.1, g.nt.v ≠ 0 ∧ gotL cf y.1 g = l) ↔
    ∃ x ∈ OnceLinks.txsOf (setup cf X) b, ∃ g ∈ OnceLinks.raw (setup cf X) k.key c.length x, let i := (OnceLinks.nI (setup cf X) k.key g).1; ⟨false, i.id, [i.to]⟩ = l := by
  have ml {x m g} (u : x ∈ OnceLinks.txsOf (setup cf X) b) (v : m ∈ OnceLinks.Tx.rows (setup cf X) x) (z : m.2.kind ≠ 0) := gotL_mint (cf := cf) (g := g) rfl (got_mint t s (k := k) u v z).2.1 ((s.real x u).2.1 m v).2
  have bl {x y g} (u : x ∈ OnceLinks.txsOf (setup cf X) b) (v : y ∈ OnceLinks.Tx.body x) : gotL cf y g = ⟨false, g.nt.cm cf.d.o, [(g.fp, g.nt.v.toNat, if g.j < 2 ^ 127 then g.text else [])]⟩ := by rw [gotL, if_pos (bne_iff_ne.2 ((s.real x u).1 y v).1)]
  simp only [OnceLinks.raw, OnceLinks.nI, lfp_eq, mem_flatMap (l := Option.toList _), mem_filter, mem_append, mem_filterMap, Option.mem_toList, Option.map_eq_some_iff, Option.filter_eq_some_iff (o := OnceLinks.Key.mint ..), bne_iff_ne]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, u, g, v, z, rfl⟩; obtain ⟨x, p, r | ⟨m, m1, m2, r⟩⟩ := (s.bd _).1 (mem_map_of_mem u)
    · rw [got_body t s p r] at v; obtain ⟨_, -, w⟩ := mem_flatMap.1 (mem_eraseDups.1 v); have w := Vs.scan_sound (t.tie.par _ ▸ (F.ok _).on) w
      exact ⟨x, p, g, ⟨.inl ⟨_, r, v, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 w.1, contains_iff_mem.2 w.2⟩⟩, z⟩, (bl p r).symm⟩
    · have M := got_mint t s (k := k) p m1 m2; rw [r, M.1] at v; rw [r, ml p m1 m2]; refine ⟨x, p, { g with fp := lnW m.2 }, ⟨.inr ⟨m, m1, g, ⟨Option.mem_toList.1 v, M.2.2⟩, ?_⟩, z⟩, ?_⟩ <;> with_reducible rfl
  · rintro ⟨x, p, _, ⟨⟨y, r, v, w⟩ | ⟨m, m1, g, ⟨v, -⟩, rfl⟩, z⟩, rfl⟩
    · obtain ⟨y, u, rfl⟩ := mem_map.1 ((s.bd _).2 ⟨x, p, .inl r⟩); exact ⟨y, u, _, got_body t s p r ▸ v, z, bl p r⟩
    · have k1 : m.2.kind ≠ 0 := by have := eq_of_beq (Option.filter_eq_some_iff.1 v).2; omega
      obtain ⟨y, u, q⟩ := mem_map.1 ((s.bd _).2 ⟨x, p, .inr ⟨m, m1, k1, rfl⟩⟩); exact ⟨y, u, g, by rw [q, (got_mint t s p m1 k1).1, v]; exact .head _, z, q ▸ ml p m1 k1⟩
variable (nl : NC FixedLane.prim.H (zero cf.d.o) (a.B.map toW)) (h : Has cf X st F g ks a c)
include nl h
theorem log_iff {x} : let ch : List Bk := (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c).map (·.2)
    (x ∈ ch.flatMap fun b => (if b.found.isSome then b else thin cf ks (ch.flatMap (scan cf ks)) b).log) ↔ ∃ b r, b :: r <:+ c ∧ ¬(st && r.length < g.born) = true ∧ x ∈ (thin cf ks (xsK cf X st ks c g r) (rdK cf X st g r b).2).log := by
  dsimp only; rw [flatMap_map, mem_flatMap]; simp only [kept_iff t nl h]
  refine ⟨fun ⟨_, ⟨b, r, s, e⟩, m⟩ => ⟨b, r, s, ?_⟩, fun ⟨b, r, s, _, m⟩ => ⟨_, ⟨b, r, s, rfl⟩, ?_⟩⟩ <;> cases st
  · subst e; rw [if_neg (by erw [(h.shp s nofun).fd]; nofun), ConsentProgram.keptOf, ch_eq] at m; exact ⟨nofun, m⟩
  · subst e; refine ⟨fun z => ?_, m⟩; rw [rdK, blk_eq] at m; dsimp only at m; rw [if_pos z] at m; simp [thin, lines, Bk.pairs] at m
  · rwa [if_neg (by erw [(h.shp s nofun).fd]; nofun), ConsentProgram.keptOf, ch_eq]
  · exact m
theorem held_eq : (viewOf (S := ((linkK cf X st).env g).sys) ks (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c)).held = (viewOf ks (chG (N := netW cf X) (rdK cf X st g) c)).held := by
  rw [ConsentProgram.keptOf, ch_eq]; cases st; rfl; exact congrArg (filter _) (thin_box (law_thin g ks) (vtie t nl h).late)
theorem law_got (B : ConsentProgram.Born (readK cf X st) g ks c) (uq : ∀ k ∈ ks, ((OnceLinks.allN (setup cf X) k.key c).map (·.nt.cm cf.d.o)).Nodup) : let v := viewOf (S := ((linkK cf X st).env g).sys) ks (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c)
    ∀ y ∈ ks.map AK.key, ∀ e ∈ HushGames.credit (N := netW cf X) y g.born c, (linesK cf X ks (v.held.map (·.x)) v.chain).lookup e.1.id = some [e.1.to] := fun y m e u => by
  have V := vtie t nl h; have dn := t.lane.num.2; rw [(born_to B _ m).eq.1, credit0] at u; obtain ⟨i, p⟩ := getElem?_of_mem m; obtain ⟨k, mk, rfl⟩ := mem_map.1 m
  obtain ⟨x, u', ex⟩ := mem_map.1 ((box_eq (V.cl _ m) (OnceLinks.tie dn h.led (h.kc k mk))).sub' (mem_map_of_mem u)); obtain ⟨x1, x2⟩ := mem_filter.1 u'; obtain ⟨n, w, r⟩ := V.held2 B p x1 (by simpa using x2)
  have ⟨_, _, _, r1, r2, r3⟩ := r; rw [held_eq t nl h, ← ex, linesK, OnceLinks.look]; obtain ⟨n', f⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨_, mem_map_of_mem (f := (·.x)) w, beq_iff_eq.2 r1.symm⟩ : (find? (Nt.id cf.d · == x.1.id) _).isSome)
  obtain ⟨e', w', rfl⟩ := mem_map.1 (mem_of_find?_eq_some f); rw [f]; have f1 := find?_some f
  cases nd_inj (g := fun e : HostCore.Ent ((linkK cf X st).env g).sys => Nt.id cf.d e.x) (by rw [viewOf_eq]; exact (filter_sublist.map _).nodup (box_nd _)) w' w ((eq_of_beq f1).trans r1)
  refine congrArg some ?_; generalize n.x = n at r1 r2 r3; cases n; swap; exact congrArg ([·]) r2.symm
  obtain ⟨d, d1, y, y1, rfl⟩ | ⟨_, q, -⟩ := OnceLinks.fnd_cases x1; swap; cases q.symm.trans r3
  rw [view_ch]; dsimp only; have lg x := log_iff (x := x) t nl h; dsimp only at lg; generalize flatMap _ _ = L at lg ⊢; obtain ⟨s, d2⟩ := mem_evs.1 d1
  have nb (z : (st && d.1.length < g.born) = true) : False := let ⟨_, u, _⟩ := V.s2 B s p ⟨_, d2, mem_append_left _ (mem_map_of_mem y1)⟩; ne_nil_of_mem u (blank z).1
  obtain ⟨b, b1, g1, b2, b3, b4⟩ := (got_raw t (h.shp s nb)).2 ⟨_, d2, y, OnceLinks.nt_raw y1, rfl⟩
  obtain ⟨l, f⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨_, (lg _).2 ⟨_, _, s, nb, mem_append_left _ (mem_flatMap.2 ⟨k, mk, mem_flatMap.2 ⟨b, b1, mem_map.2 ⟨g1, mem_filter.2 ⟨b2, bne_iff_ne.2 b3⟩, b4⟩⟩⟩)⟩, by simp⟩ :
    (L.find? fun l => !l.sent && l.id == (OnceLinks.nI (setup cf X) k.key y).1.id).isSome)
  rw [← r1, f]; have f2 := find?_some f; replace f2 := Bool.and_eq_true_iff.1 f2; obtain ⟨b', r', s', nb', o⟩ := (lg _).1 (mem_of_find?_eq_some f); rcases mem_append.1 o with o | o; swap
  · obtain ⟨_, -, o⟩ := mem_filterMap.1 o; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 o; cases f2.1
  obtain ⟨k', mk', o⟩ := mem_flatMap.1 o; obtain ⟨_, o1, o⟩ := mem_flatMap.1 o; obtain ⟨_, o2, o3⟩ := mem_map.1 o; have o2 := mem_filter.1 o2
  obtain ⟨x', p', y', q', rfl⟩ := (got_raw t (h.shp s' nb')).1 ⟨_, o1, _, o2.1, bne_iff_ne.1 o2.2, o3⟩; have ev : (r', b', x') ∈ evs (N := netW cf X) c := mem_evs.2 ⟨s', p'⟩; have e := eq_of_beq f2.2
  cases HushGames.pw_all (R := fun a b : AK => a.au = b.au → a = b) (fun _ _ h e => (h e.symm).symm) (fun _ _ => rfl) (h.ap.imp fun A e => (A.1 e).elim) mk' mk (OnceLinks.bind dn h.led (h.kc _ mk') (h.kc _ mk) ev q' d1 (OnceLinks.nt_raw y1) e).1
  cases nd_inj (uq k mk) (OnceLinks.allN_of ev q') (OnceLinks.allN_of d1 (OnceLinks.nt_raw y1)) e; rfl
/-- the line of a spend is what some own account that spent it reads as sent -/
theorem law_sent (B : ConsentProgram.Born (readK cf X st) g ks c) : let v := viewOf (S := ((linkK cf X st).env g).sys) ks (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c)
    ∀ x ∈ (spentK cf ks v.chain).map (·.1), ∃ k ∈ ks, x ∈ spentBy (N := netW cf X) k.key 0 c ∧ ∃ e ∈ evs (N := netW cf X) c, e.2.2.id = x ∧ (∀ y ∈ e.2.2.body, (cf.d.sel (cf.d.nb y.branch)).P = (OnceLinks.br (setup cf X) e.1.length).par) ∧
      (linesK cf X ks (v.held.map (·.x)) v.chain).lookup x = some (sentL cf k e.2.2.body (e.2.2.sec.toList.flatMap (·.2.2.outs))) := fun x m => by
  have V := vtie t nl h; have dn := t.lane.num.2; have sb x k (u : k ∈ ks) := spent_iff (x := x) (OnceLinks.clean dn h.led (h.kc k u)) (OnceLinks.tie dn h.led (h.kc k u))
  rw [held_eq t nl h]; rw [view_ch] at m ⊢; obtain ⟨y, p, m⟩ := (sent_iff t nl h B).1 m; obtain ⟨k, mk, rfl⟩ := mem_map.1 p; obtain ⟨e, e1, rfl, x, x1, x2⟩ := (sb _ k mk).1 m
  have pd {b r u n j x} (r' : RK cf ks j x n) : (match (generalizing := false) n with | .coin _ e => (OnceLinks.Tx.ins u).contains e.id | x => u.body.any fun t => hitN cf ks [[(t, 0, .z)]] x) = OnceLinks.hX (setup cf X) (r, b, u) x.2 := by
    obtain ⟨k, q, rfl, -, -, f⟩ := r'; rw [f]; cases n; exact congrArg (Option.any · u.body) (funext fun _ => hit_one q); rfl
  rw [linesK, OnceLinks.look, find?_eq_none.2, ← append_nil (map _ (filter _ _)), OnceLinks.look]; swap
  · refine forall_mem_map.2 fun n w f => ?_; obtain ⟨_, _, z, q, ⟨_, -, -, z1, -⟩, z2, -⟩ := V.held1 B w; have f := z1.trans (eq_of_beq f); obtain ⟨k', mk', rfl⟩ := mem_map.1 (mem_of_getElem? q)
    rcases OnceLinks.fnd_cases z2 with ⟨_, d1, _, d2, rfl⟩ | ⟨_, -, d1, -, d2⟩
    · exact (h.led.txid e e1).1 ((show Note.cm _ _ = e.2.2.id from f) ▸ (OnceLinks.raw_ok dn h.led (h.kc _ mk') d1 (OnceLinks.nt_raw d2)).2.2.1)
    · exact (h.led.txid e e1).2 _ (OnceLinks.coin_in d2) (d1.symm.trans f)
  dsimp only; have lg x := log_iff (x := x) t nl h; dsimp only at lg; generalize flatMap _ _ = L at lg ⊢; obtain ⟨nb, w⟩ := hit_kept t nl h B e1 p x1 x2; have s := (mem_evs.1 e1).1; have S := h.shp s nb
  obtain ⟨u, u1, u2, n, n1, _, _, n2, n3⟩ := (thin_iff S fun n m => let ⟨i, _, x, _, r, _⟩ := xs_fnd t nl h s n m; ⟨i, x, r⟩).1 w; have pr := (S.pr _).2 ⟨u, u1, hit_plain S u1 n3, rfl⟩
  obtain ⟨n', f⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := fun | .coin _ e => u.ins.contains e.id | x => u.body.any fun t => hitN cf ks [[(t, 0, .z)]] x)).2 ⟨n, n1, (pd n2).trans n3⟩); obtain ⟨_, _, _, -, ⟨k', k1, rfl, -⟩, -⟩ := xs_fnd t nl h s n' (mem_of_find?_eq_some f)
  obtain ⟨l, f⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨_, mem_filter.2 ⟨(lg _).2 ⟨_, _, s, nb, mem_append_right _ (mem_filterMap.2 ⟨_, mem_filter.2 ⟨pr, (mem_filter.1 (thin_own S u1 n1 n2 n3 (of_mem_zip pr).2 rfl rfl)).2⟩,
    Option.map_eq_some_iff.2 ⟨k', Option.bind_eq_some_iff.2 ⟨n', f, k1⟩, rfl⟩⟩)⟩, rfl⟩, beq_iff_eq.2 u2⟩ : ((L.filter (·.sent)).find? (·.id == e.2.2.id)).isSome)
  erw [f]; obtain ⟨o, o'⟩ := mem_filter.1 (mem_of_find?_eq_some f); obtain ⟨b', r', s', nb', o⟩ := (lg _).1 o; rcases mem_append.1 o with o | o
  · obtain ⟨_, -, o⟩ := mem_flatMap.1 o; obtain ⟨_, -, o⟩ := mem_flatMap.1 o; obtain ⟨_, -, rfl⟩ := mem_map.1 o; cases o'
  obtain ⟨_, o1, o2⟩ := mem_filterMap.1 o; obtain ⟨q, o3, rfl⟩ := Option.map_eq_some_iff.1 o2; obtain ⟨z, o4, o5⟩ := Option.bind_eq_some_iff.1 o3; have S' := h.shp s' nb'
  obtain ⟨u', v1, -, rfl⟩ := (S'.pr _).1 (mem_filter.1 o1).1; obtain ⟨_, _, x', z1, z2, z3⟩ := xs_fnd t nl h s' z (mem_of_find?_eq_some o4); have ev : (r', b', u') ∈ evs (N := netW cf X) c := mem_evs.2 ⟨s', v1⟩
  have ⟨_, _, z4, _⟩ := z2; rw [← z4, getElem?_map, o5] at z1; cases z1; have i := find?_some f; replace i := eq_of_beq i; have o6 := find?_some o4
  exact ⟨q, mem_of_getElem? o5, (sb _ q (mem_of_getElem? o5)).2 ⟨_, ev, i, x', z3, (pd z2).symm.trans o6⟩, _, ev, i, fun y v => ((S'.real _ v1).1 y v).2.1, rfl⟩
omit nl h
variable (cf X st F sp) in
def toldC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := .join (heldC cf X st F sp Y :: Y.blk.flatMap fun x => Y.st.flatMap fun s => s.2.s.core.toList.flatMap fun k =>
  (show Ks from k.k).map fun a => { D := OnceLinks.chainC _ a.key (OnceLinks.mix _ F sp) (x.2.1 :: x.1) })
theorem told_gives (pg : OnceLinks.PgOk (setup cf X)) {fs} (sl : OnceLinks.Gives (P := (linkK cf X st).prog) fs OnceLinks.SentLaw) :
    OnceLinks.Gives (fun G Y => .join [toldC cf X st F sp Y, fs G Y]) fun G U => ConsentProgram.LawT (readK cf X st) U G := by
  refine ⟨fun G Y => .join (forall_mem_cons.2 ⟨.join (forall_mem_cons.2 ⟨heldC_wf t _, forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ =>
    OnceLinks.wf_of t.tie (OnceLinks.chain_tg t.tie.tg) nofun nofun rfl⟩), forall_mem_singleton.2 (sl.1 G Y)⟩), fun G ms a w s gd => ?_⟩
  have i := of_in G ms; have s0 := s.of_join (.head _); have s1 := s0.of_join (.head _); have sn : OnceLinks.SentLaw G (.of G ms) := sl.2 G ms a w (s.of_join (.tail _ (.head _))) gd
  refine ⟨fun {g k c} h u B z => ?_, fun {g k c} h u B hon x m => ?_⟩ <;> obtain _ | ⟨b, c⟩ := c; exact absurd rfl z; swap; · cases st <;> cases m
  · refine law_got t gd.ncL (has t i s1 gd h u) B fun y m => ?_
    obtain ⟨⟨_, _, v, o⟩, u'⟩ := id u; obtain ⟨w, sg, d, -, -, z⟩ := OnceLinks.gd_of u' v o; obtain ⟨H, h1, ⟨k, h2, rfl⟩, -⟩ := h
    have b1 x r (e : x :: r <:+ b :: c) := s1.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩); have l := (b1 _ _ (suffix_refl _)).B
    let Gr := OnceLinks.ground (Sh := []) t.tie d gd.nc gd.nc2 (fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩) t.lane.1 l (nil_subset _) gd.ncL
    exact OnceLinks.all_nodup Gr pg.la (OnceLinks.mints_ok pg.lo Gr fun _ u => l (mem_append_left _ (mem_append_left _ u)))
      (s0.of_join (.tail _ (mem_flatMap.2 ⟨_, i.blk v, mem_flatMap.2 ⟨_, i.st h1, mem_flatMap.2 ⟨k, Option.mem_toList.2 h2, mem_map_of_mem m⟩⟩⟩))).D
  · obtain ⟨y, my, p, e, e1, rfl, e2, e3⟩ := law_sent t gd.ncL (has t i s1 gd h u) B x m; have my := mem_map_of_mem (f := AK.key) my; have e1 := mem_evs.1 e1
    refine ⟨_, my, p, fun _ _ z _ dr ab sr => ⟨_, e3, .trans (.of_eq ?_) (sn (suf_ch u e1.1) (hon _ my) e1.2 dr sr ab)⟩⟩
    rw [sentL, filter_filter, OnceLinks.sentOf]; simp only [Bool.and_self, OnceLinks.Key.coin, key_z]; congr 2
    exact flatMap_congr fun t v => by rw [OnceLinks.sentP, ← e2 t (Option.mem_toList.1 v)]; rfl
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.told_gives
