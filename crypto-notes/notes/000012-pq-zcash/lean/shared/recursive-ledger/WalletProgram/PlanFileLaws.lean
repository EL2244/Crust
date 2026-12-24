import WalletProgram.VoidMeetRid
import WalletProgram.BlockPartLaw
import WalletProgram.NetGrounds
/-! LawP ins, form, lives, void, meet, rid on the recursive design. -/
variable [WalletNet.Prims]
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore LedgerRules.HushGames
/-- six fields of LawP -/
structure LawPQ {N : Net} {E : ConsentProgram.Env} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog) : Prop where
  ins : ∀ {g a k ch x ins pl co p}, (L.fn g).build a k ch x ins pl co = some p → (E.ins p).Perm (ins.map E.nid) ∧ ins ≠ []
  form : ∀ {g a k ch p sg fee an f w}, (L.fn g).prove a k ch p sg fee an = some f → E.is w f = true →
    N.txid (N.tx (L.form w)) = L.up (E.txid p)
  lives : ∀ p l, E.lives p (l + 1) = true → E.lives p l = true
  void : ∀ {g k c d} {q : E.Q}, U.host g k → U.plan k q.plan → U.ch (d ++ c) → (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).void q = true →
    L.up (E.txid q.plan) ∈ mined (d ++ c) → L.up (E.txid q.plan) ∈ mined c
  meet : ∀ {k p p' c i}, U.plan k p → U.plan k p' → U.ch c → i ∈ E.ins p → i ∈ E.ins p' → L.up (E.txid p) ∈ mined c → L.up (E.txid p') ∈ mined c → E.txid p = E.txid p'
  rid : ∀ {g g' k} {h : Host L g} {h' : Host L g'}, U.st ⟨g, h⟩ → U.st ⟨g', h'⟩ → ∀ q ∈ h.s.pend, ∀ y ∈ h'.s.pend, (E.sys.rid q = E.sys.rid y → q.rid = y.rid ∧ E.txid q.plan = E.txid y.plan) ∧
    (U.plan k q.plan → U.plan k y.plan → E.txid q.plan = E.txid y.plan → (E.ins q.plan).Perm (E.ins y.plan))
end LedgerRules.ConsentProgram
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.Safe LedgerRules.ChainCircuits.TransparentLane List
theorem dig_lim {c : Cf W Bytes} {B} {x : FixedLane.Sc} (h : (x.dig (c.lim B)).isSome) : x.dig (c.lim B) = x.dig c := by
  have m {t l w} (a : (c.lim B).P.h t l = some w) : c.P.h t l = some w := (Option.ite_none_right_eq_some.1 a).2
  have o : ∀ {l r}, Lane.hAll (Lane.hOut (c.lim B).P) l = some r → Lane.hAll (Lane.hOut c.P) l = some r := fun {l} => by
    induction l with
    | nil => exact id
    | cons _ _ i => intro r a; simp only [Lane.hAll, Option.bind_eq_some_iff] at a ⊢; obtain ⟨x, a, y, b, e⟩ := a; exact ⟨x, m a, y, i b, e⟩
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 h; rw [e]; symm; simp only [Sec.dig, Lane.hMu, Lane.muOf, Lane.hAll, Option.bind_some, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨_, ⟨_, a, _, c, _, d, _, f, g⟩, e⟩ := e; exact ⟨_, ⟨_, m a, _, o c, _, m d, _, m f, m g⟩, m e⟩
theorem order_sup {S} : ∀ n {l x}, x ∈ l → x ∈ OnceLinks.order S n l
  | 0, _, _, m => m
  | n + 1, l, x, m => by
    unfold OnceLinks.order; split; swap; exact m
    next e => exact (mem_cons.1 ((Lane.pick_perm e).symm.subset m)).elim (· ▸ .head _) fun m => .tail _ (order_sup n m)
variable (cf : Conf) (X : Xt) (st : Bool)
def gOf : List OnceLinks.Blk → List Gb | [] => [] | b :: c => (resK cf X c b, (cutG b.2.2).1) :: gOf c
def ysK (c : List OnceLinks.Blk) : List (Body W) := (nodeK cf X c).flatMap bodies
def tOf (y : Plan W) : Nat := if cf.d.nb y.q.hd.branch then (cf.d.up.map (·.1)).getD 0 else 0
variable (F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs) (sp : Nat → Bool)
def fileC (k : Ks) (q : (env cf st).Q) : OnceLinks.Cs := let p : Pl := q.plan
  ⟨p.plan.toList.flatMap fun y => (k[p.act.acct]?.toList.flatMap fun a => devC (F.N (tOf cf y)).sc a.au y.q) ++ (y.q.acts true).flatMap (Safe.noteC cf.d.o), [],
   p.sec.toList.flatMap fun s => cSec FixedLane.cz ((0, false, s), .z, 0), [.host "rid" [q.rid, p.txid cf]]⟩
def viewC (g : HushGames.Cfg (netW cf X)) (k : Ks) (c : List OnceLinks.Blk) : OnceLinks.Cs := { D := (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c).flatMap fun b => (scan cf k b.2).flatMap fun
  | .note i j n => k[i]?.toList.flatMap fun a => openC cf.d.o (a.pk cf.d j) n ++ (ysK cf X c).flatMap fun y => (F.N 0).nfC ((a.pk cf.d j).mkk cf.d.o cf.d.P n) y.x | _ => [] }
/-- the node's calls; the device's on each file; those that open each note read, on each chain -/
def planC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := .join (OnceLinks.nodeC F sp Y :: Y.st.flatMap fun s =>
  s.2.s.pend.map (fileC cf X st F ((s.2.s.core.map (·.k)).getD [])) ++ s.2.s.core.toList.flatMap fun k => Y.blk.map fun x => viewC cf X st F s.1 k.k (x.2.1 :: x.1))
structure FitP : Prop where
  (fit : Fit cf X) (tie : OnceLinks.Tie (setup cf X) F sp) (lane : LaneTies FixedLane.cz FixedLane.prim.H) (z : zero cf.d.o = .z) (h0 : cf.d.hi 0 = false)
variable {cf X st F sp}
theorem law_ins {g a k ch x ins pl co p} (h : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : (Pl.ins cf p).Perm (ins.map (Nt.id cf.d)) ∧ ins ≠ [] :=
  ⟨(build_sane h).2.1, (build_act (build_sane h).1).2.2.1⟩
theorem law_proved (f0 : Fit cf X) {g a k ch p sg fee an f w} (h : ((linkK cf X st).fn g).prove a k ch p sg fee an = some f) (i : isF w f = true) : ((formK cf w).tx (setup cf X)).id = Pl.txid cf p := by
  obtain ⟨-, -, ⟨_, -, b, v, rfl, -, e, -, t, -⟩ | ⟨-, x, _, rfl, -, -, t⟩⟩ := form_wire h i
  · show (((bodyOf cf.d v).map _).map fun y : Body W × _ => y.1.m cf.d.o X.b0.par).getD _ = _; erw [e]; rw [f0.b0]; exact t
  · exact t
theorem gOf_eq : ∀ c, (gOf cf X c).map (·.1) = OnceLinks.chOf (setup cf X) c ∧ (gOf cf X c).length = c.length ∧
    (gOf cf X c).map (·.l cf) = lblks cf.d.o cf.d.P (OnceLinks.lzOf c) (OnceLinks.chOf (setup cf X) c)
  | [] => ⟨rfl, rfl, rfl⟩ | _ :: c => have ⟨a, b, d⟩ := gOf_eq c; ⟨congrArg (_ :: ·) a, congrArg (· + 1) b, congrArg (_ :: ·) d⟩
theorem gOf_suf {r} : ∀ {c}, r <:+ gOf cf X c → ∃ c', c' <:+ c ∧ r = gOf cf X c'
  | [], e => ⟨[], nil_suffix, eq_nil_of_suffix_nil e⟩ | _ :: _, e => (suffix_cons_iff.1 e).elim (⟨_, suffix_refl _, ·⟩) fun e => have ⟨x, a, b⟩ := gOf_suf e; ⟨x, a.trans (suffix_cons ..), b⟩
theorem gOf_app {c} : ∀ d, ∃ N, gOf cf X (d ++ c) = N ++ gOf cf X c | [] => ⟨[], rfl⟩ | _ :: d => (gOf_app d).elim fun _ e => ⟨_ :: _, congrArg (_ :: ·) e⟩
variable (t : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs} (s : (planC cf X st F sp Y).Sub a) (g : OnceLinks.Good (setup cf X) a)
theorem ch_low : ∀ {d c}, U.ch (d ++ c) → U.ch c | [], _, h => h | _ :: _, _, h => ch_low h.2
include t
theorem planC_wf (Y) : (planC cf X st F sp Y).Wf (setup cf X) := by
  have tg {l : List (Safe.Call W)} (h : Tg l) : ∀ x ∈ l, x.1 < 64 ∨ 128 ≤ x.1 ∧ x.1 < 512 := fun y m => (h y m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩
  refine .join (forall_mem_cons.2 ⟨OnceLinks.nodeC_wf t.tie Y, fun x m => ?_⟩)
  obtain ⟨_, -, m⟩ := mem_flatMap.1 m; rcases mem_append.1 m with m | m
  · obtain ⟨_, -, rfl⟩ := mem_map.1 m
    exact ⟨tg (Tg_flat fun _ => Tg_app.2 ⟨Tg_flat fun _ => devC_tg (t.tie.tg _).a _ _, Tg_flat fun _ => by unfold Safe.noteC cmC; tg⟩), nofun,
      fun y m => Nat.lt_trans (Sm_flat (fun _ => sm_sec _) y m) (by decide), forall_mem_singleton.2 rfl⟩
  · obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 m
    refine ⟨tg (Tg_flat fun _ => Tg_flat fun x => ?_), nofun, nofun, nofun⟩; cases x; swap; exact Tg_nil
    exact Tg_flat fun _ => Tg_app.2 ⟨by unfold openC cmC; tg, Tg_flat fun _ => (t.tie.tg 0).nf _ _⟩
/-- the games' txids of a block are those of its bodies and sections -/
theorem has_iff {b c w sg B x} (d : OnceLinks.Gd (setup cf X) w sg (b :: c)) (u : U.ch (b :: c)) : x ∈ (OnceLinks.txsOf (setup cf X) b).map (·.id) ↔ Gb.has cf (FixedLane.cz.lim B) (resK cf X c b, (cutG b.2.2).1) x := by
  obtain ⟨l, e, q⟩ := OnceLinks.bodies_eq t.tie d; have q : OnceLinks.bodies (setup cf X) b = bodies (resK cf X c b).1 := q.trans (by cases e; rfl)
  have mm (y : Body W) : y.m cf.d.o X.b0.par = y.m cf.d.o cf.d.P := by rw [t.fit.b0]; rfl
  refine ⟨fun m => ?_, fun h => ?_⟩
  · obtain ⟨y, m', rfl⟩ := mem_map.1 m; obtain n | n := mem_append.1 (OnceLinks.order_sub _ m') <;> obtain ⟨z, v, rfl⟩ := mem_map.1 n
    · exact .inl ⟨_, q ▸ (of_mem_zip (a := z.1) (b := z.2) v).1, (mm _).symm⟩
    · exact .inr ⟨z, v, rfl⟩
  · obtain ⟨_, A⟩ := block_ok (y := (_, _, _)) t.lane.on ((took t.fit u).2.2 _ _ rfl).lane; have A := A.tie; simp only [ChainCircuits.Reads.tie, Bool.and_eq_true, beq_iff_eq] at A
    rcases h with ⟨y, m, rfl⟩ | ⟨z, m, rfl⟩
    · rw [← q] at m; obtain ⟨j, l, rfl⟩ := getElem_of_mem m
      have l' : j < (readB FixedLane.cz (cutG b.2.2).1).1.length := by rw [q] at l; exact Nat.lt_of_lt_of_eq l ((length_map ..).trans ((length_map ..).symm.trans A.1.1.symm))
      exact mem_map.2 ⟨_, order_sup _ (mem_append_left _ (mem_map_of_mem (mem_iff_getElem.2 ⟨j, by rw [length_zip]; exact Nat.lt_min.2 ⟨l, l'⟩, getElem_zip⟩))), mm _⟩
    · exact mem_map.2 ⟨_, order_sup _ (mem_append_right _ (mem_map_of_mem m)), rfl⟩
include s g in
theorem clean : Clean cf (FixedLane.cz.lim a.B) a.D :=
  ⟨⟨g.nc, t.tie.num, t.fit.ok _⟩, ⟨t.lane.on, lim_nc t.lane g.ncL⟩, t.z, rfl, fun _ _ => exp_mono (F.N 0).toSound,
    fun _ _ _ h => by obtain ⟨m, -, rfl⟩ := lim_val t.lane h; rw [W4.ofNat_toNat]; exact ⟨W4.toNat_lt _, fun x u e => nomatch g.same _ (OnceLinks.Cs.pool (.inl u)) _ (OnceLinks.Cs.lane m) _ rfl (congrArg some e) rfl⟩⟩
include i s g
theorem firm {k p} (h : U.plan k p) : Firm cf (FixedLane.cz.lim a.B) a.D p := by
  obtain ⟨_, h, u, ⟨c, v, rfl⟩, ⟨q, m, rfl⟩, _, _, _, _, _, _, _, b⟩ := h; have f := build_firm (cf := cf.for _ _) b; replace f : Pl.firm cf c.k q.plan = true := f.1
  have z : (fileC cf X st F c.k q).Sub a := s.of_join (.tail _ (mem_flatMap.2 ⟨_, i.st u, mem_append_left _ (by rw [Option.mem_def.1 v]; exact mem_map_of_mem m)⟩))
  have cx := (clean t s g).cx; have zd := z.D; have zb := z.B; simp only [fileC] at zd zb; generalize (q.plan : Pl) = p at f zd zb ⊢
  simp only [Pl.firm, Bool.and_eq_true, Bool.or_eq_true, Option.all_eq_true, Option.any_eq_true, any_eq_true, beq_iff_eq, bne_iff_ne] at f
  refine ⟨fun y w => ?_, fun x w => ?_, fun n => ?_⟩
  · obtain ⟨⟨⟨f1, f2⟩, f3⟩, k, f4, f5⟩ := f.2 y w; rw [Option.mem_def.1 w, f4] at zd; simp only [Option.toList_some, flatMap_singleton, append_subset] at zd
    have e : (cf.of y).P = F.at' (tOf cf y) := by
      rw [← t.tie.par, t.fit.par]; refine congrArg (fun c => (cf.d.sel c).P) ?_; have := t.h0; unfold tOf; split <;> rename_i n; rw [n]; unfold Dial.nb at n; unfold Dial.hi; cases e : cf.d.up <;> simp_all; simp_all
    obtain ⟨_, f5⟩ := Option.isSome_iff_exists.1 f5; rw [e] at f5; have c' : Cx cf.d.o _ a.D := ⟨g.nc, t.tie.num, F.ok (tOf cf y)⟩
    refine ⟨⟨_, _, cx.dev c' (c'.sign f5 zd.1).2.2⟩, f1, f2, ?_, fun n m => ⟨_, zd.2 (mem_flatMap.2 ⟨n, m, mem_cons_self⟩), rfl⟩⟩
    cases e : p.sec; simpa [e] using f3; exact (f.1.1 _ e).2 y w
  · have := f.1.1 x w; have e := (sec_lim (c := FixedLane.cz) (x := ((0, false, x), .z, 0)) fun _ m => zb (mem_flatMap.2 ⟨x, Option.mem_toList.2 w, m⟩)).1
    exact ⟨e, e ▸ this.1.1.1, this.1.1.2, this.1.2⟩
  · obtain ⟨x, w, e⟩ := f.1.2.resolve_left (by simp [n]); exact ⟨x, w, by simpa [ids] using e⟩
theorem gr {b c} (u : U.ch (b :: c)) : ∃ G lk w sg, Gr cf (FixedLane.cz.lim a.B) a.D G lk (gOf cf X (b :: c)) ∧ (G.N 0).nfC = (F.N 0).nfC ∧ OnceLinks.Gd (setup cf X) w sg (b :: c) := by
  have k := clean t s g; obtain ⟨⟨_, _, v, o⟩, h⟩ := id u; have s' := s.of_join (.head _)
  obtain ⟨w, sg, -, d, l, fr, -⟩ := OnceLinks.grounds t.tie t.lane i s' g h v o; obtain ⟨lk, ok⟩ := OnceLinks.oks t.tie d g.nc g.nc2 l fr
  have bl := (s'.of_join (mem_map_of_mem (i.blk v))).B; have R := (OnceLinks.lane (Sh := []) t.tie t.lane d bl (nil_subset _) g.ncL).1.run.1
  have R := (run_lim R fun _ m => bl (mem_append_left _ (mem_append_left _ m))).1
  generalize OnceLinks.SgB _ _ _ _ = Sg at ok; obtain ⟨_, _, _, _, ⟨P⟩, _⟩ := X; cases t.fit.b0; erw [← (gOf_eq _).2.2] at R
  refine ⟨(OnceLinks.mix _ F sp).split a.D2 g.nc2, lk, w, sg, ⟨⟨Sg, fun r e => (gOf_suf e).elim fun r' q => by rw [q.2]; unfold lvs; rw [(gOf_eq r').1]; exact ⟨_, _, ok r' q.1⟩⟩, fun x r e y m => ?_, ⟨_, R⟩, fun x m y n => dig_lim ?_⟩, ?_, d⟩
  · obtain ⟨_ | ⟨b, c⟩, ⟨p, e'⟩, q⟩ := gOf_suf e <;> cases q; have u := ch_low (e' ▸ u); obtain ⟨cs, n, T⟩ := took t.fit u; obtain ⟨z, mz, rfl⟩ := mem_map.1 m
    rw [nodeK, map_cons, (addM_kept (T _ _ rfl).nz).1] at cs; generalize (OnceLinks.state _ _).1 = s' at cs; cases cs with | cons cs ap => ?_
    have l := (idx_le (fun _ => t.fit.ok _) cs).1; simp only [length_map, (took t.fit u.2).2.1] at l
    have k := ((apply_iff (t.fit.ok _)).1 ap).2.1 z mz; simp only [ChainCircuits.St.cks, forall_mem_cons, decide_eq_true_eq, l, Bool.or_eq_true, beq_iff_eq] at k
    rw [(gOf_eq c).2.1]; refine ⟨k.2.2.2.2.1, k.2.2.2.2.2.1, fun h => ?_⟩
    have b := k.2.2.2.1; simp only [h] at b; rw [b]; unfold Dial.hi at h; unfold Dial.nb; cases e : cf.d.up <;> simp_all
  · have := run_whole k.lk.on R _ (mem_map_of_mem m) y n; simp only [whole, Bool.and_eq_true] at this; exact this.1.1
  · rfl
theorem mined_has {c x} (u : U.ch c) (m : x ∈ mined (N := netW cf X) c) : ∃ b r, b :: r <:+ c ∧ x ∈ (OnceLinks.txsOf (setup cf X) b).map (·.id) ∧ Gb.has cf (FixedLane.cz.lim a.B) (resK cf X r b, (cutG b.2.2).1) x := by
  obtain ⟨b, v, n⟩ := mem_flatMap.1 m; obtain ⟨p, r, rfl⟩ := append_of_mem v; obtain ⟨_, _, _, _, -, -, d⟩ := gr t i s g (ch_low u)
  exact ⟨b, r, suffix_append .., n, (has_iff t d (ch_low u)).1 n⟩
theorem law_meet {k p p' c x} (h : U.plan k p) (h' : U.plan k p') (u : U.ch c) (m : x ∈ Pl.ins cf p) (m' : x ∈ Pl.ins cf p') (v : Pl.txid cf p ∈ mined (N := netW cf X) c)
    (v' : Pl.txid cf p' ∈ mined (N := netW cf X) c) : Pl.txid cf p = Pl.txid cf p' := by
  obtain _ | ⟨b, c⟩ := c; cases v
  have mm {b' r} (e : b' :: r <:+ b :: c) : (resK cf X r b', (cutG b'.2.2).1) ∈ gOf cf X (b :: c) := by obtain ⟨p, e⟩ := e; obtain ⟨_, q⟩ := gOf_app (cf := cf) (X := X) (c := b' :: r) p; rw [← e, q]; exact mem_append_right _ mem_cons_self
  obtain ⟨_, _, _, _, G, -⟩ := gr t i s g u; obtain ⟨_, _, e, -, w⟩ := mined_has t i s g u v; obtain ⟨_, _, e', -, w'⟩ := mined_has t i s g u v'
  exact meet_g (clean t s g) G (mm e) (mm e') (firm t i s g h) (firm t i s g h') w w' m m'
theorem law_rid {c c' k} {h : ConsentProgram.Host (linkK cf X st) c} {h' : ConsentProgram.Host (linkK cf X st) c'} (u : U.st ⟨c, h⟩) (u' : U.st ⟨c', h'⟩) : ∀ q ∈ h.s.pend, ∀ y ∈ h'.s.pend,
    ((env cf st).sys.rid q = (env cf st).sys.rid y → q.rid = y.rid ∧ Pl.txid cf q.plan = Pl.txid cf y.plan) ∧
    (U.plan k q.plan → U.plan k y.plan → Pl.txid cf q.plan = Pl.txid cf y.plan → (Pl.ins cf q.plan).Perm (Pl.ins cf y.plan)) := fun q m y n => by
  have z {c} {h : ConsentProgram.Host (linkK cf X st) c} (u : U.st ⟨c, h⟩) {q} (m : q ∈ h.s.pend) : OnceLinks.Call.host "rid" [q.rid, Pl.txid cf q.plan] ∈ a.list :=
    mem_append_right _ ((s.of_join (.tail _ (mem_flatMap.2 ⟨_, i.st u, mem_append_left _ (mem_map_of_mem m)⟩))).X mem_cons_self)
  exact ⟨fun e => by simpa using OnceLinks.Call.host.inj (g.same _ (z u m) _ (z u' n) _ rfl (congrArg some e) rfl), fun a b e => .of_eq (same_ins (clean t s g) (firm t i s g a) (firm t i s g b) e)⟩
/-- what the View keeps of a chain is in the chain -/
theorem kept_true {e k} : ∀ {c}, U.ch c → (∀ b ∈ ConsentProgram.chOf (linkK cf X st) (readK cf X st) e c, ((∀ x ∈ txids b.2, x ∈ mined (N := netW cf X) c) ∧ ∀ y ∈ b.2.blk.flatten, y.1.n ≠ 0 → y.1.m cf.d.o cf.d.P ∈ txids b.2) ∧
      Keeps (cf.for e.grp e.born) k (ysK cf X c) (((gOf cf X c).map (·.l cf)).flatMap (TransparentLane.reads (FixedLane.cz.lim a.B)).ins) (mined (N := netW cf X) c) b.2) ∧
    ∀ y ∈ ysK cf X c, (∃ l ∈ lvs cf (gOf cf X c), y.leaves ⊆ l) ∧ (y.pairs = [] ∨ ∃ b ∈ gOf cf X c, y ∈ bodies b.1.1)
  | [], _ => ⟨nofun, nofun⟩
  | b :: c, u => by
    obtain ⟨p, q⟩ := kept_true (e := e) (k := k) u.2; obtain ⟨_, _, _, _, G, -, d⟩ := gr t i s g u; have T := (took t.fit u).2.2 _ _ rfl; obtain ⟨_, R⟩ := G.run
    have hs {x} (h) : x ∈ mined (N := netW cf X) (b :: c) := mem_append_left _ ((has_iff (B := a.B) t d u).2 h)
    refine ⟨forall_mem_cons.2 ⟨?_, fun z m => ?_⟩, forall_mem_append.2 ⟨fun y m => ?_, fun y m => ?_⟩⟩
    · show ((∀ x ∈ txids ((readK cf X st).blk e c b), _) ∧ ∀ y ∈ ((readK cf X st).blk e c b).blk.flatten, _ → _ ∈ txids ((readK cf X st).blk e c b)) ∧ Keeps _ _ _ _ _ ((readK cf X st).blk e c b); rw [blk_eq]; dsimp only; split; exact ⟨⟨nofun, nofun⟩, fun _ _ _ m => by simp [scan, notes, coins, scanK] at m, nofun, nofun, nofun⟩
      generalize eb : map (map fun y : Body W × Nat × W => if st then (y.1, y.2.1, W4.z) else y) _ = B
      have bb : bodies B = bodies (resK cf X c b).1 := by rw [← eb]; cases st <;> simp [bodies, ← map_flatten, Function.comp_def]
      have nz : ∀ y ∈ B.flatten, y.1.n ≠ 0 := fun y m => let ⟨z, a, b⟩ := mem_map.1 (bb ▸ mem_map_of_mem m : y.1 ∈ bodies _); b ▸ T.nz z a
      have fr : ∀ w ∈ FixedLane.wire ⟨b.2.2.toArray⟩, ∀ x ∈ w.free, dig x ∈ mined (N := netW cf X) (b :: c) := fun w m x n => hs (.inr ⟨(w.y, false, x), by
        rw [FixedLane.wire, ba_list] at m; unfold readB; rw [show Cf.dec _ _ = some w from m]; exact mem_append_left _ (mem_map_of_mem n), rfl⟩)
      cases R with | cons _ R => ?_
      have un : (unm (addM cf.d.o B (resK cf X c b).2 ⟨b.2.2.toArray⟩)).1 = B := congrArg (·.1) (addM_kept (d := cf.d) nz).1
      refine ⟨⟨fun x m => ?_, fun y m n => ?_⟩, keeps_keep (by rw [addM_b bb]; exact subset_append_left ..) (fun _ m => mem_append_left _ ((spent_true (c := FixedLane.cz.lim a.B) (y := Gb.l cf (resK cf X c b, (cutG b.2.2).1)) t.lane.on rfl (congrArg (fun x => (cutG x).1) (ba_list _).symm) R).1 m)) fr⟩
      swap
      · obtain ⟨z, v, f⟩ := mem_map.1 ((addM_bodies (d := cf.d) nz).1 ▸ mem_filter.2 ⟨mem_map_of_mem m, bne_iff_ne.2 n⟩ : y.1 ∈ bodies B); rw [← un] at v
        obtain ⟨j, l⟩ := mem_iff_getElem?.1 (show _ ∈ (netK cf.d).heads _ from mem_map_of_mem v)
        exact mem_append_left _ (mem_map.2 ⟨_, mem_append_left _ (mem_map_of_mem (mem_zipIdx_iff_getElem?.2 (show _ = some (_, j).1 from l))), f ▸ rfl⟩)
      obtain ⟨z, v, rfl⟩ := mem_map.1 ((mem_append.1 m).resolve_right nofun); rcases mem_append.1 v with v | v <;> obtain ⟨z, w, rfl⟩ := mem_map.1 v
      · obtain ⟨y, n, f⟩ := mem_map.1 (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 w)); erw [un] at n
        exact hs (.inl ⟨y.1, bb ▸ mem_map_of_mem n, congrArg (·.txid) f⟩)
      · obtain ⟨y, n, f⟩ := mem_flatMap.1 w; exact fr y (Option.mem_toList.1 n) z f
    · obtain ⟨⟨v, v'⟩, w⟩ := p z m; have up : ysK cf X c ⊆ ysK cf X (b :: c) := subset_append_right ..
      exact ⟨⟨fun x n => mem_append_right _ (v x n), v'⟩, fun a j n m => let ⟨k, a, b, y, c, d⟩ := w.scan a j n m; ⟨k, a, b, y, up c, d⟩, fun y m => let ⟨z, a, b⟩ := w.hit y m; ⟨z, up a, b⟩,
        fun x n => .inr (mem_append_right _ (v x n)), fun _ n => mem_append_right _ (w.spent n)⟩
    · have K := addM_kept (d := cf.d) (ms := (resK cf X c b).2) (lb := ⟨b.2.2.toArray⟩) T.nz; obtain ⟨z, n, rfl⟩ := mem_map.1 m
      refine ⟨⟨_, mem_map_of_mem (mem_reverse.2 mem_cons_self), fun x v => ?_⟩, ?_⟩
      · have := (K.2.1.2 x).1 (mem_flatMap.2 ⟨z, n, v⟩); rw [K.1] at this; exact this
      · unfold addM at n; split at n; exact .inr ⟨_, mem_cons_self, mem_map_of_mem n⟩
        rw [flatten_append] at n; rcases mem_append.1 n with n | n; exact .inr ⟨_, mem_cons_self, mem_map_of_mem n⟩
        rw [flatten_singleton] at n; obtain ⟨_, -, rfl⟩ := mem_map.1 n; exact .inl rfl
    · obtain ⟨⟨l, v, w⟩, z⟩ := q y m; obtain ⟨x, v', rfl⟩ := mem_map.1 v
      exact ⟨⟨_, mem_map_of_mem (mem_reverse.2 (mem_cons_of_mem _ (mem_reverse.1 v'))), w⟩, z.imp_right fun ⟨b, a, c⟩ => ⟨b, mem_cons_of_mem _ a, c⟩⟩
theorem law_void {e k c d} {q : (env cf st).Q} (h : U.host e k) (p : U.plan k q.plan) (u : U.ch (d ++ c))
    (v : (viewOf (S := ((linkK cf X st).env e).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) e k c)).void q = true) (m : Pl.txid cf q.plan ∈ mined (N := netW cf X) (d ++ c)) :
    Pl.txid cf q.plan ∈ mined (N := netW cf X) c := by
  obtain ⟨kt, ys⟩ := kept_true t i s g (e := e) (k := k) (ch_low u)
  have th : ∀ {L : Ch (env (cf.for e.grp e.born) st).sys}, ∀ b ∈ thinCh (S := (env (cf.for e.grp e.born) st).sys) k (thin cf k) L, ∃ z ∈ L, ∃ xs, b.2 = thin (cf.for e.grp e.born) k xs z.2 := fun {L} => by
    induction L with
    | nil => nofun
    | cons _ _ ih => exact forall_mem_cons.2 ⟨⟨_, mem_cons_self, _, rfl⟩, fun b m => let ⟨z, a, b⟩ := ih b m; ⟨z, mem_cons_of_mem _ a, b⟩⟩
  replace kt : ∀ b ∈ ConsentProgram.keptOf (linkK cf X st) (readK cf X st) e k c, (∀ x ∈ txids b.2, x ∈ mined (N := netW cf X) c) ∧ Keeps (cf.for e.grp e.born) k (ysK cf X c) (((gOf cf X c).map (·.l cf)).flatMap (TransparentLane.reads (FixedLane.cz.lim a.B)).ins) (mined (N := netW cf X) c) b.2 := by
    unfold ConsentProgram.keptOf; split; swap; exact fun b m => ⟨(kt b m).1.1, (kt b m).2⟩
    intro b m; obtain ⟨z, n, _, f⟩ := th b m; rw [f]; exact ⟨fun x w => (kt z n).1.1 x ((thin_ids w).elim id fun ⟨y, a, b, e⟩ => e ▸ (kt z n).1.2 y a b), (kt z n).2.thin _ (kt z n).1.2⟩
  rcases void_gone (cf := cf.for e.grp e.born) (st := st) (fun b m => (kt b m).2) v with ⟨b, n, w⟩ | w; exact (kt b n).1 _ w
  unfold mined at m; rw [flatMap_append] at m; refine (mem_append.1 m).resolve_left fun m => ?_
  obtain ⟨b, n, m'⟩ := mem_flatMap.1 m; obtain ⟨d1, d2, rfl⟩ := append_of_mem n; rw [append_assoc] at u; have u' := ch_low u; obtain ⟨_, _, _, _, G, nf, gd⟩ := gr t i s g u'
  obtain ⟨N, f⟩ := gOf_app (cf := cf) (X := X) (c := c) d2; erw [gOf, f] at G
  have ln := kept_len (cf := cf) (X := X) (st := st) (g := e) (k := k) c; rw [length_map, ← (gOf_eq (cf := cf) (X := X) c).2.1] at ln; erw [ln] at w
  refine void_g (clean t s g) G (firm t i s g p) w ys (fun y j x ⟨l, a1, z, a2, a3⟩ => ?_) ((has_iff t gd u').1 m')
  obtain ⟨_, hs, ⟨cr, hc, rfl⟩, -⟩ := h; obtain _ | ⟨b, c⟩ := c; cases st <;> cases a2
  obtain ⟨⟨_, _, bl, -⟩, -⟩ := ch_low (d := _ :: d2) u'
  have := (s.of_join (.tail _ (mem_flatMap.2 ⟨_, i.st hs, mem_append_right _ (mem_flatMap.2 ⟨cr, Option.mem_toList.2 hc, mem_map_of_mem (i.blk bl)⟩)⟩))).D
  have := append_subset.1 fun _ m => this (mem_flatMap.2 ⟨z, a2, mem_flatMap.2 ⟨_, a3, mem_flatMap.2 ⟨y, Option.mem_toList.2 a1, m⟩⟩⟩)
  exact ⟨this.1, fun y m _ n => this.2 (mem_flatMap.2 ⟨y, m, nf ▸ n⟩)⟩
omit i s g
theorem lawP_gives : OnceLinks.Gives (fun _ => planC cf X st F sp) fun _ => ConsentProgram.LawPQ (linkK cf X st) (readK cf X st) := ⟨fun _ => planC_wf t, fun G ms _ _ s g => have i := of_in G ms
  ⟨law_ins, law_proved t.fit, lives_anti, law_void t i s g, law_meet t i s g, law_rid t i s g⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawP_gives
