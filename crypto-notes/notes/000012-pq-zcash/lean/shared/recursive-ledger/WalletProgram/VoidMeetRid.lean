import WalletProgram.PlanReleaseTies
import LedgerRules.SafeNode
/-! void, meet, rid on a witnessed chain with its lane run, off collisions among listed calls (D pool, c lane). -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Safe LedgerRules.ChainCircuits.TransparentLane List
variable (cf : Conf)
abbrev P0 : Par := (cf.d.sel false).P
abbrev Gb := (Blk W × List (Mt W)) × Bytes      -- bundles, mints, inner lane bytes
def Gb.l (g : Gb) : LBlk W := (g.2, g.1.1.heads cf.d.o cf.d.P, g.1.2)
def lvs (r : List Gb) := leavesM ((r.map (·.1)).map (Fam.mb cf.d.o))
variable (c : Cf W Bytes) (D : List (Safe.Call W))
/-- c: the lane limited to listed calls -/
structure Clean : Prop where
  (cx : Cx cf.d.o (P0 cf) D) (lk : LOk c) (z : zero cf.d.o = .z) (dn : c.dn = W4.ofNat) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b)
  sep : ∀ t l i, c.P.h t l = some i → i < 2 ^ 256 ∧ ∀ x ∈ D, cf.d.o.H x.1 x.2 ≠ .ofNat i
structure Gr (F : Fam cf.d.o (P0 cf) cf.d.hs) (lk : Nat → Look W) (ch : List Gb) : Prop where
  ok : ∃ Sg, ∀ r, r <:+ ch → ∃ vs M, F.Ok Sg D (lvs cf r) vs (F.mkZ lk (r.map (·.1))) M
  nat : ∀ g r, g :: r <:+ ch → ∀ y ∈ bodies g.1.1, (y.till = 0 ∨ r.length ≤ y.till.toNat) ∧ r.length ≤ cf.d.hs.exp y.x.toNat ∧ (cf.d.hi r.length = true → cf.d.nb y.branch = true)
  run : ∃ s, (laneBuilt cf.d.o c).Run (ch.map (·.l cf)) s
  same : ∀ g ∈ ch, ∀ x ∈ (TransparentLane.reads c).secs (g.l cf), x.1.2.2.dig c = x.1.2.2.dig FixedLane.cz
/-- a built file whose calls are listed -/
structure Firm (p : Pl) : Prop where
  pool : ∀ y ∈ p.plan, (∃ au ks, Dev cf.d.o (P0 cf) D au y.q ks) ∧ (∃ x ∈ y.q.cells, x.x1 = y.dr.x1) ∧ (y.q.lo = 0 ∧ y.q.cells.length = y.q.hd.As.length) ∧ y.q.hd.lane = (p.sec.map dig).getD .z ∧
    ∀ n ∈ y.q.acts true, ∃ x ∈ D, cf.d.o.H x.1 x.2 = n.cm cf.d.o
  sec : ∀ s ∈ p.sec, s.dig c = s.dig FixedLane.cz ∧ (s.dig c).isSome ∧ s.exp ≠ 0 ∧ dig s ≠ .z
  free : p.plan = none → ∃ s ∈ p.sec, ids s ≠ []
def Gb.has (g : Gb) (i : W) : Prop := (∃ y ∈ bodies g.1.1, y.m cf.d.o cf.d.P = i) ∨ ∃ x ∈ (readB c g.2).2, dig x.2.2 = i
variable {cf c D} {F lk ch} (k : Clean cf c D)
theorem run_low {o} : ∀ {a b s}, (laneBuilt o c).Run (a ++ b) s → ∃ t, (laneBuilt o c).Run b t | [], _, _, h => ⟨_, h⟩ | _ :: _, _, _, .cons h _ => run_low h
theorem mkZ_app {o : Ops W} {P Hs} {F : Fam o P Hs} {lk b} : ∀ a, ∃ Z, F.mkZ lk (a ++ b) = F.mkZ lk b ++ Z
  | [] => ⟨[], (append_nil _).symm⟩ | _ :: a => (mkZ_app a).elim fun _ e => ⟨_, by rw [cons_append, Fam.mkZ, e, append_assoc]⟩
theorem Gr.low (G : Gr cf c D F lk ch) {r} (h : r <:+ ch) : Gr cf c D F lk r :=
  ⟨G.ok.imp fun _ u x v => u x (v.trans h), fun g x v => G.nat g x (v.trans h), by obtain ⟨a, rfl⟩ := h; obtain ⟨_, u⟩ := G.run; rw [map_append] at u; exact run_low u, fun g m => G.same g (h.subset m)⟩
theorem pw {α} {R : α → α → Prop} (s : ∀ a b, R a b → R b a) {l a b} (h : Pairwise R l) (x : a ∈ l) (y : b ∈ l) (n : a ≠ b) : R a b := by
  induction h with
  | nil => cases x
  | cons u _ i => rcases mem_cons.1 x with rfl | x' <;> rcases mem_cons.1 y with rfl | y'; exact absurd rfl n; exact u _ y'; exact s _ _ (u _ x'); exact i x' y'
include k
theorem dig_val {s : FixedLane.Sc} (e : s.dig c = s.dig FixedLane.cz) (h : (s.dig c).isSome) : ∃ i, s.dig c = some i ∧ dig s = .ofNat i ∧ i < 2 ^ 256 ∧ ∀ x ∈ D, cf.d.o.H x.1 x.2 ≠ dig s := by
  obtain ⟨i, u⟩ := Option.isSome_iff_exists.1 h; obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 u
  have w : dig s = .ofNat i := by rw [dig, Sec.head, ← e, u]; rfl
  exact ⟨i, u, w, w ▸ k.sep _ _ _ v⟩
theorem dig_eq {s t : FixedLane.Sc} (e : s.dig c = s.dig FixedLane.cz) (h : (s.dig c).isSome) (e' : t.dig c = t.dig FixedLane.cz) (h' : (t.dig c).isSome) (q : dig s = dig t) : s.dig c = t.dig c := by
  obtain ⟨i, a, b, l, -⟩ := dig_val k e h; obtain ⟨j, a', b', l', -⟩ := dig_val k e' h'
  rw [a, a', ← W4.toNat_ofNat l, ← b, q, b', W4.toNat_ofNat l']
theorem m_val {h : ChainCircuits.Hd W} (u : mC cf.d.o h ⊆ D) : ∃ x ∈ D, cf.d.o.H x.1 x.2 = h.m cf.d.o cf.d.P :=
  ⟨_, u mem_cons_self, show _ = h.m cf.d.o (P0 cf) by simp only [Hd.m, uN_on k.cx.ok.on, u_on k.cx.ok.on]⟩
/-- one txid, one set of inputs -/
theorem same_ins {p p' : Pl} (a : Firm cf c D p) (b : Firm cf c D p') (e : p.txid cf = p'.txid cf) : p.ins cf = p'.ins cf := by
  have sc (u : (p.sec.map dig).getD .z = (p'.sec.map dig).getD .z) : p.sec.map ids = p'.sec.map ids := by
    cases s : p.sec <;> cases t : p'.sec <;> simp only [s, t, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at u ⊢
    · exact absurd u.symm (b.sec _ t).2.2.2
    · exact absurd u (a.sec _ s).2.2.2
    · have x := a.sec _ s; have y := b.sec _ t; obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 x.2.1
      exact congrArg some (dig_binds k.lk.nc v (dig_eq k x.1 x.2.1 y.1 y.2.1 u ▸ v)).2.2.2.1
  have cr {p p' : Pl} (a : Firm cf c D p) (b : Firm cf c D p') {y} (s : p.plan = some y) (t : p'.plan = none) : y.q.hd.m cf.d.o cf.d.P ≠ (p'.sec.map dig).getD .z := fun e => by
    obtain ⟨z, u, -⟩ := b.free t; obtain ⟨⟨_, _, dv⟩, -⟩ := a.pool y s; obtain ⟨x, m, v⟩ := m_val k dv.hd.1; obtain ⟨_, -, -, -, w⟩ := dig_val k (b.sec z u).1 (b.sec z u).2.1
    rw [u] at e; exact w x m (v.trans e)
  have fin (q : Pl) : q.sec.toList.flatMap (·.ins.map (coinW ·.id)) = (q.sec.map ids).toList.flatMap (·.map coinW) := by cases q.sec <;> simp [ids]
  unfold Pl.txid at e; unfold Pl.ins; rw [fin, fin]; cases s : p.plan <;> cases t : p'.plan <;> simp only [s, t] at e
  · rw [sc e]
  · exact absurd e.symm (cr b a t s)
  · exact absurd e (cr a b s t)
  · obtain ⟨⟨_, ks, d⟩, -, l, n, -⟩ := a.pool _ s; obtain ⟨⟨_, ks', d'⟩, -, l', n', -⟩ := b.pool _ t; have h := k.cx.hd d.hd.1 d'.hd.1 d.hd.2 d'.hd.2 e
    rw [sc (n.symm.trans (h ▸ n'))]; simp only [Option.toList_some, flatMap_singleton, d.ins, d'.ins, flatMap_def (f := ks), flatMap_def (f := ks')]; congr 4
    refine ext_getElem (by simp [l.2, l'.2, h]) fun i u v => ?_; rw [length_map] at u v
    obtain ⟨⟨_, x, y, -⟩, -⟩ := d.cell i _ (getElem?_eq_getElem u); obtain ⟨⟨_, x', y', -⟩, -⟩ := d'.cell i _ (getElem?_eq_getElem v)
    rw [l.1, h] at x; rw [l'.1] at x'; simpa using (k.cx.copn y y' (Option.some.inj (x.symm.trans x'))).2.1
theorem id_val (G : Gr cf c D F lk ch) {i} (m : i ∈ (ch.map (·.l cf)).flatMap (TransparentLane.reads c).ins) : i < 2 ^ 256 ∧ ∀ x ∈ D, cf.d.o.H x.1 x.2 ≠ .ofNat i := by
  obtain ⟨_, h⟩ := G.run; obtain ⟨y, u, m⟩ := mem_flatMap.1 m; obtain ⟨x, v, m⟩ := mem_flatMap.1 m
  obtain ⟨_, _, _, -, -, _, -, _, -, _, e, _, -, -, -, rfl, ⟨_, _, _, f, -⟩, -⟩ := (laneBuilt_paid k.lk.on k.lk.nc h (suffix_refl _)).1.sig y u x v i m
  exact k.sep _ _ _ f
/-- the tip holds p's txid: its body, witnessed, and its section -/
theorem tip_has {g r p} (G : Gr cf c D F lk (g :: r)) (a : Firm cf c D p) (h : g.has cf c (p.txid cf)) :
    (∀ y ∈ p.plan, ∃ z Z2 Z3, F.mkZ lk ((g :: r).map (·.1)) = F.mkZ lk (r.map (·.1)) ++ Z2 ++ z :: Z3 ∧ z.b ∈ bodies g.1.1 ∧ y.q.hd = z.b.toHd) ∧
    ∀ s ∈ p.sec, ∃ x ∈ (TransparentLane.reads c).secs (g.l cf), (x.1.2.1 = false ∧ x.1.2.2.dig c = s.dig c) ∧ x.2.1 = p.txid cf := by
  obtain ⟨_, R⟩ := G.run; obtain ⟨_, O⟩ := G.ok; obtain ⟨_, _, O⟩ := O _ (suffix_refl _)
  have wh x (m : x ∈ (TransparentLane.reads c).secs (g.l cf)) : (x.1.2.2.dig c).isSome ∧ (TransparentLane.reads c).dig x.1 = dig x.1.2.2 := by
    have := run_whole k.lk.on R _ mem_cons_self x m; simp only [whole, Bool.and_eq_true] at this
    exact ⟨this.1.1, by show c.dn _ = _; rw [k.dn, G.same g mem_cons_self x m]; rfl⟩
  have wz {y} (m : y ∈ bodies g.1.1) : ∃ z Z2 Z3, F.mkZ lk ((g :: r).map (·.1)) = F.mkZ lk (r.map (·.1)) ++ Z2 ++ z :: Z3 ∧ z.b = y ∧ mC cf.d.o y.toHd ⊆ D ∧ y.short = true := by
    obtain ⟨t, u, rfl⟩ := mem_map.1 m; obtain ⟨Z2, Z3, e⟩ := append_of_mem (show _ ∈ blkZ cf.d.o (F.at' (r.map (·.1)).length) (g.1.1, lk (r.map (·.1)).length, 0) (r.map (·.1)).length from mem_map_of_mem u)
    have e : F.mkZ lk ((g :: r).map (·.1)) = _ := (congrArg (_ ++ ·) e).trans (append_assoc ..).symm
    have b := (O.body _ (e ▸ mem_append_right _ mem_cons_self)).1; exact ⟨_, _, _, e, rfl, mC_sub b.hd, b.short⟩
  unfold Pl.txid at h ⊢; rcases h with ⟨y, m, e⟩ | ⟨x, m, e⟩
  · obtain ⟨z, Z2, Z3, q, rfl, u, v⟩ := wz m; cases s : p.plan <;> simp only [s] at e ⊢
    · obtain ⟨t, w, -⟩ := a.free s; obtain ⟨x, i, j⟩ := m_val k u; obtain ⟨_, -, -, -, n⟩ := dig_val k (a.sec t w).1 (a.sec t w).2.1
      rw [w] at e; exact absurd (j.trans e) (n x i)
    · obtain ⟨⟨_, _, d⟩, -, -, n, -⟩ := a.pool _ s; have h := k.cx.hd d.hd.1 u d.hd.2 v e.symm
      refine ⟨fun _ w => by cases w; exact ⟨z, _, _, q, m, h⟩, fun t w => ?_⟩; rw [w, h] at n; obtain ⟨b, i, j⟩ := mem_map.1 m; have f := a.sec t w
      rw [← e, ← j]; rw [← j] at n
      exact tied_lands k.lk R mem_cons_self (mem_map_of_mem i) (fun q => f.2.2.2 (n.symm.trans (q.trans k.z))) fun x m q => dig_eq k (G.same g mem_cons_self x m) (wh x m).1 f.1 f.2.1 ((wh x m).2.symm.trans (q.symm.trans n))
  · have m' : (x, (TransparentLane.reads c).dig x, (0 : Int)) ∈ (TransparentLane.reads c).secs (g.l cf) := mem_append_right _ (mem_map_of_mem m)
    have sm := G.same g mem_cons_self _ m'; have w := wh _ m'; cases s : p.plan <;> simp only [s] at e ⊢
    · refine ⟨nofun, fun t u => ?_⟩; have f := a.sec t u; rw [u] at e ⊢; have q := dig_eq k sm w.1 f.1 f.2.1 e; refine ⟨_, m', ⟨?_, q⟩, w.2.trans e⟩
      obtain ⟨_, v, n⟩ := a.free s; cases u.symm.trans v; obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 w.1; have := (dig_binds k.lk.nc v (q ▸ v)).2.2.2.1
      unfold readB at m; cases d : c.dec g.2 <;> simp only [d] at m; cases m
      rcases mem_append.1 m with m | m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl; cases mem_singleton.1 m; exact absurd this.symm n
    · obtain ⟨⟨_, _, d⟩, -⟩ := a.pool _ s; obtain ⟨y, i, j⟩ := m_val k d.hd.1; obtain ⟨_, -, -, -, n⟩ := dig_val k sm w.1; exact absurd (j.trans e.symm) (n y i)
theorem ins_cases {p : Pl} {i} (m : i ∈ p.ins cf) : (∃ y ∈ p.plan, i ∈ (y.q.acts true).map (·.cm cf.d.o)) ∨ ∃ s ∈ p.sec, ∃ j ∈ ids s, i = .ofNat j :=
  (mem_append.1 m).imp (fun m => let ⟨y, a, b⟩ := mem_flatMap.1 m; ⟨y, Option.mem_toList.1 a, b⟩) fun m => let ⟨s, a, b⟩ := mem_flatMap.1 m; let ⟨_, u, v⟩ := mem_map.1 b
    ⟨s, Option.mem_toList.1 a, _, mem_map_of_mem u, v.symm⟩
theorem in_chain {g p} (G : Gr cf c D F lk ch) (m : g ∈ ch) (a : Firm cf c D p) (h : g.has cf c (p.txid cf)) :
    (∀ y ∈ p.plan, ∃ z ∈ F.mkZ lk (ch.map (·.1)), p.txid cf = z.b.m cf.d.o cf.d.P ∧ ∀ i ∈ (y.q.acts true).map (·.cm cf.d.o), i ∈ F.sig.roots z) ∧
    ∀ s ∈ p.sec, ∃ x ∈ (ch.map (·.l cf)).flatMap (TransparentLane.reads c).secs, ids x.1.2.2 = ids s ∧ x.2.1 = p.txid cf := by
  obtain ⟨N, r, rfl⟩ := append_of_mem m; obtain ⟨u, v⟩ := tip_has k (G.low (suffix_append ..)) a h; refine ⟨fun y w => ?_, fun s w => ?_⟩
  · obtain ⟨z, _, _, e, -, hd⟩ := u y w; obtain ⟨_, O⟩ := G.ok; obtain ⟨_, _, O⟩ := O _ (suffix_refl _); obtain ⟨⟨_, _, d⟩, -⟩ := a.pool y w
    have mz : z ∈ F.mkZ lk ((N ++ g :: r).map (·.1)) := by rw [map_append]; obtain ⟨_, q⟩ := mkZ_app (F := F) (lk := lk) (b := (g :: r).map (·.1)) (N.map (·.1)); rw [q, e]; simp
    refine ⟨z, mz, by simp only [Pl.txid, Option.mem_def.1 w, hd], fun i b => ?_⟩; obtain ⟨n, j, rfl⟩ := mem_map.1 b
    obtain ⟨t, j', rfl⟩ := mem_map.1 (((Fam.cx k.cx z.t).shown (O.body z mz).1 ((Fam.cx k.cx z.t).dev k.cx d) hd).inz.subset j)
    exact mem_append_left _ (mem_map.2 ⟨t, j', (note_cm (mem_filter.1 j').2).symm⟩)
  · obtain ⟨x, b, ⟨-, e⟩, t⟩ := v s w; obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 (a.sec s w).2.1
    exact ⟨x, mem_flatMap.2 ⟨_, mem_map_of_mem m, b⟩, (dig_binds k.lk.nc (e ▸ q) q).2.2.2.1, t⟩
/-- MEET: two files on a chain that share a note or coin have the same txid -/
theorem meet_g {g g' p p' i} (G : Gr cf c D F lk ch) (m : g ∈ ch) (m' : g' ∈ ch) (a : Firm cf c D p) (a' : Firm cf c D p') (h : g.has cf c (p.txid cf)) (h' : g'.has cf c (p'.txid cf))
    (u : i ∈ p.ins cf) (u' : i ∈ p'.ins cf) : p.txid cf = p'.txid cf := by
  obtain ⟨x, y⟩ := in_chain k G m a h; obtain ⟨x', y'⟩ := in_chain k G m' a' h'
  have iv {t j} (b : t ∈ (ch.map (·.l cf)).flatMap (TransparentLane.reads c).secs) (e : j ∈ ids t.1.2.2) := id_val k G (i := j) (let ⟨q, v, w⟩ := mem_flatMap.1 b; mem_flatMap.2 ⟨q, v, mem_flatMap.2 ⟨t, w, e⟩⟩)
  have cr {p : Pl} {q t j} (a : Firm cf c D p) (w : q ∈ p.plan) (b : .ofNat j ∈ (q.q.acts true).map (·.cm cf.d.o)) (e : t ∈ _) (f : j ∈ ids t.1.2.2) : False :=
    let ⟨n, b, l⟩ := mem_map.1 b; let ⟨x, r, s⟩ := (a.pool q w).2.2.2.2 n b; (iv e f).2 x r (s.trans l)
  rcases ins_cases k u with ⟨q, w, b⟩ | ⟨s, w, j, b, rfl⟩ <;> rcases ins_cases k u' with ⟨q', w', b'⟩ | ⟨s', w', j', b', e⟩
  · obtain ⟨z, l, n, r⟩ := x q w; obtain ⟨z', l', n', r'⟩ := x' q' w'; obtain ⟨_, O⟩ := G.ok; obtain ⟨_, _, O⟩ := O _ (suffix_refl _)
    exact Classical.byContradiction fun ne => pw (fun _ _ f r a b => f r b a) (O.roots k.cx) l l' (fun e => ne (by rw [n, n', e])) i (r' i b') (r i b)
  · obtain ⟨t, l, n, -⟩ := y' s' w'; exact (cr a w (e ▸ b) l (n ▸ b')).elim
  · obtain ⟨t, l, n, -⟩ := y s w; exact (cr a' w' b' l (n ▸ b)).elim
  · obtain ⟨t, l, n, r⟩ := y s w; obtain ⟨t', l', n', r'⟩ := y' s' w'; obtain ⟨_, R⟩ := G.run; rw [← n] at b; rw [← n'] at b'
    have o := (laneBuilt_paid k.lk.on k.lk.nc R (suffix_refl _)).1.once.1; unfold ChainCircuits.Reads.ins at o; rw [← flatMap_assoc] at o
    cases (W4.toNat_ofNat (iv l b).1).symm.trans ((congrArg W4.toNat e).trans (W4.toNat_ofNat (iv l' b').1))
    exact Classical.byContradiction fun ne => pw (fun _ _ f => disjoint_symm f) (nodup_flatMap.1 o).2 l l' (fun e => ne (by rw [← r, ← r', e])) b b'
omit k in
variable (cf) in
/-- void, read off the View -/
def Gone (X : AK → Nat → Note W → Prop) (ys : List (Body W)) (sp : List Nat) (l : Nat) (p : Pl) : Prop := let d := cf.d
  (∃ g j n, X g j n ∧ n.cm d.o ∈ p.ins cf ∧ n.pk = (g.pk d j).pk d.o d.P ∧ (∃ y ∈ ys, n.cm d.o ∈ y.leaves) ∧ ∃ y ∈ ys, ∃ w ∈ y.pairs, w.1 = d.hs.Nf (val d.o) ((g.pk d j).mkk d.o d.P n) y.x) ∨
  (∃ i ∈ sp, coinW i ∈ p.ins cf) ∨ (p.till ≠ 0 ∧ p.till < l) ∨ p.lives cf l = false
omit k in
theorem void_gone {st ks ys sp fr} {L : Ch (env cf st).sys} {q : (env cf st).Q} (k : ∀ b ∈ L, Keeps cf ks ys sp fr b.2) (v : (viewOf (S := (env cf st).sys) ks L).void q = true) :
    (∃ b ∈ L, Pl.txid cf q.plan ∈ txids b.2) ∨ Gone cf (fun g j n => ∃ i, ks[i]? = some g ∧ ∃ b ∈ L, .note i j n ∈ scan cf ks b.2) ys sp L.length q.plan := by
  rcases (void_spec (S := (env cf st).sys) ks L q).1 v with ⟨e, me, i, y, u, h⟩ | ⟨y, u, i, b, c⟩ | ⟨y, u, b⟩ | h | h
  · rw [viewOf_eq] at me; obtain ⟨-, b, mb, s⟩ := (box_spec _).1 e me; obtain ⟨y', u', rfl⟩ := mem_map.1 mb; generalize e.x = x at i h s; cases x with
    | coin j g => exact .inr (.inr (.inl ⟨_, (k y u).spent (contains_iff_mem.1 h), i⟩))
    | note j l n =>
      obtain ⟨g, kg, pk, lf⟩ := (k _ u').scan _ _ _ s
      have h : hitN cf ks y.2.blk (.note j l n) = true := h; simp only [hitN, Option.mem_def.1 kg, Option.any_some, hitK, any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨w, b, -, r, c, f⟩ := h; obtain ⟨w', b', x, p⟩ := (k y u).hit w b
      exact .inr (.inl ⟨g, l, n, ⟨j, kg, _, u', s⟩, i, pk, lf, w', b', r, p ▸ c, x ▸ f⟩)
  · cases c; exact .inl ⟨y, u, b⟩
  · cases b
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
/-- VOID: gone on M, so in no block above M -/
theorem void_g {g N M p X ys} (G : Gr cf c D F lk (g :: (N ++ M))) (a : Firm cf c D p) (v : Gone cf X ys ((M.map (·.l cf)).flatMap (TransparentLane.reads c).ins) M.length p)
    (t : ∀ y ∈ ys, (∃ l ∈ lvs cf M, y.leaves ⊆ l) ∧ (y.pairs = [] ∨ ∃ b ∈ M, y ∈ bodies b.1.1))
    (cl : ∀ g j n, X g j n → openC cf.d.o (g.pk cf.d j) n ⊆ D ∧ ∀ y ∈ ys, (F.N 0).nfC ((g.pk cf.d j).mkk cf.d.o cf.d.P n) y.x ⊆ D) : ¬g.has cf c (p.txid cf) := fun h => by
  obtain ⟨x, y⟩ := tip_has k G a h; obtain ⟨_, R⟩ := G.run; obtain ⟨_, O⟩ := G.ok; obtain ⟨_, _, O1⟩ := O M ((suffix_append ..).trans (suffix_cons ..)); obtain ⟨_, _, O⟩ := O _ (suffix_refl _)
  have ln s (w : s ∈ p.sec) : M.length < s.exp ∧ ∀ i ∈ ids s, i ∈ ((g :: (N ++ M)).map (·.l cf)).flatMap (TransparentLane.reads c).ins ∧ i ∉ (M.map (·.l cf)).flatMap (TransparentLane.reads c).ins := by
    obtain ⟨z, b, e, -⟩ := y s w; have l := lands_live k.lk R ⟨z, b, e⟩; have := l.1.resolve_left (a.sec s w).2.2.1; simp only [length_map, length_append] at this
    exact ⟨by omega, fun i m => ⟨mem_append_left _ ((lands_ins k.lk R mem_cons_self ⟨z, b, e⟩).1 m), fun n => l.2 i m (by rw [map_append, flatMap_append]; exact mem_append_right _ n)⟩⟩
  have pl q (w : q ∈ p.plan) : (∀ y ∈ F.mkZ lk (M.map (·.1)), ∀ (k : PK W) (n : Note W), n.cm cf.d.o ∈ (q.q.acts true).map (·.cm cf.d.o) → openC cf.d.o k n ⊆ D → n.pk = k.pk cf.d.o cf.d.P →
      (∃ l ∈ lvs cf M, n.cm cf.d.o ∈ l) → (F.N 0).nfC (k.mkk cf.d.o cf.d.P n) y.b.x ⊆ D → ∀ g ∈ y.b.pairs, g.1 ≠ cf.d.hs.Nf (val cf.d.o) (k.mkk cf.d.o cf.d.P n) y.b.x) ∧
      (q.q.hd.till = 0 ∨ (N ++ M).length ≤ q.q.hd.till.toNat) ∧ (N ++ M).length ≤ cf.d.hs.exp q.dr.x1.toNat ∧ (cf.d.hi (N ++ M).length = true → cf.d.nb q.q.hd.branch = true) := by
    obtain ⟨z, Z2, Z3, e, b, hd⟩ := x q w; obtain ⟨⟨_, _, d⟩, x1, -⟩ := a.pool q w; obtain ⟨Z, f⟩ := mkZ_app (F := F) (lk := lk) (b := M.map (·.1)) (N.map (·.1))
    rw [e, map_append, f, append_assoc _ Z] at O; have L := ledger k.cx O O1 ((Fam.cx k.cx z.t).dev k.cx d) d.hd.1 d.hd.2 (by rw [hd]); have n := G.nat g _ (suffix_refl _) _ b
    exact ⟨fun y m => (L.2.2.2 y m).2.2, hd ▸ ⟨n.1, x1.elim fun u w => Nat.le_trans n.2.1 (k.mono _ _ (w.2 ▸ UInt64.le_iff_toNat_le.1 (L.2.2.1 u w.1))), n.2.2⟩⟩
  rcases v with ⟨u, j, n, b, i, pk, ⟨y', m', lf⟩, z, m, w, mw, e⟩ | ⟨i, m, b⟩ | v | v
  · rcases ins_cases k i with ⟨q, r, i⟩ | ⟨s, r, j, i, f⟩
    · obtain ⟨l, ml, s⟩ := (t y' m').1; obtain ⟨f, mf, mz⟩ := (t z m).2.resolve_left fun e => by simp [e] at mw
      obtain ⟨z, mz', rfl⟩ := mem_map.1 (show z ∈ (F.mkZ lk (M.map (·.1))).map (·.b) by rw [Fam.mkZ_b]; exact mem_flatMap.2 ⟨_, mem_reverse.2 (mem_map_of_mem (mem_map_of_mem mf)), mz⟩)
      exact (pl q r).1 z mz' _ _ i (cl _ _ _ b).1 pk ⟨l, ml, s lf⟩ ((cl _ _ _ b).2 _ m) w mw e
    · exact (id_val k G ((ln s r).2 j i).1).2 _ ((cl _ _ _ b).1 mem_cons_self) f
  · have iv := id_val k (G.low ((suffix_append ..).trans (suffix_cons ..))) m; rcases ins_cases k b with ⟨q, r, b⟩ | ⟨s, r, j, b, f⟩
    · obtain ⟨n, b, l⟩ := mem_map.1 b; obtain ⟨x, u, s⟩ := (a.pool q r).2.2.2.2 n b; exact iv.2 x u (s.trans l)
    · cases (W4.toNat_ofNat iv.1).symm.trans ((congrArg W4.toNat f).trans (W4.toNat_ofNat (id_val k G ((ln s r).2 j b).1).1)); exact ((ln s r).2 _ b).2 m
  · unfold Pl.till at v; cases z : p.plan <;> simp only [z] at v
    · obtain ⟨s, w, -⟩ := a.free z; have := (ln s w).1; simp only [Option.mem_def.1 w, Option.map_some, Option.getD_some] at v; omega
    · have := (pl _ z).2.1.resolve_left fun e => v.1 (by rw [e]; rfl); rw [length_append] at this; omega
  · simp only [Pl.lives, Bool.and_eq_false_iff, Option.all_eq_false, decide_eq_false_iff_not, Bool.or_eq_false_iff, Bool.not_eq_false'] at v
    rcases v with (v | ⟨z, m, v⟩) | ⟨z, m, v⟩
    · cases z : p.plan <;> simp only [Pl.hi, z] at v; cases v.1.1
      have : cf.d.hi (N ++ M).length = true := by have := v.2; unfold Dial.hi at *; cases e : cf.d.up <;> simp_all; omega
      cases v.1.2.symm.trans ((pl _ z).2.2.2 this)
    · exact v (Nat.le_trans (by simp) (pl z m).2.2.1)
    · exact v (ln z m).1
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.meet_g
#print axioms WalletNet.PlanLaws.void_g
#print axioms WalletNet.PlanLaws.same_ins
#print axioms WalletNet.PlanLaws.tip_has
