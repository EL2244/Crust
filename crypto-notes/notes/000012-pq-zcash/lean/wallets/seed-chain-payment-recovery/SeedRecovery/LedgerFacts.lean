import SeedRecovery.ExtendedChainLaws
import LedgerRules.VirtualSlotDuties
/-! Facts (the ledger facts as the wallet uses them) hold on every witnessed chain of the ledger, extra leaves included. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W} {au : W} {q : SReq W}
theorem outs_cell (P' : Par) (a : W) (x : Cell W) : outsOf (cellKs o P' a x) = (outsOfCell x).map (svn o) := by
  have := fm_cells (o := o) (P := P') (fun | .out c v => some (c, v.toNat) | _ => none) (fun a => if a.vr.isNone && a.sp == false then some (svn o a.nt) else none) rfl
    (fun x a => by unfold actKey; cases a.vr <;> cases a.sp <;> rfl) a [x]
  simp only [flatMap_singleton] at this
  refine Eq.trans this ?_
  rw [outsOfCell, map_map, ← filterMap_eq_filter, map_filterMap]
  congr 1; funext a; cases e : (a.vr.isNone && a.sp == false) <;> simp only [Option.guard, e] <;> rfl
theorem DRun.notes (r : DRun o D au q) {s n} (m : n ∈ q.acts s) : noteC o n ⊆ D := by
  obtain ⟨P', Hs', N', Au', chk, sd, _, ok, _, k, rfl⟩ := r
  obtain ⟨a, m0, rfl⟩ := mem_map.1 m; obtain ⟨m1, v⟩ := mem_filter.1 m0; obtain ⟨y, my, ma⟩ := mem_flatMap.1 m1
  obtain ⟨j, ej⟩ := getElem?_of_mem ma
  have er : a.vr = none := by simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at v; exact v.1
  refine fun _ m => k ?_
  simp only [devC, cellC, mem_append, mem_flatMap]
  exact .inl (.inr ⟨y, my, .inl (.inr ⟨(a, j), mem_zipIdx_iff_getElem?.2 ej, by simp only [actC, er]; exact .tail _ m⟩)⟩)
theorem mem_acts {x n} (a : x ∈ q.cells) (m : n ∈ outsOfCell x) : n ∈ q.acts false := by
  obtain ⟨y, my, rfl⟩ := mem_map.1 m; obtain ⟨m1, v⟩ := mem_filter.1 my
  exact mem_map_of_mem (mem_filter.2 ⟨mem_flatMap.2 ⟨x, a, m1⟩, v⟩)
section
variable (c : Cx o P D)
include c
theorem DRun.dev (r : DRun o D au q) : ∃ ks, Dev o P D (q.tau.getD au) q ks ∧ (∀ x, outsOf (ks x) = (outsOfCell x).map (svn o)) ∧
    ∀ i x, q.cells[i]? = some x → ∃ l : Lk W, q.hd.As[q.lo + i]? = some (l.cell (val o) P) ∧ linkC o P l ⊆ D ∧ l.rho = x.rho := by
  obtain ⟨P', Hs', N', Au', chk, sd, ⟨Dp, ss⟩, ok, s, k, rfl⟩ := r
  have c' : Cx o P' D := ⟨c.nc, c.num, ok⟩
  refine ⟨_, c.dev c' (c'.sign s k).2.2, outs_cell _ _, fun i x e => ?_⟩
  unfold ChainCircuits.sign at s; split at s; swap; cases s
  rename_i t
  simp only [SReq.cks, ok.on, all_cons, Bool.false_or, Bool.and_eq_true, all_eq_true, beq_iff_eq] at t
  have a := t.1 (x, i) (mem_zipIdx_iff_getElem?.2 e)
  have b : linkC o P' (x.link o P' (q.tau.getD (Au'.au o sd)) (.ofNat q.lo) (.ofNat q.hi)) ⊆ D := fun _ m => k (by
    simp only [devC, cellC, mem_append, mem_flatMap]; exact .inl (.inr ⟨x, mem_of_getElem? e, .inl (.inl (.inr m))⟩))
  obtain ⟨v, rfl⟩ := c.par c'
  exact ⟨_, a, b, rfl⟩
variable {Au : Auth} {N : Slot o P Hs} (h : BOk Au N Sg D z)
include h
theorem DRun.sees (r : DRun o D au q) (hd : q.hd = z.b.toHd) (lo : q.lo = 0) (n : q.cells.length = z.b.As.length) :
    q.acts true = (z.mv o P).ins ∧ (q.acts false).map (svn o) = (z.mv o P).outs := by
  obtain ⟨ks, d, _⟩ := r.dev c
  have s := c.shown h d hd
  have g : rng q = range z.c := by rw [rng, lo, n, range_eq_range']; rfl
  exact ⟨by rw [s.ins, g, mv_ins], by rw [s.outs, g, c.mv_outs h]⟩
theorem DRun.out (r : DRun o D au q) (hd : q.hd = z.b.toHd) (lo : q.lo = 0) {i x n} (e : q.cells[i]? = some x) (m : n ∈ outsOfCell x) :
    (n.cm o, n.psi) ∈ (z.b.pairs.drop (i * x.blinds.length)).take x.blinds.length ∧ n.v ≤ P.MAX ∧ noteC o n ⊆ D := by
  obtain ⟨ks, d, ko, _⟩ := r.dev c
  have nc := r.notes (mem_acts (mem_of_getElem? e) m)
  obtain ⟨lt, u, _, _, l⟩ := c.press_cell h d hd e
  have os := congrArg length (c.rk ((d.cell i x e).2.1 (.head _)) ((h.v _ lt).2.2.1 (by simp [callsV])) l).2
  rw [length_map, length_map, h.plen lt] at os
  rw [lo, Nat.zero_add] at lt u
  have : svn o n ∈ outsOf (z.ks o P i) := u ▸ ko x ▸ mem_map_of_mem m
  have f := fm_ks o P (fun | .out c v => some (c, v.toNat) | _ => none) rfl z [i]
  simp only [flatMap_singleton] at f
  obtain ⟨a, ma, ea⟩ := mem_filterMap.1 ((show outsOf (z.ks o P i) = _ from f) ▸ this)
  have p := h.cell lt ma
  have : a.out o P = true ∧ a.cm o P = n.cm o := by
    unfold AP.key at ea; cases s : a.p.sp <;> cases v : a.isV o P <;> simp_all [AP.out, svn]
  obtain ⟨g0, g1, _⟩ := p.out c this.1
  obtain ⟨_, e2, e3⟩ := c.cm (p.pos (.head _)) (nc (.head _)) this.2
  rw [os, ← h.cell_g lt]
  exact ⟨mem_map.2 ⟨a, ma, Prod.ext (g0.trans this.2) (g1.trans e2)⟩, e3 ▸ p.ok.rng, nc⟩
theorem fst_out {y} (m : y ∈ fsts z.b) (t : Tag o D DomainTagNumber.cm y) : y ∈ (z.mv o P).outs.map (·.1) := by
  obtain ⟨n, mn, e⟩ := h.leaf c (mem_append_left _ m) t
  have : y ∈ (z.mks o P).map (·.cm o) := mem_map.2 ⟨n, mn, e⟩
  rw [(h.words c).1] at this
  rcases mem_append.1 this with a | a
  · simpa only [WB.mv, map_map, Function.comp_def] using a
  · exact ((nodup_cons.1 h.nodup).1 (mem_singleton.1 a ▸ (fst_sub _).1.subset m)).elim
/-- a body word is no lx -/
theorem not_lx {y} (m : y ∈ z.b.leaves) (t : Tag o D tlx y) : False := by
  simp only [Body.leaves, mem_append, mem_map, mem_cons, not_mem_nil, or_false] at m
  rcases m with ⟨g, mg, rfl⟩ | rfl
  · obtain ⟨a, m, e⟩ := h.pair c mg; subst e
    rcases h.word c m (.inl rfl) with ⟨_, _, j, q, e⟩ | ⟨s, ⟨_, u⟩ | ⟨_, u⟩⟩ | ⟨_, u | ⟨_, j, _, q, e⟩⟩
    · obtain ⟨_, r, u⟩ := nf_tag N q; cases c.tag t (e ▸ u); exact absurd r (by decide)
    · cases c.tag t u
    · cases c.tag t u
    · exact absurd (c.vt t u) (by decide)
    · obtain ⟨_, r, u⟩ := nf_tag N q; cases c.tag t (e ▸ u); exact absurd r (by decide)
  · cases c.tag t ⟨_, (h.chg c).2.1, (h.chg c).1⟩
end
variable {ZB : List (List (WB W))} {F : Fam o P Hs}
def AtZ (ZB : List (List (WB W))) (t i : Nat) (z : WB W) : Prop := ∃ l, ZB[t]? = some l ∧ l[i]? = some z
theorem AtZ.mem {t i} (a : AtZ ZB t i z) : z ∈ ZB.flatten := let ⟨l, a, b⟩ := a; mem_flatten.2 ⟨l, mem_of_getElem? a, mem_of_getElem? b⟩
theorem AtZ.ins {t i} (a : AtZ ZB t i z) : insOfZ F ZB t i = (F.mv z).ins := by
  obtain ⟨l, a, b⟩ := a; simp [insOfZ, getD_eq_getElem?_getD, a, b]
theorem AtZ.at {t i} (a : AtZ ZB t i z) : At (chOf ZB) t i z.b := by
  obtain ⟨l, a, b⟩ := a; exact ⟨l.map (·.b), by simp [chOf, a], by simp [b]⟩
theorem Lay.at (L : Lay ZB) {t i b} (a : At (chOf ZB) t i b) : ∃ z, AtZ ZB z.t i z ∧ z.b = b ∧ z.t = t := by
  obtain ⟨l, a, e⟩ := a
  simp only [chOf, getElem?_map, Option.map_eq_some_iff] at a
  obtain ⟨l, a, rfl⟩ := a
  simp only [getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨z, e, rfl⟩ := e
  have := L t l a z (mem_of_getElem? e)
  exact ⟨z, ⟨l, this ▸ a, e⟩, rfl, this⟩
theorem Lay.atZ (L : Lay ZB) (m : z ∈ ZB.flatten) : ∃ i, AtZ ZB z.t i z := by
  obtain ⟨l, a, b⟩ := mem_flatten.1 m; obtain ⟨t, a⟩ := getElem?_of_mem a; obtain ⟨i, e⟩ := getElem?_of_mem b
  exact ⟨i, l, L t l a z b ▸ a, e⟩
theorem pw_idx {α} {R : α → α → Prop} {l : List α} (p : l.Pairwise R) {i j : Nat} {a b} (x : l[i]? = some a) (y : l[j]? = some b) : i = j ∨ R a b ∨ R b a := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 x; obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 y
  rcases Nat.lt_trichotomy i j with g | g | g
  · exact .inr (.inl (pairwise_iff_getElem.1 p _ _ _ _ g))
  · exact .inl g
  · exact .inr (.inr (pairwise_iff_getElem.1 p _ _ _ _ g))
theorem AtZ.pw {R : WB W → WB W → Prop} (p : ZB.flatten.Pairwise R) {t i t' i' z'} (a : AtZ ZB t i z) (b : AtZ ZB t' i' z') : (t = t' ∧ i = i') ∨ R z z' ∨ R z' z := by
  obtain ⟨l, a, x⟩ := a; obtain ⟨l', b, y⟩ := b; obtain ⟨p1, p2⟩ := pairwise_flatten.1 p
  rcases pw_idx p2 a b with rfl | g | g
  · cases a.symm.trans b; exact (pw_idx (p1 _ (mem_of_getElem? a)) x y).imp_left (⟨rfl, ·⟩)
  · exact .inr (.inl (g _ (mem_of_getElem? x) _ (mem_of_getElem? y)))
  · exact .inr (.inr (g _ (mem_of_getElem? y) _ (mem_of_getElem? x)))
variable {lv vs M ex} (c : Cx o P D) (H : F.OkY Sg D lv vs ZB.flatten M ex)
include c H
theorem root_same {t i t' i' z' r} (a : AtZ ZB t i z) (b : AtZ ZB t' i' z') (x : r ∈ F.sig.roots z) (y : r ∈ F.sig.roots z') : t = t' ∧ i = i' :=
  (a.pw (H.roots c) b).resolve_right fun g => g.elim (· r y x) (· r x y)
theorem cm_same {t i t' i' z' y} (a : AtZ ZB t i z) (b : AtZ ZB t' i' z') (g : Tag o D DomainTagNumber.cm y) (x : y ∈ z.b.leaves) (x' : y ∈ z'.b.leaves) : t = t' ∧ i = i' := by
  have h := (H.body _ a.mem).1; have h' := (H.body _ b.mem).1
  obtain ⟨n, m, e⟩ := h.leaf (cx c _) x g; obtain ⟨n', m', e'⟩ := h'.leaf (cx c _) x' g
  obtain ⟨r, u, v⟩ := share c h h' m m' (c.cm (h.made (cx c _) m).1 (h'.made (cx c _) m').1 (e.trans e'.symm)).2.1
  exact root_same c H a b u v
omit H in
/-- a first word that is a nullifier on (nk, handle, rcm, psi) is a spend with these words -/
theorem nf_spend (h : F.B Sg D z) {k : PK W} {n : Note W} {e} (mk : (DomainTagNumber.mk, [k.nk, k.hd o, n.rcm, n.psi]) ∈ D) (q : (F.N 0).nfC (k.mkk o P n) e ⊆ D)
    (m : Hs.Nf (val o) (k.mkk o P n) e ∈ fsts z.b) : ∃ a ∈ F.sps z, k.nk = a.p.x ∧ k.hd o = a.p.o ∧ n.rcm = a.p.t ∧ n.psi = a.p.f := by
  obtain ⟨g, mg, e⟩ := mem_map.1 m; obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  have km : k.mkk o P n = o.H DomainTagNumber.mk [k.nk, k.hd o, n.rcm, n.psi] := by simp [PK.mkk, mkOf, u_on c.ok.on]
  rcases h.word (cx c _) ma (.inl rfl) with ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
  · have sp := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap ma
    exact ⟨a, s, by simpa only [cons.injEq, and_true] using (c.nc.args mk (p.pos (by simp [posC, sp]))
      (km.symm.trans ((nf_eq c q q' (e.symm.trans e')).trans (sp_eq c.ok.on sp a.rho).2.2.2))).2⟩
  · exact absurd (nf_t c q e t) (by decide)
  · exact absurd (nf_t c q e t) (by decide)
  · exact (nf_v c ⟨_, mk, km⟩ q e w).elim
theorem facts (L : Lay ZB) : Facts o P Hs D Sg (F.N 0).nfC (chOf ZB) (insOfZ F ZB) where
  hd a r e := by replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; obtain ⟨_, d, _⟩ := r.dev (cx (F := F) c z.t); exact (cx c _).dev_hd (H.body z a.mem).1 d e
  len a := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; have h := (H.body z a.mem).1
    obtain ⟨n0, n1⟩ := nodup_cons.1 h.nodup
    exact ⟨h.count.2.2.1, nodup_append.2 ⟨n1.sublist (fst_sub _).1, by simp, fun x m y q e => n0 (mem_singleton.1 q ▸ e ▸ (fst_sub _).1.subset m)⟩⟩
  out a r hd lo e m := by replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; exact r.out (cx c _) (H.body z a.mem).1 hd lo e m
  all a r hd lo n k m := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; have h := (H.body z a.mem).1
    have := fst_out (cx c _) h m ⟨_, k (.head _), rfl⟩
    rw [← (r.sees (cx c _) h hd lo n).2, map_map] at this
    obtain ⟨x, mx, ex⟩ := mem_map.1 this
    exact c.note (r.notes mx) k ex ▸ mx
  fee {_ _ _ _ _ n} a r hd e := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; have h := (H.body z a.mem).1
    obtain ⟨_, d, _⟩ := r.dev (cx (F := F) c z.t)
    obtain ⟨_, f1, f2, _⟩ := ((cx c _).shown h d hd).chg n e
    obtain ⟨_, _, g1, g2, g3⟩ := h.chg (cx c _)
    simp only [WB.mv, svn, cons.injEq, and_true, Prod.mk.injEq] at f2
    refine ⟨f2.1, ?_⟩
    have f3 := f2.2; have := n.v.toNat_lt; have := z.b.fee.toNat_lt; have := (z.vw (z.c - 1)).w.toNat_lt
    have g3 : (z.vw (z.c - 1)).w ≤ P.MAX := g3
    simp only [WB.chg, atFee, UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_ofNat'] at *; omega
  inp a r hd lo n := by replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; rw [a.ins]; exact (r.sees (cx c _) (H.body z a.mem).1 hd lo n).1
  life {_ _ _ _ q lim} a r hd e := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; have h := (H.body z a.mem).1
    obtain ⟨_, d, _⟩ := r.dev (cx (F := F) c z.t)
    simp only [Ver.ends, hd, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, any_eq_true] at e
    rcases e with ⟨u, v⟩ | ⟨x, m, v⟩
    · exact Nat.le_trans ((H.till z a.mem).resolve_left u) v
    · have w := UInt64.le_iff_toNat_le.1 (((cx c _).shown h d hd).win x m)
      have := (Nat.div_lt_iff_lt_mul P.E_pos).1 (show z.t / P.E < x.x1.toNat + 2 by have := H.age z a.mem; omega)
      omega
  sig a mk q m := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; have h := (H.body z a.mem).1
    obtain ⟨x, mx, _, e, _⟩ := nf_spend c h (mk (.tail _ (.head _))) q m
    obtain ⟨j, _, p⟩ := h.ap (mem_filter.1 mx).1
    obtain ⟨b, mb, eb⟩ := h.handle (cx c _) p; obtain ⟨_, ow, g⟩ := h.bind (cx c _) p.lt
    refine ⟨_, (c.two (ow b mb) (mk (.head _)) (eb.trans e.symm)).1 ▸ g, fun au q r t s => ?_⟩
    obtain ⟨_, d, _⟩ := r.dev (cx (F := F) c z.t)
    exact ((cx c _).press_range h d p.lt t s).1
  shows a m oc pk := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; have h := (H.body z a.mem).1
    rw [a.ins] at m; obtain ⟨x, mx, rfl⟩ := mem_map.1 m; obtain ⟨ma, s⟩ := mem_filter.1 mx
    obtain ⟨_, _, p⟩ := h.ap ma
    have e := mk_of c oc pk s p.pos (note_cm s).symm
    have g := (p.shows (cx c _) s).1; have nf := p.nf.1
    rw [p.spk (cx c _) s, F.nf] at nf
    simp only [UInt64.ofNat_toNat] at g
    exact e ▸ ⟨mem_map.2 ⟨x.g, h.aps_pairs (cx c _) ▸ mem_map_of_mem ma, g⟩, nf⟩
  born a m a' l := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; replace a' := L.at a'; obtain ⟨z', a', rfl, rfl⟩ := a'; obtain ⟨h, an⟩ := H.body z a.mem
    rw [a.ins] at m; obtain ⟨x, mx, rfl⟩ := mem_map.1 m; obtain ⟨ma, s⟩ := mem_filter.1 mx
    obtain ⟨_, _, p⟩ := h.ap ma
    rw [note_cm s] at l
    obtain ⟨_, lt, n, ⟨y, my, rfl, mn⟩ | mn, e, _⟩ := H.birth c h an mx
    · obtain ⟨_, ay⟩ := L.atZ my
      exact (cm_same c H a' ay p.cmT l (e ▸ ((H.body y my).1.made (cx c _) mn).2.2.2.1 :)).1 ▸ lt
    · have h' := (H.body z' a'.mem).1
      obtain ⟨n', m', e'⟩ := h'.leaf (cx c _) l p.cmT
      obtain ⟨u, _, _, _, k, lk, w⟩ := h'.made (cx c _) m'
      have t := (c.cm (H.mint _ mn).1 u (e.trans e'.symm)).2.1 ▸ (H.mint _ mn).2.2.2
      rcases w with w | ⟨_, w, w'⟩
      · cases c.tag t (w ▸ h'.AT (cx c _) lk)
      · cases c.tag t ⟨_, w, w'⟩
  burn {_ _ _ _ _ _ k n _} a a' oc pk l q m := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; replace a' := L.at a'; obtain ⟨z', a', rfl, rfl⟩ := a'; obtain ⟨h, an⟩ := H.body z a.mem
    obtain ⟨x, s, e1, e2, e3, e4⟩ := nf_spend c h (oc (by simp [openC])) q m
    have sp := (mem_filter.1 s).2
    obtain ⟨_, _, b, mb, _, _, v, f, _⟩ := H.birth c h an s
    have h' := (H.body z' a'.mem).1
    obtain ⟨b', m', e'⟩ := h'.leaf (cx c _) l ⟨_, oc (.head _), rfl⟩
    obtain ⟨_, f', v'⟩ := c.cm (h'.made (cx c _) m').1 (oc (.head _)) e'
    cases H.psi c mb (.inl ⟨z', a'.mem, rfl, m'⟩) (by rw [f, f', e4])
    rw [a.ins]
    refine mem_map.2 ⟨x, s, show x.note o P = n from ?_⟩
    cases n; simp only [PK.pk] at *
    simp [AP.note, Pos.y, sp, pk, e1, e2, e3, e4, ← v, v']
  once a a' k l l' := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; replace a' := L.at a'; obtain ⟨z', a', rfl, rfl⟩ := a'; exact cm_same c H a a' ⟨_, k (.head _), rfl⟩ l l'
  spend {_ _ _ _ _ _ n} a a' m m' := by
    replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; replace a' := L.at a'; obtain ⟨z', a', rfl, rfl⟩ := a'
    have f : ∀ {z}, n ∈ (F.mv z).ins → n.cm o ∈ F.sig.roots z := fun m => by
      obtain ⟨x, ma, rfl⟩ := mem_map.1 m; exact mem_append_left _ (mem_map.2 ⟨x, ma, (note_cm (mem_filter.1 ma).2).symm⟩)
    exact root_same c H a a' (f (a.ins ▸ m)) (f (a'.ins ▸ m'))
omit H in
theorem IX.facts {u ix ln bk} (I : IX F Sg D lv vs ZB M u ix ln bk) : Facts o P Hs D Sg (F.N 0).nfC (chOf ZB) (insOfZ F ZB) := LedgerRules.Safe.SeedWalletLaws.facts c I.ok.toOkY I.lay
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.IX.facts
