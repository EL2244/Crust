import ChainedChange.DummyNeverGround
/-! The dated dummy on witnessed bodies and chains, for any history, authority and schedule whose slot is empty or D. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop}
  {D : List (Call W)} {z z' : WB W} {ι : Bool}
variable (o ι) in
abbrev AP.dk (a : AP W) : W := DummySlotRows.key (val o) ι a.p.row a.p.o
variable (o ι) in
abbrev dkC (nk q rc : W) (b : U) : Call W := (DomainTagNumber.dk, DummySlotRows.dkIn (val o) ι nk q rc b)
variable (o P Hs ι) in
/-- a dummy of a witnessed body of epoch x -/
structure DAct (D : List (Call W)) (x : U) (a : AP W) : Prop where
  kind : a.p.sp = false ∧ a.p.v = 0
  nk : a.nk o P x = (true, a.dk o ι, DummySlotRows.b (val o) a.p.row)
  le : DummySlotRows.b (val o) a.p.row ≤ x
  calls : dC o ι a.p.o a.p.row ⊆ D
  key : a.key o P = .virt (DummySlotRows.a (val o) ι a.p.row a.p.o)
  pair : a.g = (Hs.Nf (val o) (a.dk o ι) x, Hs.Nf (val o) (a.dk o ι) (x + 1))
theorem mem_dkb {u} : u ∈ z.dkb o P ↔ ∃ a ∈ z.aps o P, a.isV o P = true ∧ (a.nk o P z.b.x).2 = u := by
  simp only [WB.dkb, mem_map, mem_filter, and_assoc]
variable (c : Cx o P D)
include c
theorem Cx.dk {n q r b n' q' r' b'} (x : dkC o ι n q r b ∈ D) (y : dkC o ι n' q' r' b' ∈ D)
    (e : DummySlotRows.dkOf (val o) ι n q r b = DummySlotRows.dkOf (val o) ι n' q' r' b') : n = n' ∧ q = q' ∧ r = r' ∧ (ι = true → b = b') := by
  have := (c.nc.args x y e).2; simp only [DummySlotRows.dkIn, cons_append, cons.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2.1, fun e => c.num.n (by simpa [e] using this.2.2.2)⟩
/-- alpha fixes key and date -/
theorem Cx.da {q r q' r'} (x : dC o ι q r ⊆ D) (y : dC o ι q' r' ⊆ D) (e : DummySlotRows.a (val o) ι r q = DummySlotRows.a (val o) ι r' q') :
    (DummySlotRows.key (val o) ι r q, DummySlotRows.b (val o) r) = (DummySlotRows.key (val o) ι r' q', DummySlotRows.b (val o) r') := by
  have := (c.nc.args (x (.tail _ (.head _))) (y (.tail _ (.head _))) e).2; simp only [DummySlotRows.aIn, cons_append, cons.injEq] at this
  refine Prod.ext this.2.1 ?_
  cases e : ι
  · exact c.num.n (by simpa [e] using this.2.2)
  · exact (c.dk (x (.head _)) (y (.head _)) this.2.1).2.2.2 e
variable (i : IsD ι N)
include i
theorem APk.dact {k a} (p : APk N D z k a) (v : a.isV o P = true) : DAct o P Hs ι D z.b.x a := by
  obtain ⟨sp, v0, ck⟩ := p.ok.kind v
  have hV := i.vt (isV_on v)
  have iv : a.p.isV (val o) P = true := v
  have ky : a.nk o P z.b.x = (true, a.dk o ι, DummySlotRows.b (val o) a.p.row) := by simp only [AP.nk, Pos.key, iv, sp, hV]; rfl
  have s := p.keyed (by rw [ky]); rw [ky] at s
  rw [hV, p.e] at ck
  exact ⟨⟨sp, v0⟩, ky, by simpa [Par.ok, c.ok.on, virtD, DummySlotRows.chk, Chk.ok] using ck, (i.aC (isV_on v) _ _).trans (p.virt v).1,
    by simp only [AP.key, sp, v, hV]; rfl, Prod.ext (by simpa using s.1) (by simpa using s.2)⟩
variable (h : BOk Au N Sg D z)
include h
theorem BOk.dact {a} (m : a ∈ z.aps o P) (v : a.isV o P = true) : DAct o P Hs ι D z.b.x a := let ⟨_, _, p⟩ := h.ap m; p.dact c i v
/-- a nullifier of a dummy key is shown only by a dummy with that key: no spend, output or other key gives it -/
theorem BOk.dword {a} (m : a ∈ z.aps o P) {n q r b j} (x : dkC o ι n q r b ∈ D) (f : N.nfC (DummySlotRows.dkOf (val o) ι n q r b) j ⊆ D)
    (e : Hs.Nf (val o) (DummySlotRows.dkOf (val o) ι n q r b) j = a.g.1 ∨ Hs.Nf (val o) (DummySlotRows.dkOf (val o) ι n q r b) j = a.g.2) :
    a.isV o P = true ∧ a.dk o ι = DummySlotRows.dkOf (val o) ι n q r b ∧ a.p.o = q := by
  obtain ⟨t, l, g⟩ := nf_tag N f
  obtain ⟨k, _, p⟩ := h.ap m
  cases v : a.isV o P
  · cases s : a.p.sp
    · obtain ⟨e0, _, e2, e3⟩ := p.out c (by simp [AP.out, v, s])
      rcases e with e | e
      · cases c.tag g (e ▸ e0 ▸ p.cmT); exact absurd l (by decide)
      · cases c.tag g ⟨_, e2, e.trans e3⟩; exact absurd l (by decide)
    · have w := p.nf; have y := p.shows c s; rw [p.spk c s] at w
      simp only [Shows, UInt64.ofNat_toNat] at y
      have : DummySlotRows.dkOf (val o) ι n q r b = a.mkk o P :=
        e.elim (fun e => (N.nf_inj c.nc f w.1 (e.trans y.1)).1) fun e => (N.nf_inj c.nc f w.2 (e.trans y.2)).1
      cases c.tag (p.mkT c s) ⟨_, x, this.symm⟩
  · have u := p.dact c i v; have w := p.nf; rw [u.nk] at w; rw [u.pair] at e
    have : DummySlotRows.dkOf (val o) ι n q r b = a.dk o ι := e.elim (fun e => (N.nf_inj c.nc f w.1 e).1) fun e => (N.nf_inj c.nc f w.2 e).1
    have y := c.dk x (u.calls (.head _)) this
    exact ⟨rfl, this.symm, y.2.1.symm⟩
omit c i h in
theorem key_mem {k a} (m : a ∈ z.cell o P k) : a.key o P ∈ z.ks o P k := by
  obtain ⟨q, hq, e⟩ := mem_filterMap.1 m
  split at e
  · next on => cases e; exact mem_map.2 ⟨q, hq, by simp [on]⟩
  · cases e
omit i in
/-- AUTHORITY of a position: its handle opens on au only in a cell that au signed; every device run on that message ran under au,
    on this body, and opened the position's descriptor -/
theorem BOk.pauth {a} (m : a ∈ z.aps o P) {au bl} (x : (DomainTagNumber.ow, [au, bl]) ∈ D) (e : a.p.o = owOf (val o) au bl) :
    ∃ lo hi : U, Sg (au, msgOf (val o) P (z.b.m o P) lo hi) ∧ ∀ au' q ks, Dev o P D au' q ks → q.tau = none →
      q.msg o P = msgOf (val o) P (z.b.m o P) lo hi → au' = au ∧ q.hd = z.b.toHd ∧ ∃ y ∈ q.cells, a.key o P ∈ ks y := by
  obtain ⟨k, mk, p⟩ := h.ap m
  obtain ⟨b, mb, eb⟩ := h.handle c p; obtain ⟨_, ow, g⟩ := h.bind c p.lt
  have ea := (c.two (ow b mb) x (eb.trans e)).1
  refine ⟨_, _, ea ▸ g, fun au' q ks d t s => ?_⟩
  obtain ⟨hd, r⟩ := c.press_range h d p.lt t s
  obtain ⟨j, y, ey, rfl⟩ := mem_rng.1 r
  obtain ⟨lt, u, _, _, l⟩ := c.press_cell h d hd ey
  have rc := (d.cell j y ey).2.1
  have os := (c.rk (rc (.head _)) ((h.v _ lt).2.2.1 (by simp [callsV])) l).2
  obtain ⟨b', hb, eb'⟩ := mem_map.1 (os ▸ mem_map_of_mem (f := fun p : Po W => p.o) (of_mem_zip p.mem).2)
  exact ⟨(c.two (rc (mem_cons_of_mem _ (mem_map.2 ⟨_, hb, rfl⟩))) x (eb'.trans e)).1, hd, y, mem_of_getElem? ey, u ▸ key_mem mk⟩
omit c i h in
variable (o ι) in
/-- the dummy keys that a request lists, under the handles of au -/
def reqD (au : W) (q : SReq W) : List (W × U) := q.cells.flatMap fun y => y.acts.zipIdx.filterMap fun t => t.1.vr.map fun r =>
  (DummySlotRows.key (val o) ι r (hOf o au y t.2), DummySlotRows.b (val o) r)
omit h i c in
variable (o ι) in
/-- a run of the device's signing function under the account au, with any memo check chk and any parameters whose virtual-action slot is empty or holds the dated dummy; its hash calls lie in the list D -/
def DRun (D : List (Call W)) (au : W) (q : SReq W) : Prop := ∃ (P' : Par) (Hs' : Hist) (N' : Slot o P' Hs') (Au' : Auth), ∃ chk sd out,
  P'.Ok ∧ IsD ι N' ∧ ChainCircuits.sign o P' Au' chk sd q = some out ∧ devC N'.sc (Au'.au o sd) q ⊆ D ∧ Au'.au o sd = au ∧ q.tau = none
omit h i in
theorem DRun.dev {au q} (r : DRun o ι D au q) : ∃ ks, Dev o P D au q ks ∧ (∀ y ∈ q.cells, ∀ d, .virt d ∈ ks y →
      ∃ w s, dC o ι w s ⊆ D ∧ d = DummySlotRows.a (val o) ι s w ∧ (DummySlotRows.key (val o) ι s w, DummySlotRows.b (val o) s) ∈ reqD o ι au q) ∧
    ∀ u ∈ reqD o ι au q, ∃ (j : Nat), ∃ y, q.cells[j]? = some y ∧ ∃ (n : Nat) (w : W), ∃ s, (ks y)[n]? = some (.virt (DummySlotRows.a (val o) ι s w)) ∧ dC o ι w s ⊆ D ∧ (DummySlotRows.key (val o) ι s w, DummySlotRows.b (val o) s) = u := by
  obtain ⟨P', Hs', N', Au', chk, sd, ⟨Dp, ss⟩, ok, i, s, k, rfl, t⟩ := r
  have c' : Cx o P' D := ⟨c.nc, c.num, ok⟩
  have d := (c'.sign s k).2.2
  rw [t, Option.getD_none] at d
  have one : ∀ y ∈ q.cells, ∀ a n s, y.acts[n]? = some a → a.vr = some s → dC o ι (hOf o (Au'.au o sd) y n) s ⊆ D ∧
      actKey o P' (hOf o (Au'.au o sd) y n) a = .virt (DummySlotRows.a (val o) ι s (hOf o (Au'.au o sd) y n)) := fun y my a n r ea er => by
    have on : P'.vt.on = true := by
      unfold ChainCircuits.sign at s; split at s
      · next g =>
        simp only [SReq.cks, ok.on, all_cons, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at g
        refine g.2.2.2.2.1.1.resolve_left fun p => ?_
        have := all_eq_true.1 (all_eq_true.1 p y my) a (mem_of_getElem? ea); simp [er] at this
      · cases s
    have hV := i.vt on
    refine ⟨(i.aC on _ _).trans fun _ m => k ?_, by simp only [actKey, er, hV]; rfl⟩
    simp only [devC, cellC, t, Option.getD_none, mem_append, mem_flatMap]
    exact .inl (.inr ⟨y, my, .inl (.inr ⟨(a, n), mem_zipIdx_iff_getElem?.2 ea, by simpa only [actC, er] using m⟩)⟩)
  refine ⟨_, c.dev c' d, fun y my d md => ?_, fun u mu => ?_⟩
  · rcases mem_append.1 md with md | md
    · obtain ⟨⟨a, n⟩, ma, e⟩ := mem_map.1 md
      cases er : a.vr with
      | none => simp only [actKey, er] at e; split at e <;> cases e
      | some r =>
        obtain ⟨x, f⟩ := one y my a n r (mem_zipIdx_iff_getElem?.1 ma) er
        exact ⟨_, r, x, (Key.virt.inj (f.symm.trans e)).symm, mem_flatMap.2 ⟨y, my, mem_filterMap.2 ⟨_, ma, by simp [er]⟩⟩⟩
    · cases eq_of_mem_replicate md
  · obtain ⟨y, my, mu⟩ := mem_flatMap.1 mu
    obtain ⟨⟨a, n⟩, ma, e⟩ := mem_filterMap.1 mu
    obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
    have ea := mem_zipIdx_iff_getElem?.1 ma
    obtain ⟨j, ej⟩ := getElem?_of_mem my
    obtain ⟨x, f⟩ := one y my a n r ea er
    refine ⟨j, y, ej, n, _, r, ?_, x, e⟩
    rw [cellKs, getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 ea).1), getElem?_map, getElem?_zipIdx]
    simp only at ea; simp [ea, f]
/-- NO BLOCK. A body that shows a nullifier of the dummy key (n, H_ak(au, bl), r, b) has au's signature, and every device run that
    signs that message ran under au on this body and lists that key. -/
theorem BOk.dauth {a} (m : a ∈ z.aps o P) {n au bl r b j} (x : dkC o ι n (owOf (val o) au bl) r b ∈ D) (w : (DomainTagNumber.ow, [au, bl]) ∈ D)
    (f : N.nfC (DummySlotRows.dkOf (val o) ι n (owOf (val o) au bl) r b) j ⊆ D)
    (e : Hs.Nf (val o) (DummySlotRows.dkOf (val o) ι n (owOf (val o) au bl) r b) j = a.g.1 ∨ Hs.Nf (val o) (DummySlotRows.dkOf (val o) ι n (owOf (val o) au bl) r b) j = a.g.2) :
    ∃ lo hi : U, Sg (au, msgOf (val o) P (z.b.m o P) lo hi) ∧ ∀ au' q, DRun o ι D au' q → q.msg o P = msgOf (val o) P (z.b.m o P) lo hi →
      au' = au ∧ q.hd = z.b.toHd ∧ (DummySlotRows.dkOf (val o) ι n (owOf (val o) au bl) r b, DummySlotRows.b (val o) a.p.row) ∈ reqD o ι au q := by
  obtain ⟨v, k, ho⟩ := h.dword c i m x f e
  obtain ⟨lo, hi, s, g⟩ := h.pauth c m w ho
  refine ⟨lo, hi, s, fun au' q u t => ?_⟩
  obtain ⟨ks, d, d1, _⟩ := u.dev c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tau⟩ := u
  obtain ⟨rfl, hd, y, my, mk⟩ := g au' q ks d tau t
  have da := h.dact c i m v
  obtain ⟨w', s', cs, ed, mr⟩ := d1 y my _ (da.key ▸ mk)
  exact ⟨rfl, hd, by rw [← k]; show (DummySlotRows.key _ _ _ _, _) ∈ _; rw [c.da da.calls cs ed]; exact mr⟩
/-- DEVICE. Every witnessed form of a txid that a device signed files each dummy key that the request lists. -/
theorem BOk.dfiled {au q} (u : DRun o ι D au q) (e : q.hd.m o P = z.b.m o P) {k} (m : k ∈ reqD o ι au q) : k ∈ z.dkb o P := by
  obtain ⟨ks, d, _, d2⟩ := u.dev c
  obtain ⟨j, y, ej, n, w, s, en, cs, rfl⟩ := d2 k m
  have hd := c.dev_hd h d e
  obtain ⟨a, ma, v, ea, _⟩ := c.press_virt h d hd ej en
  have ma := WB.mem_aps (c.press_cell h d hd ej).1 ma
  have da := h.dact c i ma v
  have := da.key; simp only [AP.key, da.kind.1, v, ea, Bool.false_eq_true, ite_false, ite_true] at this
  exact mem_dkb.2 ⟨a, ma, v, by rw [da.nk]; exact c.da da.calls cs (Key.virt.inj this).symm⟩
end LedgerRules.Safe
namespace LedgerRules.Safe.Fam
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {z z' : WB W} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {ι : Bool}
abbrev dkb (F : Fam o P Hs) (z : WB W) := z.dkb o (F.at' z.t)
abbrev dks (F : Fam o P Hs) (z : WB W) := z.dks o (F.at' z.t)
variable (c : Cx o P D) (i : ∀ t, IsD ι (F.N t)) (H : F.Ok Sg D lv vs Z M)
include c i H
/-- Of two mined dummies with one key, at any distance: first date <= first epoch < second date (with b in the key: never). -/
theorem Ok.dlemma : (Z.flatMap fun z => (F.dkb z).map (z, ·)).Pairwise fun x y => x.2.1 = y.2.1 →
    x.2.2 ≤ x.1.b.x ∧ x.1.b.x < y.2.2 ∧ x.1.t / P.E ≤ y.2.2.toNat ∧ ι = false := by
  have e : (Z.flatMap fun z => (F.dkb z).map (z, ·)) = ((Z.flatMap fun z => (F.aps z).map (z, ·)).filter fun x => x.2.isV o (F.at' x.1.t)).map
      fun x => (x.1, (F.nk x.1 x.2).2) := by
    simp [filter_flatMap, map_flatMap, filter_map, Function.comp_def, WB.dkb]
  rw [e, pairwise_map, pairwise_filter]
  refine (H.key_once c).imp_of_mem fun {x y} mx my r v v' e => ?_
  obtain ⟨z, mz, mx⟩ := mem_flatMap.1 mx; obtain ⟨a, ma, rfl⟩ := mem_map.1 mx
  obtain ⟨z', mz', my⟩ := mem_flatMap.1 my; obtain ⟨a', ma', rfl⟩ := mem_map.1 my
  have u := (H.body z mz).1.dact (cx c _) (i _) ma v; have u' := (H.body z' mz').1.dact (cx c _) (i _) ma' v'
  simp only [nk, u.nk, u'.nk] at r e ⊢
  obtain ⟨⟨n, l, _, ex⟩, ag⟩ := H.dated c mz
  have lt : z.b.x.toNat < _ := Nat.lt_of_not_le fun g => r trivial trivial e ⟨n, l, ex,
    Nat.le_trans g (Nat.le_trans (Nat.le_of_eq ex.symm) (Nat.div_le_div_right (Nat.sub_le ..)))⟩
  refine ⟨u.le, lt, Nat.le_trans ag lt, Bool.eq_false_iff.2 fun j => ?_⟩
  rw [← (c.dk (u.calls (.head _)) (u'.calls (.head _)) e).2.2.2 j] at lt
  exact Nat.not_le.2 lt u.le
/-- ONCE. A key with its date runs once a chain; with b in the key, a key runs once. -/
theorem Ok.donce : (Z.flatMap F.dkb).Nodup ∧ (ι = true → (Z.flatMap F.dks).Nodup) := by
  have e : Z.flatMap F.dkb = (Z.flatMap fun z => (F.dkb z).map (z, ·)).map (·.2) := by simp [map_flatMap, Function.comp_def]
  have e' : Z.flatMap F.dks = (Z.flatMap fun z => (F.dkb z).map (z, ·)).map (·.2.1) := by simp [map_flatMap, Function.comp_def]; rfl
  rw [e, e', Nodup, Nodup, pairwise_map, pairwise_map]
  refine ⟨(H.dlemma c i).imp fun r e => ?_, fun j => (H.dlemma c i).imp fun r e => by simp [j] at r; exact r e⟩
  obtain ⟨a, b, _⟩ := r (congrArg _ e); rw [← e] at b; exact Nat.not_le.2 b a
omit H in
theorem vshare (h : F.B Sg D z) (h' : F.B Sg D z') {y} (v : F.virt z y) (v' : F.virt z' y) : ∃ u ∈ F.dks z, u ∈ F.dks z' := by
  obtain ⟨a, m, v, e⟩ := v; obtain ⟨a', m', v', e'⟩ := v'
  obtain ⟨_, _, p⟩ := h.ap m; obtain ⟨_, _, p'⟩ := h'.ap m'
  have u := p.dact (cx c _) (i _) v; have u' := p'.dact (cx c _) (i _) v'
  have w := p.nf; have w' := p'.nf
  refine ⟨_, mem_map_of_mem (mem_dkb.2 ⟨a, m, v, rfl⟩), mem_map.2 ⟨_, mem_dkb.2 ⟨a', m', v', rfl⟩, ?_⟩⟩
  rw [u.nk] at w ⊢; rw [u'.nk] at w' ⊢; rw [u.pair] at e; rw [u'.pair] at e'
  rcases e with e | e <;> rcases e' with e' | e'
  · exact nf_eq c w'.1 w.1 (e'.symm.trans e)
  · exact nf_eq c w'.2 w.1 (e'.symm.trans e)
  · exact nf_eq c w'.1 w.2 (e'.symm.trans e)
  · exact nf_eq c w'.2 w.2 (e'.symm.trans e)
/-- NO ROADBLOCK, every word: if the chain shows a word of a witnessed body, a mined bundle shares an input, the lane id or a
    dummy key with it (each needs the account's approval: authority, dauth) -/
theorem Ok.droad (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {g} (mg : g ∈ z.b.pairs) {d}
    (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) (e : d.2 = g.1 ∨ d.2 = g.2) :
    ∃ y ∈ Z, (∃ n ∈ (F.mv z).ins, n ∈ (F.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) ∨ ∃ u ∈ F.dks z, u ∈ F.dks y := by
  obtain ⟨y, my, a', ma', e'⟩ := H.shown c m
  obtain ⟨h', an'⟩ := H.body y my
  refine ⟨y, my, ?_⟩
  rcases H.word_share c h an h' an' mg (h'.aps_pairs (cx c _) ▸ mem_map_of_mem ma') e e' with ⟨r, q, q'⟩ | ⟨v, v'⟩
  · exact rootc c H h an h' an' q q'
  · exact .inr (.inr (vshare c i h h' v v'))
/-- with b in the key (ι = true), no word is ever shown twice, as with the empty slot -/
theorem Ok.dwords (j : ι = true) : (Z.flatMap fun z => z.b.pairs.flatMap fun g => [g.1, g.2]).Nodup := by
  refine nodup_flatMap.2 ⟨fun z m => (nodup_cons.1 (H.body z m).1.nodup).2,
    ((H.roots c).and (nodup_flatMap.1 ((H.donce c i).2 j)).2).imp_of_mem fun {y z} my mz r w a b => ?_⟩
  obtain ⟨g, mg, a⟩ := mem_flatMap.1 a; obtain ⟨g', mg', b⟩ := mem_flatMap.1 b
  rcases H.word_share c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 mg mg'
    (y := w) (by simpa using a) (by simpa using b) with ⟨x, p, q⟩ | ⟨v, v'⟩
  · exact r.1 x q p
  · obtain ⟨u, p, q⟩ := vshare c i (H.body y my).1 (H.body z mz).1 v v'; exact r.2 p q
end LedgerRules.Safe.Fam
#print axioms LedgerRules.Safe.BOk.dauth
#print axioms LedgerRules.Safe.BOk.dfiled
#print axioms LedgerRules.Safe.Fam.Ok.dlemma
#print axioms LedgerRules.Safe.Fam.Ok.donce
#print axioms LedgerRules.Safe.Fam.Ok.droad
#print axioms LedgerRules.Safe.Fam.Ok.dwords
