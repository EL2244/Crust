import LedgerRules.OneBody
/-! Witnessed chains under a schedule of parameters (Fam): births, shared roots, ledger laws, origin of shown words, words shown by spends.
    Free by height: C, maxN, room, branch, Virt, wallet dials; shape, check, builder, capacity of history; the authority
    instance. Fixed: tags, note, mk, Nf, E, L, lag, widths, MAX, window rule, files. A constant schedule is the case of fixed parameters. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
def upP (P v : Par) : Par :=
  { v with lgE := P.lgE, L := P.L, lag := P.lag, dI := P.dI, dH := P.dH, MAX := P.MAX, pid := P.pid, off := P.off }
def upH (Hs h : Hist) : Hist := { Hs with shape := h.shape, chk := h.chk, build := h.build, cap := h.cap }
structure Fam (o : Ops W) (P : Par) (Hs : Hist) where
  p : Nat → Par
  h : Nat → Hist
  Au : Nat → Auth
  N : ∀ t, Slot o (upP P (p t)) (upH Hs (h t))
  nf : ∀ t, (N t).nfC = (N 0).nfC
  ok : ∀ t, (upP P (p t)).Ok
def Fam.const (Au : Auth) (N : Slot o P Hs) (ok : P.Ok) : Fam o P Hs := ⟨fun _ => P, fun _ => Hs, fun _ => Au, fun _ => N, fun _ => rfl, fun _ => ok⟩
/-- calls that open note n under keys k -/
def openC (o : Ops W) (k : PK W) (n : Note W) : List (Call W) :=
  [cmC o (kOf (val o) n.rcm n.pk) n.psi n.v, (DomainTagNumber.k, [n.rcm, n.pk]), (DomainTagNumber.pk, [k.hd o, o.H DomainTagNumber.nk [k.nk]]),
   (DomainTagNumber.nk, [k.nk]), (DomainTagNumber.mk, [k.nk, k.hd o, n.rcm, n.psi])]
namespace Fam
variable (F : Fam o P Hs)
abbrev at' (t : Nat) : Par := upP P (F.p t)
abbrev B (Sg : W × W → Prop) (D : List (Call W)) (z : WB W) : Prop := BOk (F.Au z.t) (F.N z.t) Sg D z
abbrev aps (z : WB W) := z.aps o (F.at' z.t)
abbrev sps (z : WB W) := z.sps o (F.at' z.t)
abbrev mks (z : WB W) := z.mks o (F.at' z.t)
abbrev mv (z : WB W) := z.mv o (F.at' z.t)
abbrev virt (z : WB W) := z.virt o (F.at' z.t)
abbrev nk (z : WB W) (a : AP W) := a.nk o (F.at' z.t) z.b.x
abbrev ds (z : WB W) := z.ds o (F.at' z.t)
abbrev dk (z : WB W) := z.dk o (F.at' z.t)
abbrev ug (z : WB W) := z.ug o (F.at' z.t)
def sig : Sig (WB W) (AP W) (Mk W) W := { Safe.sig o P with sps := F.sps, mks := F.mks, us := F.ug }
/-- M: minted notes with their heights -/
structure Ok (Sg : W × W → Prop) (D : List (Call W)) (lv : List (List W)) (vs : List (View W)) (Z : List (WB W))
    (M : List (Nat × Mk W)) : Prop where
  body : ∀ z ∈ Z, F.B Sg D z ∧ Anch o P Hs lv vs z
  run : ∃ s, Run o P Hs vs s
  actsT : actsT vs = Z.flatMap fun z => z.b.pairs.map (z.t, z.b.x.toNat, ·)
  leaf : ∀ h l, lv[h]? = some l → ∀ y, y ∈ l → (∃ z ∈ Z, z.t = h ∧ y ∈ z.b.leaves) ∨ ∃ n, (h, n) ∈ M ∧ n.cm o = y
  mint : ∀ m ∈ M, cmC o m.2.k m.2.psi m.2.v ∈ D ∧ m.2.b = m.1 / P.E ∧ m.2.v ≤ P.MAX ∧ Tag o D DomainTagNumber.mt m.2.psi
  mintN : (M.map (·.2.psi)).Nodup
  sorted : Z.Pairwise fun y z => y.t ≤ z.t
  coins : Z.Pairwise fun y z => y.b.coin ≠ 0 → y.b.coin ≠ z.b.coin
  tree : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ D
  file : ∀ z ∈ Z, (F.N z.t).fileC vs ⊆ D
def Made (Z : List (WB W)) (M : List (Nat × Mk W)) (t : Nat) (n : Mk W) : Prop := (∃ z ∈ Z, z.t = t ∧ n ∈ F.mks z) ∨ (t, n) ∈ M
def sigM : Sig (WB W ⊕ Mk W) (AP W) (Mk W) W := ⟨Sum.elim F.sps fun _ => [], Sum.elim F.mks ([·]), Sum.elim F.ug ([·.psi]),
  F.sig.scm, F.sig.sb, F.sig.sv, F.sig.mcm, F.sig.mb, F.sig.mv⟩
def all (Z : List (WB W)) (M : List (Nat × Mk W)) : List (WB W ⊕ Mk W) := Z.reverse.map .inl ++ M.map (.inr ·.2)
theorem all_S (Z M) : F.sigM.S (all Z M) = F.sig.S Z.reverse := by simp [Sig.S, all, sigM, sig, flatMap_map, -map_reverse]
theorem all_M (Z M) : F.sigM.M (all Z M) = F.sig.M Z.reverse ++ M.map (·.2) := by
  simp [Sig.M, all, sigM, sig, flatMap_map, -map_reverse, ← map_eq_flatMap]
theorem mem_all {Z : List (WB W)} {M y} (m : y ∈ all Z M) : (∃ z ∈ Z, y = .inl z) ∨ ∃ x ∈ M, y = .inr x.2 := by
  simpa [all, eq_comm, -Prod.exists] using m
theorem Made.mem {F : Fam o P Hs} {Z M t n} (h : F.Made Z M t n) : n ∈ F.sig.M Z.reverse ++ M.map (·.2) :=
  mem_append.2 (h.imp (fun ⟨z, a, _, b⟩ => Sig.mem_M.2 ⟨z, mem_reverse.2 a, b⟩) mem_map_of_mem)
theorem Ok.acts {F : Fam o P Hs} {Sg D lv vs Z M} (h : F.Ok Sg D lv vs Z M) :
    acts vs = Z.flatMap fun z => z.b.pairs.map (z.b.x.toNat, ·) := acts_of h.actsT
theorem run_up {v h vs s} (r : Run o P Hs vs s) : Run o (upP P v) (upH Hs h) vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
theorem flat_sub {α β} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a <+ g a) : l.flatMap f <+ l.flatMap g := by
  induction l with
  | nil => exact .slnil
  | cons a l ih => exact (h a (.head _)).append (ih fun b m => h b (.tail _ m))
theorem pw_all {α ι} {l : List α} {R : ι → α → α → Prop} (h : ∀ i, l.Pairwise (R i)) : l.Pairwise fun a b => ∀ i, R i a b :=
  pairwise_iff_getElem.2 fun a b p q r i => pairwise_iff_getElem.1 (h i) a b p q r

variable {F} {Sg : W × W → Prop} {D : List (Call W)} {z z' : WB W} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)}
  {M : List (Nat × Mk W)} (c : Cx o P D)
include c
theorem cx (t) : Cx o (F.at' t) D := ⟨c.nc, c.num, F.ok t⟩
theorem nf_eq {t t' k k' j j'} (q : (F.N t).nfC k j ⊆ D) (q' : (F.N t').nfC k' j' ⊆ D)
    (e : Hs.Nf (val o) k j = Hs.Nf (val o) k' j') : k = k' := ((F.N 0).nf_inj c.nc (F.nf t ▸ q) (F.nf t' ▸ q') e).1
theorem nf_t {i k j y t} (q : (F.N i).nfC k j ⊆ D) (e : y = Hs.Nf (val o) k j) (g : Tag o D t y) : t = DomainTagNumber.nf ∨ 64 ≤ t ∧ t < 128 :=
  let ⟨_, r, t'⟩ := nf_tag (F.N i) q; c.tag (y := y) (e ▸ t') g ▸ r
theorem v_t {i y t} (g : Tag o D t y) (w : VT o D y ∨ ∃ k j, VT o D k ∧ (F.N i).nfC k j ⊆ D ∧ y = Hs.Nf (val o) k j) : t = DomainTagNumber.nf ∨ 64 ≤ t :=
  w.elim (fun w => .inr (Nat.le_trans (by decide) (c.vt g w))) fun ⟨_, _, _, q, e⟩ => (nf_t c q e g).imp_right (·.1)
theorem nf_v {i i' k j y} (m : Tag o D DomainTagNumber.mk k) (q : (F.N i).nfC k j ⊆ D) (e : y = Hs.Nf (val o) k j)
    (w : VT o D y ∨ ∃ k j, VT o D k ∧ (F.N i').nfC k j ⊆ D ∧ y = Hs.Nf (val o) k j) : False := by
  rcases w with ⟨t, l, g⟩ | ⟨_, _, v, q', e'⟩
  · have := nf_t c q e g; unfold DomainTagNumber.nf at this; omega
  · exact absurd (c.vt m (nf_eq c q q' (e.symm.trans e') ▸ v)) (by decide)
section
variable (h : F.B Sg D z) (h' : F.B Sg D z')
include h h'
theorem rho_share {k k'} (l : k < z.c) (l' : k' < z'.c) (e : (z.vw k).rho = (z'.vw k').rho) : ∃ r ∈ F.sig.roots z, r ∈ F.sig.roots z' := by
  obtain ⟨t, g, m, q, r⟩ := h.rho (cx c _) l
  obtain ⟨t', g', m', q', r'⟩ := h'.rho (cx c _) l'
  cases (c.two m m' (q ▸ q' ▸ e)).2; exact ⟨g, r, r'⟩
theorem A_share {k k'} (l : k < z.c) (l' : k' < z'.c) (e : z.A o k = z'.A o k') : ∃ r ∈ F.sig.roots z, r ∈ F.sig.roots z' :=
  rho_share c h h' l l' (congrArg (·.rho) (c.link (h.lkC l).2.1 (h'.lkC l').2.1 ((h.lkC l).2.2.symm.trans (e.trans (h'.lkC l').2.2))))
theorem share {n n'} (m : n ∈ F.mks z) (m' : n' ∈ F.mks z') (e : n.psi = n'.psi) : ∃ r ∈ F.sig.roots z, r ∈ F.sig.roots z' := by
  obtain ⟨_, _, _, _, k, l, a | ⟨s, a, b⟩⟩ := h.made (cx c _) m <;> obtain ⟨_, _, _, _, k', l', a' | ⟨s', a', b'⟩⟩ := h'.made (cx c _) m'
  · exact A_share c h h' l l' (a ▸ a' ▸ e)
  · cases c.tag (h.AT (cx c _) l) ⟨_, a', a ▸ e ▸ b'⟩
  · cases c.tag (h'.AT (cx c _) l') ⟨_, a, a' ▸ e ▸ b⟩
  · exact rho_share c h h' l l' (c.two a a' (b ▸ b' ▸ e)).1
theorem m_share (e : z.b.m o P = z'.b.m o P) : ∃ r ∈ F.sig.roots z, r ∈ F.sig.roots z' := by
  exact A_share c h h' (h.cells (cx c _)).1 (h'.cells (cx c _)).1 (by simp [WB.A, c.hd (mC_sub h.hd) (mC_sub h'.hd) h.short h'.short e])
theorem coin {u} (m : u ∈ z.us o) (m' : u ∈ z'.us o) : z.b.coin = z'.b.coin := by
  obtain ⟨_, a, e⟩ := h.us (cx c _) m; obtain ⟨_, a', e'⟩ := h'.us (cx c _) m'
  have s := h.short; have s' := h'.short
  simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s s'
  exact c.num _ _ s.2 s'.2 (by simpa using (c.nc.args a a' (e ▸ e')).2)
theorem ug_cases {u} (m : u ∈ F.ug z) (m' : u ∈ F.ug z') : u ∈ z.us o ∧ u ∈ z'.us o ∨ u ∈ F.ds z ∧ u ∈ F.ds z' := by
  obtain ⟨t, g, a⟩ := h.ug (cx c _) m; obtain ⟨t', g', a'⟩ := h'.ug (cx c _) m'
  cases c.tag g g'
  rcases a with ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> rcases a' with ⟨l', a'⟩ | ⟨l', a'⟩
  · exact .inl ⟨a, a'⟩
  · exact absurd l' (by decide)
  · exact absurd l' (by decide)
  · exact .inr ⟨a, a'⟩
/-- equal bare keys give equal rk and first index -/
theorem dk_same (e : F.dk z = F.dk z') : (z.lk o (F.at' z.t) (z.c - 1)).rk = (z'.lk o (F.at' z'.t) (z'.c - 1)).rk ∧ (z.vw (z.c - 1)).db = (z'.vw (z'.c - 1)).db := by
  obtain ⟨a, b, _⟩ := h.dkT (cx c _); obtain ⟨a', b', _⟩ := h'.dkT (cx c _)
  exact (c.two a a' (b.symm.trans (e.trans b'))).imp_right c.num.n
theorem ucm {u a} (m : u ∈ F.ug z) (m' : a ∈ F.sps z') : u ≠ a.cm o P := by
  intro e
  obtain ⟨_, _, p⟩ := h'.ap (mem_filter.1 m').1
  obtain ⟨t, g, r⟩ := h.ug (cx c _) m
  cases c.tag g (e ▸ (p.cmT : Tag o D DomainTagNumber.cm (a.cm o P)))
  rcases r with ⟨r, _⟩ | ⟨r, _⟩ <;> exact absurd r (by decide)
end
variable (H : F.Ok Sg D lv vs Z M)
include H
theorem Ok.made {i l y} (e : lv[i]? = some l) (m : y ∈ l) (t : Tag o D DomainTagNumber.cm y) :
    ∃ n, F.Made Z M i n ∧ n.cm o = y ∧ cmC o n.k n.psi n.v ∈ D ∧ n.b = i / P.E ∧ n.v ≤ P.MAX := by
  rcases H.leaf i l e y m with ⟨z, mz, rfl, q⟩ | ⟨n, mn, q⟩
  · obtain ⟨n, mn, q⟩ := (H.body z mz).1.leaf (cx c _) q t
    obtain ⟨a, b, d, _⟩ := (H.body z mz).1.made (cx c _) mn
    exact ⟨n, .inl ⟨z, mz, rfl, mn⟩, q, a, b, d⟩
  · obtain ⟨a, b, d, _⟩ := H.mint _ mn; exact ⟨n, .inr mn, q, a, b, d⟩
/-- a word that climbs to the note root of an anchored cell is a leaf of a block below the anchor -/
theorem Ok.under (an : Anch o P Hs lv vs z) {k x} {p : Po W} (lt : k < z.c) (cl : climbC o DomainTagNumber.nd x p.path ⊆ D)
    (len : p.path.length = P.dI + P.dH) (e : AppendTrees.climb (nd o DomainTagNumber.nd) x p.path = (z.vw k).rt) (nz : x ≠ zero o) :
    ∃ i l, lv[i]? = some l ∧ x ∈ l ∧ (p.b (val o) P).toNat = i / P.E ∧ ∃ n ≤ z.t, i < n ∧ P.x n = z.b.x.toNat := by
  obtain ⟨n, l, _, ex, rt, _⟩ := an k lt
  obtain ⟨ls, q, m⟩ := c.nc.climb2 cl (H.tree n) len nz (rt ▸ e)
  rw [getElem?_take] at q; split at q
  · exact ⟨_, ls, q, m, birth_eq c.ok len, n, l, by omega, ex⟩
  · cases q
theorem Ok.birth (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {a} (m : a ∈ F.sps z) :
    ∃ i < z.t, ∃ n, F.Made Z M i n ∧ n.cm o = a.cm o P ∧ n.b = (a.p.b (val o) P).toNat ∧ n.v = a.p.v ∧
      n.psi = a.p.f ∧ ∃ m ≤ z.t, P.x m = z.b.x.toNat ∧ n.b ≤ (m - 1) / P.E := by
  obtain ⟨ma, s⟩ := mem_filter.1 m
  obtain ⟨k, _, p⟩ := h.ap ma
  obtain ⟨i, l, el, q, eb, n, l1, l2, ex⟩ := H.under c an p.lt (p.path (cx c _) s).1 p.len (p.path (cx c _) s).2 (c.nz p.cmT)
  obtain ⟨b, mb, en, cn, bn, _⟩ := H.made c el q p.cmT
  obtain ⟨_, e2, e3⟩ := c.cm cn (p.pos (.head _)) en
  exact ⟨i, by omega, b, mb, en, bn.trans eb.symm, e3, e2.trans (sp_eq c.ok.on s _).2.2.1,
    n, l1, ex, bn ▸ Nat.div_le_div_right (by omega)⟩
theorem Ok.shown {d} (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) : ∃ z ∈ Z, ∃ g ∈ z.b.pairs, d.2 = g.1 ∨ d.2 = g.2 := by
  obtain ⟨g, mg, m⟩ := mem_flatMap.1 m
  rw [H.acts] at mg
  obtain ⟨z, mz, mg⟩ := mem_flatMap.1 mg
  obtain ⟨a, ma, rfl⟩ := mem_map.1 mg
  simp only [ChainCircuits.dated, mem_cons, not_mem_nil, or_false] at m
  exact ⟨z, mz, a, ma, m.imp (congrArg Prod.snd) (congrArg Prod.snd)⟩
/-- no two actions show one key, if the later names a birth below an anchor of the earlier -/
theorem Ok.key_once : (Z.flatMap fun z => (F.aps z).map (z, ·)).Pairwise fun x y => (F.nk x.1 x.2).1 = true → (F.nk y.1 y.2).1 = true →
    (F.nk x.1 x.2).2.1 = (F.nk y.1 y.2).2.1 →
    ¬ ∃ m ≤ x.1.t, P.x m = x.1.b.x.toNat ∧ (F.nk y.1 y.2).2.2.toNat ≤ (m - 1) / P.E := by
  obtain ⟨s, r⟩ := H.run
  have R := pw_all fun y : {y // y ∈ Z} => (F.N y.1.t).once (run_up r) c.nc (H.file _ y.2) fun d m =>
    let ⟨z, mz, _, ma, e⟩ := H.shown c m; (H.body z mz).1.word_nz (cx c _) ma e
  have e1 : ((Z.flatMap fun z => (F.aps z).map (z, ·)).map fun x => (x.1.t, x.1.b.x.toNat, x.2.g)) <+ ChainCircuits.actsT vs := by
    rw [H.actsT, map_flatMap]
    exact flat_sub fun z m => by
      have := ((H.body z m).1.aps_sub (cx c _)).map (z.t, z.b.x.toNat, ·); rw [map_map] at this; rw [map_map]; exact this
  replace R := pairwise_map.1 (R.sublist e1)
  refine R.imp_of_mem fun {x y} mx my R s s' e eb => ?_
  obtain ⟨z, mz, mx⟩ := mem_flatMap.1 mx; obtain ⟨a, ma, rfl⟩ := mem_map.1 mx
  obtain ⟨z', mz', my⟩ := mem_flatMap.1 my; obtain ⟨a', ma', rfl⟩ := mem_map.1 my
  obtain ⟨h', an'⟩ := H.body z' mz'
  obtain ⟨k, _, p⟩ := (H.body z mz).1.ap ma; obtain ⟨k', _, p'⟩ := h'.ap ma'
  obtain ⟨n, _, l, ex, _, sn, rn, hr⟩ := an' k' p'.lt
  obtain ⟨q1, q2, q3, q4⟩ := h'.hist (F.ok _).on p' (sn := sn) s' hr
  have g : Shows o Hs (F.nk z a).2.1 (z.b.x.toNat, a.g) := p.keyed s
  exact R ⟨z', mz'⟩ _ _ n sn _ _ (e ▸ g :) (p'.keyed s') eb l ex (run_up rn) (by rw [← s']; exact q1) q2 q3 q4
theorem Ok.once : (F.sig.S Z).Pairwise fun p q => p.cm o P = q.cm o P → (p.p.b (val o) P).toNat ≠ (q.p.b (val o) P).toNat := by
  have e2 : F.sig.S Z = ((Z.flatMap fun z => (F.aps z).map (z, ·)).filter (·.2.p.sp)).map (·.2) := by
    simp [Sig.S, sig, filter_flatMap, map_flatMap, filter_map, Function.comp_def]; rfl
  rw [e2, pairwise_map, pairwise_filter]
  refine (H.key_once c).imp_of_mem fun {x y} mx my R s s' e eb => ?_
  obtain ⟨z, mz, mx⟩ := mem_flatMap.1 mx; obtain ⟨a, ma, rfl⟩ := mem_map.1 mx
  obtain ⟨z', mz', my⟩ := mem_flatMap.1 my; obtain ⟨a', ma', rfl⟩ := mem_map.1 my
  obtain ⟨h, an⟩ := H.body z mz
  obtain ⟨k, _, p⟩ := h.ap ma; obtain ⟨k', _, p'⟩ := (H.body z' mz').1.ap ma'
  obtain ⟨e1, e2, e3, e4, _⟩ := c.scm (r := a.rho) (r' := a'.rho) p.pos p'.pos s s' e
  obtain ⟨_, _, _, _, _, b1, _, _, b2⟩ := H.birth c h an (mem_filter.2 ⟨ma, s⟩)
  simp only [nk, p.spk (cx c _) s, p'.spk (cx c _) s'] at R
  exact R trivial trivial (by simp only [AP.mkk, Pos.mkk, e1, e2, e3, e4]; rfl) (show ∃ m ≤ z.t, P.x m = _ ∧ (a'.p.b (val o) P).toNat ≤ (m - 1) / P.E from eb ▸ b1 ▸ b2)
theorem Ok.sharePsi : F.sigM.Share (·.psi) (all Z M) := by
  have x : ∀ z ∈ Z, ∀ n ∈ F.mks z, ∀ m ∈ M, n.psi ≠ m.2.psi := fun z mz n mn m mm e => by
    have t := (H.mint m mm).2.2.2
    obtain ⟨_, _, _, _, k, l, a | ⟨s, a, b⟩⟩ := (H.body z mz).1.made (cx c _) mn
    · cases c.tag t (e ▸ a ▸ (H.body z mz).1.AT (cx c _) l)
    · cases c.tag t ⟨_, a, e ▸ b⟩
  intro y my z mz n m n' m' e
  replace my := mem_all my; replace mz := mem_all mz
  rcases my with ⟨y, my, rfl⟩ | ⟨y, my, rfl⟩ <;> rcases mz with ⟨z, mz, rfl⟩ | ⟨z, mz, rfl⟩
  · exact share c (H.body y my).1 (H.body z mz).1 m m' e
  · cases mem_singleton.1 m'; exact (x y my n m z mz e).elim
  · cases mem_singleton.1 m; exact (x z mz n' m' y my e.symm).elim
  · cases mem_singleton.1 m; cases mem_singleton.1 m'; exact ⟨_, .head _, mem_singleton.2 e⟩
/-- once a bare key is shown, no later bundle grounds on it -/
theorem Ok.dd : Z.Pairwise fun y z => y.isB o (y.b.dp o) → (y.vw (y.c - 1)).db ≤ y.b.x → F.dk y ∉ F.ds z := by
  obtain ⟨s, r⟩ := H.run
  have R := pw_all fun y : {y // y ∈ Z} => (F.N y.1.t).once (run_up r) c.nc (H.file _ y.2) fun d m =>
    let ⟨z, mz, _, ma, e⟩ := H.shown c m; (H.body z mz).1.word_nz (cx c _) ma e
  rw [H.actsT] at R
  refine (pairwise_flatMap.1 R).2.imp_of_mem fun {y z} my mz R b l m => ?_
  obtain ⟨h, an⟩ := H.body y my; obtain ⟨h', an'⟩ := H.body z mz
  obtain ⟨e, b', _, bd⟩ := h'.ds (cx c _) m
  have lt : z.c - 1 < z.c := by have := (h'.cells (cx c _)).1; omega
  obtain ⟨n, _, ln, ex, _, sn, rn, hr⟩ := an' _ lt
  obtain ⟨n1, l1, _, ex1, _⟩ := an 0 (h.cells (cx c _)).1
  obtain ⟨q1, q2, q3, q4⟩ := h'.hist0 lt (sn := sn) hr
  refine R _ (mem_map_of_mem (mem_of_mem_drop b.mem)) _ (mem_map_of_mem (mem_of_mem_drop b'.mem)) ⟨z, mz⟩ (F.dk z) (z.vw (z.c - 1)).db n sn _ _
    (by have := h.bare (cx c _) b; rwa [show y.dk o (F.at' y.t) = F.dk z from e] at this) (h'.bare (cx c _) b') ⟨n1, l1, ex1, ?_⟩ ln ex (run_up rn)
    (lend_bd (F.ok _).on (by rw [q1]; exact (F.ok _).C.1) bd) q2 q3 q4
  rw [← (dk_same c h h' e).2]
  exact Nat.le_trans (UInt64.le_iff_toNat_le.1 l) (ex1 ▸ Nat.div_le_div_right (Nat.sub_le ..))
theorem Ok.uu : Z.reverse.Pairwise fun y z => ∀ u ∈ F.ug y, u ∉ F.ug z := pairwise_reverse.2 ((H.coins.and (H.dd c)).imp_of_mem fun my mz r _ m m' =>
  (ug_cases c (H.body _ my).1 (H.body _ mz).1 m' m).elim
    (fun ⟨m', m⟩ => r.1 ((H.body _ my).1.us (cx c _) m').1 (coin c (H.body _ my).1 (H.body _ mz).1 m' m))
    fun ⟨m', m⟩ => let ⟨e, b, l, _⟩ := (H.body _ my).1.ds (cx c _) m'; r.2 b l (e ▸ m :))
theorem Ok.onceR : (F.sig.S Z.reverse).Pairwise fun p q => F.sig.scm p = F.sig.scm q → F.sig.sb p ≠ F.sig.sb q :=
  (((reverse_perm Z).flatMap_right _).pairwise_iff fun r e q => r e.symm q.symm).2 (H.once c)
theorem Ok.loc : ∀ y ∈ all Z M, ((F.sigM.mks y).map (·.cm o)).Nodup ∧ ((F.sigM.mks y).map (·.psi)).Nodup ∧
    ∀ n ∈ F.sigM.mks y, cmC o n.k n.psi n.v ∈ D := fun y my => by
  replace my := mem_all my; rcases my with ⟨y, my, rfl⟩ | ⟨y, my, rfl⟩
  · have h := (H.body y my).1; exact ⟨(h.loc (cx c _)).1, (h.loc (cx c _)).2, fun n m => (h.made (cx c _) m).1⟩
  · simpa [sigM] using (H.mint y my).1
/-- The ledger laws, with mints. -/
theorem Ok.lawsM : F.sigM.Laws (all Z M) where
  born := born_of (Sum.elim (fun z : WB W => z.t + 1) fun _ => 0) (pairwise_append.2 ⟨pairwise_map.2 (pairwise_reverse.2 (H.sorted.imp Nat.succ_le_succ)),
      pairwise_map.2 (pairwise_of_forall fun _ _ => Nat.le_refl 0), fun _ _ _ m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact Nat.zero_le _⟩)
    fun y my _ mp => by
      replace my := mem_all my; rcases my with ⟨y, my, rfl⟩ | ⟨y, my, rfl⟩
      · obtain ⟨i, l, n, ⟨x, mx, rfl, mn⟩ | mn, e1, e2, e3, _⟩ := H.birth c (H.body y my).1 (H.body y my).2 mp
        · exact ⟨.inl x, mem_append_left _ (mem_map_of_mem (mem_reverse.2 mx)), Nat.succ_lt_succ l, n, mn, e1, e2, congrArg UInt64.toNat e3⟩
        · exact ⟨.inr n, mem_append_right _ (mem_map.2 ⟨_, mn, rfl⟩), Nat.succ_pos _, n, .head _, e1, e2, congrArg UInt64.toNat e3⟩
      · cases mp
  once := F.all_S Z M ▸ H.onceR c
  share y my z mz n m n' m' e := H.sharePsi c y my z mz n m n' m' (c.cm ((H.loc c y my).2.2 n m) ((H.loc c z mz).2.2 n' m') e).2.1
  uu := pairwise_append.2 ⟨pairwise_map.2 (H.uu c), pairwise_map.2 ((pairwise_map.1 H.mintN).imp fun r _ a b =>
      r ((mem_singleton.1 a).symm.trans (mem_singleton.1 b))), fun _ a _ b u p q => by
    obtain ⟨y, my, rfl⟩ := mem_map.1 a; obtain ⟨x, mx, rfl⟩ := mem_map.1 b
    obtain ⟨t, g, r⟩ := (H.body y (mem_reverse.1 my)).1.ug (cx c _) p
    cases c.tag g (mem_singleton.1 q ▸ (H.mint x mx).2.2.2)
    rcases r with ⟨r, _⟩ | ⟨r, _⟩ <;> exact absurd r (by decide)⟩
  ua y my u m a mp := by
    obtain ⟨z, mz, q⟩ := Sig.mem_S.1 (F.all_S Z M ▸ mp)
    have h := (H.body z (mem_reverse.1 mz)).1
    replace my := mem_all my; rcases my with ⟨y, my, rfl⟩ | ⟨y, my, rfl⟩
    · exact ucm c (H.body y my).1 h m q
    · intro e; obtain ⟨_, _, p⟩ := h.ap (mem_filter.1 q).1
      have t : Tag o D DomainTagNumber.cm u := e ▸ p.cmT
      cases c.tag (H.mint y my).2.2.2 (mem_singleton.1 m ▸ t)
  loc y my := (H.loc c y my).1
omit H in
theorem Ok.laws (H : F.Ok Sg D lv vs Z []) : F.sig.Laws Z.reverse :=
  have L := H.lawsM c
  have i : ∀ {y}, y ∈ Z.reverse → .inl y ∈ all Z [] := fun m => mem_append_left _ (mem_map_of_mem m)
  ⟨born_of (·.t) (pairwise_reverse.2 H.sorted) fun y my _ mp => by
      obtain ⟨h, an⟩ := H.body y (mem_reverse.1 my)
      obtain ⟨_, l, n, ⟨x, mx, rfl, mn⟩ | ⟨⟨⟩⟩, e1, e2, e3, _⟩ := H.birth c h an mp
      exact ⟨x, mem_reverse.2 mx, l, n, mn, e1, e2, congrArg UInt64.toNat e3⟩,
    H.onceR c, fun _ a _ b => L.share _ (i a) _ (i b), H.uu c, fun _ a u m p q => L.ua _ (i a) u m p (F.all_S Z [] ▸ q),
    fun _ a => L.loc _ (i a)⟩
theorem Ok.roots : Z.Pairwise fun y z => ∀ r ∈ F.sig.roots z, r ∉ F.sig.roots y :=
  pairwise_reverse.1 (pairwise_map.1 (pairwise_append.1 (H.lawsM c).unique.2.2).1)
theorem Ok.psiN : ((F.sig.M Z.reverse ++ M.map (·.2)).map (·.psi)).Nodup :=
  F.all_M Z M ▸ (H.lawsM c).label (·.psi) (H.sharePsi c) fun y my => (H.loc c y my).2.1
theorem Ok.psi {t t' n n'} (m : F.Made Z M t n) (m' : F.Made Z M t' n') (e : n.psi = n'.psi) : n = n' :=
  inj_on_of_nodup_map (H.psiN c) m.mem m'.mem e
section
variable (h : F.B Sg D z) (an : Anch o P Hs lv vs z) (h' : F.B Sg D z') (an' : Anch o P Hs lv vs z')
include h an h' an'
theorem Ok.same_note {a a'} (m : a ∈ F.sps z) (m' : a' ∈ F.sps z') (e : a.cm o P = a'.cm o P ∨ a.mkk o P = a'.mkk o P) :
    a.note o P = a'.note o P := by
  obtain ⟨ma, s⟩ := mem_filter.1 m; obtain ⟨ma', s'⟩ := mem_filter.1 m'
  obtain ⟨_, _, p⟩ := h.ap ma; obtain ⟨_, _, p'⟩ := h'.ap ma'
  have e : a.cm o P = a'.cm o P := e.elim id fun e => by
    obtain ⟨_, _, n, mn, e1, _, _, e2, _⟩ := H.birth c h an m
    obtain ⟨_, _, n', mn', e1', _, _, e2', _⟩ := H.birth c h' an' m'
    rw [← e1, ← e1', H.psi c mn mn' (by rw [e2, e2', (c.smk (r := a.rho) (r' := a'.rho) p.pos p'.pos s s' e).2.2.2])]
  obtain ⟨e1, e2, e3, e4, e5⟩ := c.scm (r := a.rho) (r' := a'.rho) p.pos p'.pos s s' e
  simp [AP.note, Pos.y, s, s', e1, e2, e3, e4, e5]
theorem Ok.word_share {g g' y} (mg : g ∈ z.b.pairs) (mg' : g' ∈ z'.b.pairs) (e : y = g.1 ∨ y = g.2) (e' : y = g'.1 ∨ y = g'.2) :
    (∃ r ∈ F.sig.roots z, r ∈ F.sig.roots z') ∨ F.virt z y ∧ F.virt z' y := by
  rcases h.wordP (cx c _) mg e with ⟨a, -, s, k, j, q, e⟩ | ⟨_, s, w⟩ | ⟨s, w⟩ <;> rcases h'.wordP (cx c _) mg' e' with ⟨a', -, s', k', j', q', e'⟩ | ⟨_, s', w'⟩ | ⟨s', w'⟩
  · have := congrArg (Note.cm o) (H.same_note c h an h' an' s s' (.inr (nf_eq c q q' (e.symm.trans e'))))
    rw [note_cm (mem_filter.1 s).2, note_cm (mem_filter.1 s').2] at this
    exact .inl ⟨_, mem_append_left _ (mem_map_of_mem s), mem_append_left _ (mem_map.2 ⟨_, s', this.symm⟩)⟩
  · rcases w' with ⟨_, t⟩ | ⟨_, t⟩ <;> exact absurd (nf_t c q e t) (by decide)
  · exact (nf_v c k q e w').elim
  · rcases w with ⟨_, t⟩ | ⟨_, t⟩ <;> exact absurd (nf_t c q' e' t) (by decide)
  · refine .inl (share c h h' s s' ?_)
    rcases w with ⟨e, t⟩ | ⟨e, t⟩ <;> rcases w' with ⟨e', t'⟩ | ⟨e', t'⟩
    · exact (c.cm (h.made (cx c _) s).1 (h'.made (cx c _) s').1 (e.symm.trans e')).2.1
    · cases c.tag t t'
    · cases c.tag t t'
    · exact e.symm.trans e'
  · rcases w with ⟨_, t⟩ | ⟨_, t⟩ <;> exact absurd (v_t c t w') (by decide)
  · exact (nf_v c k' q' e' w).elim
  · rcases w' with ⟨_, t⟩ | ⟨_, t⟩ <;> exact absurd (v_t c t w) (by decide)
  · exact .inr ⟨s, s'⟩
theorem Ok.root_cases {r} (q : r ∈ F.sig.roots z) (q' : r ∈ F.sig.roots z') :
    (∃ n ∈ (F.mv z).ins, n ∈ (F.mv z').ins) ∨ (z.b.coin ≠ 0 ∧ z'.b.coin = z.b.coin) ∨ ∃ u ∈ F.ds z, u ∈ F.ds z' := by
  rcases mem_append.1 q with q | q <;> rcases mem_append.1 q' with q' | q'
  · obtain ⟨b, mb, eb⟩ := mem_map.1 q; obtain ⟨b', mb', eb'⟩ := mem_map.1 q'
    exact .inl ⟨_, mem_map_of_mem mb, mem_map.2 ⟨_, mb', (H.same_note c h an h' an' mb mb' (.inl (eb.trans eb'.symm))).symm⟩⟩
  · obtain ⟨b, mb, eb⟩ := mem_map.1 q; exact (ucm c h' h q' mb eb.symm).elim
  · obtain ⟨b, mb, eb⟩ := mem_map.1 q'; exact (ucm c h h' q mb eb.symm).elim
  · exact .inr ((ug_cases c h h' q q').imp (fun ⟨q, q'⟩ => ⟨(h.us (cx c _) q).1, coin c h' h q' q⟩) fun x => ⟨_, x⟩)
end
theorem Ok.noRoadblock (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {g} (mg : g ∈ z.b.pairs) {d}
    (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) (e : d.2 = g.1 ∨ d.2 = g.2) (nv : ¬ F.virt z d.2) :
    ∃ y ∈ Z, (∃ n ∈ (F.mv z).ins, n ∈ (F.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) ∨ ∃ u ∈ F.ds z, u ∈ F.ds y := by
  obtain ⟨y, my, a', ma', e'⟩ := H.shown c m
  obtain ⟨h', an'⟩ := H.body y my
  obtain ⟨r, q, q'⟩ := (H.word_share c h an h' an' mg ma' e e').resolve_right fun v => nv v.1
  exact ⟨y, my, H.root_cases c h an h' an' q q'⟩
theorem Ok.words (nv : ∀ z ∈ Z, ∀ y, ¬ F.virt z y) : (Z.flatMap fun z => z.b.pairs.flatMap fun g => [g.1, g.2]).Nodup := by
  refine nodup_flatMap.2 ⟨fun z m => (nodup_cons.1 (H.body z m).1.nodup).2,
    (H.roots c).imp_of_mem fun {y z} my mz r w a b => ?_⟩
  obtain ⟨g, mg, a⟩ := mem_flatMap.1 a; obtain ⟨g', mg', b⟩ := mem_flatMap.1 b
  obtain ⟨x, p, q⟩ := (H.word_share c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 mg mg'
    (y := w) (by simpa using a) (by simpa using b)).resolve_right fun v => nv y my w v.1
  exact r x q p
variable {k : PK W} {n : Note W} (oc : openC o k n ⊆ D)
include oc
theorem Ok.leaf_made {l} (ml : l ∈ lv) (m : n.cm o ∈ l) :
    ∃ t x, F.Made Z M t x ∧ x.cm o = n.cm o ∧ x.psi = n.psi ∧ x.v = n.v ∧ n.v ≤ P.MAX := by
  obtain ⟨i, el⟩ := getElem?_of_mem ml
  obtain ⟨x, mx, e, q, _, v⟩ := H.made c el m ⟨_, oc (.head _), rfl⟩
  obtain ⟨_, e1, e2⟩ := c.cm q (oc (.head _)) e
  exact ⟨i, x, mx, e, e1, e2, e2 ▸ v⟩
variable (pk : n.pk = k.pk o P)
include pk
theorem Ok.noBurn {l} (ml : l ∈ lv) (m : n.cm o ∈ l) {j d} (q : (F.N 0).nfC (k.mkk o P n) j ⊆ D) (md : d ∈ ChainCircuits.shown (ChainCircuits.acts vs))
    (e : d.2 = Hs.Nf (val o) (k.mkk o P n) j) : ∃ z ∈ Z, n ∈ (F.mv z).ins := by
  obtain ⟨y, my, g, mg, e'⟩ := H.shown c md
  obtain ⟨h, an⟩ := H.body y my
  have km : k.mkk o P n = o.H DomainTagNumber.mk [k.nk, k.hd o, n.rcm, n.psi] := by simp [PK.mkk, mkOf, u_on c.ok.on]
  rcases h.wordP (cx c _) mg e' with ⟨a, -, s, _, j', q', e'⟩ | ⟨_, _, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
  · have sp := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap (mem_filter.1 s).1
    have := (c.nc.args (oc (by simp [openC])) (p.pos (by simp [posC, sp]))
      (km.symm.trans ((nf_eq c q q' (e.symm.trans e')).trans (sp_eq c.ok.on sp a.rho).2.2.2))).2
    simp only [cons.injEq, and_true] at this
    obtain ⟨e1, e2, e3, e4⟩ := this
    obtain ⟨_, _, b, mb, _, _, v, f, _⟩ := H.birth c h an s
    obtain ⟨_, b', mb', _, f', v', _⟩ := H.leaf_made c oc ml m
    cases H.psi c mb mb' (by rw [f, f', e4])
    refine ⟨y, my, mem_map.2 ⟨a, s, show a.note o P = n from ?_⟩⟩
    cases n; simp only [PK.pk] at *
    simp [AP.note, Pos.y, sp, pk, e1, e2, e3, e4, ← v, v']
  · exact absurd (nf_t c q e t) (by decide)
  · exact absurd (nf_t c q e t) (by decide)
  · exact (nf_v c ⟨_, oc (by simp [openC]), km⟩ q e w).elim
omit H in
theorem mk_of {a : AP W} (s : a.p.sp = true) (pc : posC o P a.rho a.p ⊆ D) (e : a.cm o P = n.cm o) : a.mkk o P = k.mkk o P n := by
  obtain ⟨q2, q3, q4, _⟩ := sp_eq (o := o) c.ok.on s a.rho
  obtain ⟨e1, e2, _⟩ := c.cm (pc (.head _)) (oc (.head _)) e
  simp only [posC, openC, s, ite_true, cons_subset] at pc oc
  obtain ⟨e3, e4⟩ := c.two pc.2.2.2.1 oc.2.1 (q3 ▸ e1)
  rw [q2, pk, PK.pk, u_on c.ok.on] at e4
  obtain ⟨e5, e6⟩ := c.two pc.2.2.1 oc.2.2.1 e4
  have e7 : a.p.x = k.nk := by simpa using (c.nc.args pc.2.1 oc.2.2.2.1 e6).2
  simp [AP.mkk, Pos.mkk, PK.mkk, e3, e5, e7, ← e2, q4]
theorem Ok.spent_shows (mz : z ∈ Z) {a} (m : a ∈ F.sps z) (e : a.cm o P = n.cm o) :
    ∃ g ∈ ChainCircuits.acts vs, g.1 ≤ P.x vs.length ∧ g.2.1 = Hs.Nf (val o) (k.mkk o P n) (.ofNat g.1) := by
  obtain ⟨ma, s⟩ := mem_filter.1 m
  have h := (H.body z mz).1
  obtain ⟨_, _, p⟩ := h.ap ma
  obtain ⟨_, _, l, ex, _⟩ := (H.body z mz).2 _ p.lt
  refine ⟨(z.b.x.toNat, a.g), H.acts ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem (h.memP (cx c _) ma)⟩,
    ex ▸ Nat.div_le_div_right (by omega), (p.shows (cx c _) s).1.trans (congrArg (Hs.Nf (val o) · _) (show a.mkk o P = _ from ?_))⟩
  exact mk_of c oc pk s p.pos e
end Fam
end LedgerRules.Safe
