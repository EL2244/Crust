import LedgerRules.ParamSchedule
/-! Witnessed chains under fixed parameters: the scheduled statements at the constant schedule. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop}
  {D : List (Call W)} {z z' : WB W} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)}
theorem no_virt (e : P.vt.on = false) {y} (v : z.virt o P y) : ∃ g, z.isB o g ∧ (y = g.1 ∨ y = g.2) :=
  v.resolve_left fun ⟨_, _, v, _⟩ => by simp [isV_on v] at e
/-- a word of an action is not a word of the bare pair -/
theorem BOk.real (h : BOk Au N Sg D z) (e : P.vt.on = false) {g y} (m : g ∈ z.b.pairs.take z.b.n.toNat) (q : y = g.1 ∨ y = g.2) : ¬ z.virt o P y := fun v => by
  obtain ⟨g', b, q'⟩ := no_virt e v
  have n := (nodup_cons.1 h.nodup).2
  rw [← take_append_drop z.b.n.toNat z.b.pairs, flatMap_append] at n
  exact (nodup_append.1 n).2.2 y (mem_flatMap.2 ⟨g, m, by simpa using q⟩) y (mem_flatMap.2 ⟨g', b.mem, by simpa using q'⟩) rfl
variable (c : Cx o P D)
include c
theorem BOk.share (h : BOk Au N Sg D z) (h' : BOk Au N Sg D z') {n n'} (m : n ∈ z.mks o P) (m' : n' ∈ z'.mks o P) (e : n.psi = n'.psi) :
    ∃ r ∈ z.roots o P, r ∈ z'.roots o P := (Fam.share (F := .const Au N c.ok) c h h' m m' e :)
theorem BOk.m_share (h : BOk Au N Sg D z) (h' : BOk Au N Sg D z') (e : z.b.m o P = z'.b.m o P) :
    ∃ r ∈ z.roots o P, r ∈ z'.roots o P := (Fam.m_share (F := .const Au N c.ok) c h h' e :)
variable (H : COk Au N Sg D lv vs Z)
include H
theorem COk.fam : (Fam.const Au N c.ok).Ok Sg D lv vs Z [] :=
  ⟨H.body, H.run, H.actsT, fun h l e y m => .inl ((H.leaf h l e y).1 m), nofun, .nil, H.sorted, H.coins, H.tree, fun _ _ => H.file⟩
theorem COk.under (an : Anch o P Hs lv vs z) {k a} (p : APk N D z k a) (s : (a.p.leaf (val o) P a.rho z.b.x).1 = true)
    (nz : (a.p.leaf (val o) P a.rho z.b.x).2 ≠ zero o) : ∃ y ∈ Z, (a.p.leaf (val o) P a.rho z.b.x).2 ∈ y.b.leaves ∧
      (a.p.b (val o) P).toNat = y.t / P.E ∧ ∃ n ≤ z.t, y.t < n ∧ P.x n = z.b.x.toNat := by
  obtain ⟨i, l, e, m, r⟩ := (H.fam c).under c an p.lt p.climb p.len (by have := p.ok.path; rw [← p.rho, p.e] at this; exact this s) nz
  obtain ⟨y, my, rfl, q⟩ := (H.leaf i l e _).1 m; exact ⟨y, my, q, r⟩
theorem COk.birth (h : BOk Au N Sg D z) (an : Anch o P Hs lv vs z) {a} (m : a ∈ z.sps o P) :
    ∃ y ∈ Z, y.t < z.t ∧ ∃ n ∈ y.mks o P, n.cm o = a.cm o P ∧ n.b = (a.p.b (val o) P).toNat ∧ n.v = a.p.v ∧
      n.psi = a.p.f ∧ ∃ m ≤ z.t, P.x m = z.b.x.toNat ∧ n.b ≤ (m - 1) / P.E := by
  obtain ⟨_, l, n, ⟨x, mx, rfl, mn⟩ | ⟨⟨⟩⟩, e⟩ := (H.fam c).birth c h an m; exact ⟨x, mx, l, n, mn, e⟩
theorem COk.shown {d} (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) : ∃ z ∈ Z, ∃ g ∈ z.b.pairs, d.2 = g.1 ∨ d.2 = g.2 := ((H.fam c).shown c m :)
theorem COk.key_once : (Z.flatMap fun z => (z.aps o P).map (z, ·)).Pairwise fun x y => (x.2.nk o P x.1.b.x).1 = true →
    (y.2.nk o P y.1.b.x).1 = true → (x.2.nk o P x.1.b.x).2.1 = (y.2.nk o P y.1.b.x).2.1 →
    ¬ ∃ m ≤ x.1.t, P.x m = x.1.b.x.toNat ∧ (y.2.nk o P y.1.b.x).2.2.toNat ≤ (m - 1) / P.E := ((H.fam c).key_once c :)
/-- The ledger laws hold on every witnessed chain. -/
theorem COk.laws : (sig o P).Laws Z.reverse := ((H.fam c).laws c :)
/-- psi never repeats -/
theorem COk.psi {y y' n n'} (my : y ∈ Z) (my' : y' ∈ Z) (m : n ∈ y.mks o P) (m' : n' ∈ y'.mks o P) (e : n.psi = n'.psi) : n = n' :=
  (H.fam c).psi c (.inl ⟨y, my, rfl, m⟩) (.inl ⟨y', my', rfl, m'⟩) e
section
variable (h : BOk Au N Sg D z) (an : Anch o P Hs lv vs z) (h' : BOk Au N Sg D z') (an' : Anch o P Hs lv vs z')
include h an h' an'
/-- two spends (accepted, or only witnessed on this chain) with one commitment, or one key, spend one note -/
theorem COk.same_note {a a'} (m : a ∈ z.sps o P) (m' : a' ∈ z'.sps o P) (e : a.cm o P = a'.cm o P ∨ a.mkk o P = a'.mkk o P) :
    a.note o P = a'.note o P := ((H.fam c).same_note c h an h' an' m m' e :)
/-- two witnessed bodies that show one word have a common root, or the word is virtual in both -/
theorem COk.word_share {g g' y} (mg : g ∈ z.b.pairs) (mg' : g' ∈ z'.b.pairs) (e : y = g.1 ∨ y = g.2) (e' : y = g'.1 ∨ y = g'.2) :
    (∃ r ∈ z.roots o P, r ∈ z'.roots o P) ∨ z.virt o P y ∧ z'.virt o P y := ((H.fam c).word_share c h an h' an' mg mg' e e' :)
/-- a common root is a common input, a common coin or a common bare key -/
theorem COk.root_cases {r} (q : r ∈ z.roots o P) (q' : r ∈ z'.roots o P) :
    (∃ n ∈ (z.mv o P).ins, n ∈ (z'.mv o P).ins) ∨ (z.b.coin ≠ 0 ∧ z'.b.coin = z.b.coin) ∨ ∃ u ∈ z.ds o P, u ∈ z'.ds o P := ((H.fam c).root_cases c h an h' an' q q' :)
end
/-- No roadblock: if a real word of a witnessed version is shown on chain, one of its inputs is spent, its coin is used or its bare key grounds a mined body. -/
theorem COk.noRoadblock (h : BOk Au N Sg D z) (an : Anch o P Hs lv vs z) {g} (mg : g ∈ z.b.pairs) {d}
    (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) (e : d.2 = g.1 ∨ d.2 = g.2) (nv : ¬ z.virt o P d.2) :
    ∃ y ∈ Z, (∃ n ∈ (z.mv o P).ins, n ∈ (y.mv o P).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) ∨ ∃ u ∈ z.ds o P, u ∈ y.ds o P :=
  ((H.fam c).noRoadblock c h an mg m e nv :)
/-- with the empty slot two bodies share a pool word only through bare pairs of one key -/
theorem COk.words (e : P.vt.on = false) : Z.Pairwise fun y z => ∀ g ∈ y.b.pairs, ∀ g' ∈ z.b.pairs, ∀ w, (w = g.1 ∨ w = g.2) → (w = g'.1 ∨ w = g'.2) →
    y.isB o (y.b.dp o) ∧ z.isB o (z.b.dp o) ∧ y.dk o P = z.dk o P :=
  ((H.fam c).roots c).imp_of_mem fun {y z} my mz r g mg g' mg' w a b => by
    obtain ⟨x, p, q⟩ | ⟨v, v'⟩ := H.word_share c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 mg mg' a b
    · exact (r x q p).elim
    · obtain ⟨_, i, a⟩ := no_virt e v; obtain ⟨_, i', a'⟩ := no_virt e v'
      obtain ⟨_, q, f⟩ := (H.body y my).1.wordB c i a; obtain ⟨_, q', f'⟩ := (H.body z mz).1.wordB c i' a'
      exact ⟨⟨i.1, rfl⟩, ⟨i'.1, rfl⟩, (N.nf_inj c.nc q q' (f.symm.trans f')).1⟩
variable {k : PK W} {n : Note W} (oc : openC o k n ⊆ D)
include oc
/-- a leaf that opens as note n is a made note of that value -/
theorem COk.leaf_made {l} (ml : l ∈ lv) (m : n.cm o ∈ l) :
    ∃ z ∈ Z, ∃ x ∈ z.mks o P, x.cm o = n.cm o ∧ x.psi = n.psi ∧ x.v = n.v ∧ n.v ≤ P.MAX := by
  obtain ⟨_, x, ⟨y, my, _, mx⟩ | ⟨⟨⟩⟩, e⟩ := (H.fam c).leaf_made c oc ml m; exact ⟨y, my, x, mx, e⟩
variable (pk : n.pk = k.pk o P)
include pk
/-- No burn: a nullifier of a born note is shown only by a spend of that note. -/
theorem COk.noBurn {l} (ml : l ∈ lv) (m : n.cm o ∈ l) {j d} (q : N.nfC (k.mkk o P n) j ⊆ D) (md : d ∈ ChainCircuits.shown (ChainCircuits.acts vs))
    (e : d.2 = Hs.Nf (val o) (k.mkk o P n) j) : ∃ z ∈ Z, n ∈ (z.mv o P).ins := ((H.fam c).noBurn c oc pk ml m q md e :)
/-- a spend of n shows n's nullifier at its index -/
theorem COk.spent_shows (mz : z ∈ Z) {a} (m : a ∈ z.sps o P) (e : a.cm o P = n.cm o) :
    ∃ g ∈ ChainCircuits.acts vs, g.1 ≤ P.x vs.length ∧ g.2.1 = Hs.Nf (val o) (k.mkk o P n) (.ofNat g.1) := ((H.fam c).spent_shows c oc pk mz m e :)
end LedgerRules.Safe
