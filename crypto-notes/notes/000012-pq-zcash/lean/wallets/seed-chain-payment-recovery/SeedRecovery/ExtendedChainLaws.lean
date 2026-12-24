import SeedRecovery.ExtraLeafLedger
/-! The chain theorems and Ok.ledger for OkY; the case particular to OkY is in OkY.made. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.Fam
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z z' : WB W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {ex : Nat → List W}
theorem OkY.acts (h : F.OkY Sg D lv vs Z M ex) : acts vs = Z.flatMap fun z => z.b.pairs.map (z.b.x.toNat, ·) := acts_of h.actsT
section
variable (c : Cx o P D)
include c
variable (H : F.OkY Sg D lv vs Z M ex)
include H
theorem OkY.made {i l y} (e : lv[i]? = some l) (m : y ∈ l) (t : Tag o D DomainTagNumber.cm y) :
    ∃ n, F.Made Z M i n ∧ n.cm o = y ∧ cmC o n.k n.psi n.v ∈ D ∧ n.b = i / P.E ∧ n.v ≤ P.MAX := by
  rcases H.leaf i l e y m with ⟨z, mz, rfl, q⟩ | ⟨n, mn, q⟩ | q
  · obtain ⟨n, mn, q⟩ := (H.body z mz).1.leaf (cx c _) q t
    obtain ⟨a, b, d, _⟩ := (H.body z mz).1.made (cx c _) mn
    exact ⟨n, .inl ⟨z, mz, rfl, mn⟩, q, a, b, d⟩
  · obtain ⟨a, b, d, _⟩ := H.mint _ mn; exact ⟨n, .inr mn, q, a, b, d⟩
  · cases c.tag t (H.extra i (List.getElem?_eq_some_iff.1 e).1 y q)
/-- a word that climbs to the note root of an anchored cell is a leaf of a block below the anchor -/
theorem OkY.under (an : Anch o P Hs lv vs z) {k x} {p : Po W} (lt : k < z.c) (cl : climbC o DomainTagNumber.nd x p.path ⊆ D)
    (len : p.path.length = P.dI + P.dH) (e : AppendTrees.climb (nd o DomainTagNumber.nd) x p.path = (z.vw k).rt) (nz : x ≠ zero o) :
    ∃ i l, lv[i]? = some l ∧ x ∈ l ∧ (p.b (val o) P).toNat = i / P.E ∧ ∃ n ≤ z.t, i < n ∧ P.x n = z.b.x.toNat := by
  obtain ⟨n, l, _, ex, rt, _⟩ := an k lt
  obtain ⟨ls, q, m⟩ := c.nc.climb2 cl (H.tree n) len nz (rt ▸ e)
  rw [getElem?_take] at q; split at q
  · exact ⟨_, ls, q, m, birth_eq c.ok len, n, l, by omega, ex⟩
  · cases q
theorem OkY.birth (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {a} (m : a ∈ F.sps z) :
    ∃ i < z.t, ∃ n, F.Made Z M i n ∧ n.cm o = a.cm o P ∧ n.b = (a.p.b (val o) P).toNat ∧ n.v = a.p.v ∧
      n.psi = a.p.f ∧ ∃ m ≤ z.t, P.x m = z.b.x.toNat ∧ n.b ≤ (m - 1) / P.E := by
  obtain ⟨ma, s⟩ := mem_filter.1 m
  obtain ⟨k, _, p⟩ := h.ap ma
  obtain ⟨i, l, el, q, eb, n, l1, l2, ex⟩ := H.under c an p.lt (p.path (cx c _) s).1 p.len (p.path (cx c _) s).2 (c.nz p.cmT)
  obtain ⟨b, mb, en, cn, bn, _⟩ := H.made c el q p.cmT
  obtain ⟨_, e2, e3⟩ := c.cm cn (p.pos (.head _)) en
  exact ⟨i, by omega, b, mb, en, bn.trans eb.symm, e3, e2.trans (sp_eq c.ok.on s _).2.2.1,
    n, l1, ex, bn ▸ Nat.div_le_div_right (by omega)⟩
theorem OkY.shown {d} (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) : ∃ z ∈ Z, ∃ a ∈ F.aps z, d.2 = a.g.1 ∨ d.2 = a.g.2 := by
  obtain ⟨g, mg, m⟩ := mem_flatMap.1 m
  rw [H.acts] at mg
  obtain ⟨z, mz, mg⟩ := mem_flatMap.1 mg
  obtain ⟨_, mp, rfl⟩ := mem_map.1 mg
  obtain ⟨a, ma, rfl⟩ := (H.body z mz).1.pair (cx c _) mp
  simp only [ChainCircuits.dated, mem_cons, not_mem_nil, or_false] at m
  exact ⟨z, mz, a, ma, m.imp (congrArg Prod.snd) (congrArg Prod.snd)⟩
/-- no two actions show one key, if the later names a birth below an anchor of the earlier -/
theorem OkY.key_once : (Z.flatMap fun z => (F.aps z).map (z, ·)).Pairwise fun x y => (F.nk x.1 x.2).1 = true → (F.nk y.1 y.2).1 = true →
    (F.nk x.1 x.2).2.1 = (F.nk y.1 y.2).2.1 →
    ¬ ∃ m ≤ x.1.t, P.x m = x.1.b.x.toNat ∧ (F.nk y.1 y.2).2.2.toNat ≤ (m - 1) / P.E := by
  obtain ⟨s, r⟩ := H.run
  have R := pw_all fun y : {y // y ∈ Z} => (F.N y.1.t).once (run_up r) c.nc (H.file _ y.2) fun d m =>
    let ⟨z, mz, _, ma, e⟩ := H.shown c m; (H.body z mz).1.word_nz (cx c _) ma e
  have e1 : ChainCircuits.actsT vs = (Z.flatMap fun z => (F.aps z).map (z, ·)).map fun x => (x.1.t, x.1.b.x.toNat, x.2.g) := by
    rw [H.actsT, map_flatMap]
    exact flatMap_congr fun z m => by rw [← (H.body z m).1.aps_pairs (cx c _), map_map, map_map]; rfl
  rw [e1, pairwise_map] at R
  refine R.imp_of_mem fun {x y} mx my R s s' e eb => ?_
  obtain ⟨z, mz, mx⟩ := mem_flatMap.1 mx; obtain ⟨a, ma, rfl⟩ := mem_map.1 mx
  obtain ⟨z', mz', my⟩ := mem_flatMap.1 my; obtain ⟨a', ma', rfl⟩ := mem_map.1 my
  obtain ⟨h', an'⟩ := H.body z' mz'
  obtain ⟨k, _, p⟩ := (H.body z mz).1.ap ma; obtain ⟨k', _, p'⟩ := h'.ap ma'
  obtain ⟨n, _, l, ex, _, sn, rn, hr⟩ := an' k' p'.lt
  obtain ⟨q1, q2, q3, q4⟩ := h'.hist p' (sn := sn) hr
  have g : Shows o Hs (F.nk z a).2.1 (z.b.x.toNat, a.g) := p.keyed s
  exact R ⟨z', mz'⟩ _ _ n sn _ _ (e ▸ g :) (p'.keyed s') eb l ex (run_up rn) (by rw [← s']; exact q1) q2 q3 q4
theorem OkY.once : (F.sig.S Z).Pairwise fun p q => p.cm o P = q.cm o P → (p.p.b (val o) P).toNat ≠ (q.p.b (val o) P).toNat := by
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
theorem OkY.sharePsi : F.sigM.Share (·.psi) (all Z M) := by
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
theorem OkY.uu : Z.reverse.Pairwise fun y z => ∀ u ∈ y.us o, u ∉ z.us o := pairwise_reverse.2 (H.coins.imp_of_mem fun my mz r _ m m' =>
  r ((H.body _ my).1.us (cx c _) m').1 (coin c (H.body _ my).1 (H.body _ mz).1 m' m))
theorem OkY.onceR : (F.sig.S Z.reverse).Pairwise fun p q => F.sig.scm p = F.sig.scm q → F.sig.sb p ≠ F.sig.sb q :=
  (((reverse_perm Z).flatMap_right _).pairwise_iff fun r e q => r e.symm q.symm).2 (H.once c)
theorem OkY.loc : ∀ y ∈ all Z M, ((F.sigM.mks y).map (·.cm o)).Nodup ∧ ((F.sigM.mks y).map (·.psi)).Nodup ∧
    ∀ n ∈ F.sigM.mks y, cmC o n.k n.psi n.v ∈ D := fun y my => by
  replace my := mem_all my; rcases my with ⟨y, my, rfl⟩ | ⟨y, my, rfl⟩
  · have h := (H.body y my).1; exact ⟨(h.loc (cx c _)).1, (h.loc (cx c _)).2, fun n m => (h.made (cx c _) m).1⟩
  · simpa [sigM] using (H.mint y my).1
/-- The ledger laws, with mints. -/
theorem OkY.lawsM : F.sigM.Laws (all Z M) where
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
    cases c.tag ⟨_, ((H.body y (mem_reverse.1 my)).1.us (cx c _) p).2⟩ (mem_singleton.1 q ▸ (H.mint x mx).2.2.2)⟩
  ua y my u m a mp := by
    obtain ⟨z, mz, q⟩ := Sig.mem_S.1 (F.all_S Z M ▸ mp)
    have h := (H.body z (mem_reverse.1 mz)).1
    replace my := mem_all my; rcases my with ⟨y, my, rfl⟩ | ⟨y, my, rfl⟩
    · exact ucm c (H.body y my).1 h m q
    · intro e; obtain ⟨_, _, p⟩ := h.ap (mem_filter.1 q).1
      have t : Tag o D DomainTagNumber.cm u := e ▸ p.cmT
      cases c.tag (H.mint y my).2.2.2 (mem_singleton.1 m ▸ t)
  loc y my := (H.loc c y my).1
theorem OkY.roots : Z.Pairwise fun y z => ∀ r ∈ F.sig.roots z, r ∉ F.sig.roots y :=
  pairwise_reverse.1 (pairwise_map.1 (pairwise_append.1 (H.lawsM c).unique.2.2).1)
theorem OkY.psiN : ((F.sig.M Z.reverse ++ M.map (·.2)).map (·.psi)).Nodup :=
  F.all_M Z M ▸ (H.lawsM c).label (·.psi) (H.sharePsi c) fun y my => (H.loc c y my).2.1
theorem OkY.psi {t t' n n'} (m : F.Made Z M t n) (m' : F.Made Z M t' n') (e : n.psi = n'.psi) : n = n' :=
  inj_on_of_nodup_map (H.psiN c) m.mem m'.mem e
section
variable (h : F.B Sg D z) (an : Anch o P Hs lv vs z) (h' : F.B Sg D z') (an' : Anch o P Hs lv vs z')
include h an h' an'
theorem OkY.same_note {a a'} (m : a ∈ F.sps z) (m' : a' ∈ F.sps z') (e : a.cm o P = a'.cm o P ∨ a.mkk o P = a'.mkk o P) :
    a.note o P = a'.note o P := by
  obtain ⟨ma, s⟩ := mem_filter.1 m; obtain ⟨ma', s'⟩ := mem_filter.1 m'
  obtain ⟨_, _, p⟩ := h.ap ma; obtain ⟨_, _, p'⟩ := h'.ap ma'
  have e : a.cm o P = a'.cm o P := e.elim id fun e => by
    obtain ⟨_, _, n, mn, e1, _, _, e2, _⟩ := H.birth c h an m
    obtain ⟨_, _, n', mn', e1', _, _, e2', _⟩ := H.birth c h' an' m'
    rw [← e1, ← e1', H.psi c mn mn' (by rw [e2, e2', (c.smk (r := a.rho) (r' := a'.rho) p.pos p'.pos s s' e).2.2.2])]
  obtain ⟨e1, e2, e3, e4, e5⟩ := c.scm (r := a.rho) (r' := a'.rho) p.pos p'.pos s s' e
  simp [AP.note, Pos.y, s, s', e1, e2, e3, e4, e5]
theorem OkY.word_share {g g' y} (mg : g ∈ z.b.pairs) (mg' : g' ∈ z'.b.pairs) (e : y = g.1 ∨ y = g.2) (e' : y = g'.1 ∨ y = g'.2) :
    (∃ r ∈ F.sig.roots z, r ∈ F.sig.roots z') ∨ F.virt z y ∧ F.virt z' y := by
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  obtain ⟨a', ma', rfl⟩ := h'.pair (cx c _) mg'
  rcases h.word (cx c _) ma e with ⟨s, k, j, q, e⟩ | ⟨s, w⟩ | ⟨s, w⟩ <;> rcases h'.word (cx c _) ma' e' with ⟨s', k', j', q', e'⟩ | ⟨s', w'⟩ | ⟨s', w'⟩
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
theorem OkY.root_cases {r} (q : r ∈ F.sig.roots z) (q' : r ∈ F.sig.roots z') :
    (∃ n ∈ (F.mv z).ins, n ∈ (F.mv z').ins) ∨ (z.b.coin ≠ 0 ∧ z'.b.coin = z.b.coin) := by
  rcases mem_append.1 q with q | q <;> rcases mem_append.1 q' with q' | q'
  · obtain ⟨b, mb, eb⟩ := mem_map.1 q; obtain ⟨b', mb', eb'⟩ := mem_map.1 q'
    exact .inl ⟨_, mem_map_of_mem mb, mem_map.2 ⟨_, mb', (H.same_note c h an h' an' mb mb' (.inl (eb.trans eb'.symm))).symm⟩⟩
  · obtain ⟨b, mb, eb⟩ := mem_map.1 q; exact (ucm c h' h q' mb eb.symm).elim
  · obtain ⟨b, mb, eb⟩ := mem_map.1 q'; exact (ucm c h h' q mb eb.symm).elim
  · exact .inr ⟨(h.us (cx c _) q).1, coin c h' h q' q⟩
end
theorem OkY.noRoadblock (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {g} (mg : g ∈ z.b.pairs) {d}
    (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) (e : d.2 = g.1 ∨ d.2 = g.2) (nv : ¬ F.virt z d.2) :
    ∃ y ∈ Z, (∃ n ∈ (F.mv z).ins, n ∈ (F.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) := by
  obtain ⟨y, my, a', ma', e'⟩ := H.shown c m
  obtain ⟨h', an'⟩ := H.body y my
  obtain ⟨r, q, q'⟩ := (H.word_share c h an h' an' mg (h'.aps_pairs (cx c _) ▸ mem_map_of_mem ma') e e').resolve_right fun v => nv v.1
  exact ⟨y, my, H.root_cases c h an h' an' q q'⟩
theorem OkY.words (nv : ∀ z ∈ Z, ∀ y, ¬ F.virt z y) : (Z.flatMap fun z => z.b.pairs.flatMap fun g => [g.1, g.2]).Nodup := by
  refine nodup_flatMap.2 ⟨fun z m => (nodup_cons.1 (H.body z m).1.nodup).2,
    (H.roots c).imp_of_mem fun {y z} my mz r w a b => ?_⟩
  obtain ⟨g, mg, a⟩ := mem_flatMap.1 a; obtain ⟨g', mg', b⟩ := mem_flatMap.1 b
  obtain ⟨x, p, q⟩ := (H.word_share c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 mg mg'
    (y := w) (by simpa using a) (by simpa using b)).resolve_right fun v => nv y my w v.1
  exact r x q p
variable {k : PK W} {n : Note W} (oc : openC o k n ⊆ D)
include oc
theorem OkY.leaf_made {l} (ml : l ∈ lv) (m : n.cm o ∈ l) :
    ∃ t x, F.Made Z M t x ∧ x.cm o = n.cm o ∧ x.psi = n.psi ∧ x.v = n.v ∧ n.v ≤ P.MAX := by
  obtain ⟨i, el⟩ := getElem?_of_mem ml
  obtain ⟨x, mx, e, q, _, v⟩ := H.made c el m ⟨_, oc (.head _), rfl⟩
  obtain ⟨_, e1, e2⟩ := c.cm q (oc (.head _)) e
  exact ⟨i, x, mx, e, e1, e2, e2 ▸ v⟩
variable (pk : n.pk = k.pk o P)
include pk
theorem OkY.noBurn {l} (ml : l ∈ lv) (m : n.cm o ∈ l) {j d} (q : (F.N 0).nfC (k.mkk o P n) j ⊆ D) (md : d ∈ ChainCircuits.shown (ChainCircuits.acts vs))
    (e : d.2 = Hs.Nf (val o) (k.mkk o P n) j) : ∃ z ∈ Z, n ∈ (F.mv z).ins := by
  obtain ⟨y, my, a, ma, e'⟩ := H.shown c md
  obtain ⟨h, an⟩ := H.body y my
  have km : k.mkk o P n = o.H DomainTagNumber.mk [k.nk, k.hd o, n.rcm, n.psi] := by simp [PK.mkk, mkOf, u_on c.ok.on]
  rcases h.word (cx c _) ma e' with ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
  · have sp := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap ma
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
theorem OkY.spent_shows (mz : z ∈ Z) {a} (m : a ∈ F.sps z) (e : a.cm o P = n.cm o) :
    ∃ g ∈ ChainCircuits.acts vs, g.1 ≤ P.x vs.length ∧ g.2.1 = Hs.Nf (val o) (k.mkk o P n) (.ofNat g.1) := by
  obtain ⟨ma, s⟩ := mem_filter.1 m
  have h := (H.body z mz).1
  obtain ⟨_, _, p⟩ := h.ap ma
  obtain ⟨_, _, l, ex, _⟩ := (H.body z mz).2 _ p.lt
  refine ⟨(z.b.x.toNat, a.g), H.acts ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem (h.aps_pairs (cx c _) ▸ mem_map_of_mem ma)⟩,
    ex ▸ Nat.div_le_div_right (by omega), (p.shows (cx c _) s).1.trans (congrArg (Hs.Nf (val o) · _) (show a.mkk o P = _ from ?_))⟩
  exact mk_of c oc pk s p.pos e
end
theorem OkY.ledger (c : Cx o P D) (H : F.OkY Sg D lv vs Z M ex) : F.Ledger Z M := by
  obtain ⟨u1, u2, _⟩ := (H.lawsM c).unique
  rw [all_S] at u1; rw [all_M] at u2
  have pM : F.sig.M Z.reverse ++ M.map (·.2) ~ Z.flatMap F.mks ++ M.map (·.2) := ((reverse_perm Z).flatMap_right _).append_right _
  have u1 : ((Z.flatMap F.sps).map (·.cm o P)).Nodup := (((reverse_perm Z).flatMap_right _).map _).nodup_iff.1 u1
  have u2 : ((Z.flatMap F.mks ++ M.map (·.2)).map (·.cm o)).Nodup := (pM.map _).nodup_iff.1 u2
  have bal : ∀ z ∈ Z, ((((F.sps z).map (·.p.v.toNat)).sum : Nat) : Int) =
      (((F.mks z).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat) := fun z m => (H.body z m).1.bal' (cx c _)
  have born : ∀ z ∈ Z, ∀ a ∈ F.sps z, ∃ t < z.t, ∃ n, F.Made Z M t n ∧ n.cm o = a.cm o P ∧ n.v = a.p.v := fun z m a ma =>
    let ⟨y, l, n, mn, e, _, v, _⟩ := H.birth c (H.body z m).1 (H.body z m).2 ma; ⟨y, l, n, mn, e, v⟩
  refine ⟨bal, born, u1, ?_, u2, (pM.map _).nodup_iff.1 (H.psiN c), pairwise_map.2 ((H.roots c).imp_of_mem fun a b r e => ?_), ?_⟩
  · refine pairwise_map.2 ((pairwise_map.1 u1).imp_of_mem fun a b r e => r ?_)
    obtain ⟨y, my, a⟩ := mem_flatMap.1 a; obtain ⟨z, mz, b⟩ := mem_flatMap.1 b
    have := H.same_note c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 a b (.inr e)
    exact (note_cm (mem_filter.1 a).2).symm.trans (this ▸ note_cm (mem_filter.1 b).2)
  · obtain ⟨x, p, q⟩ := m_share c (H.body _ a).1 (H.body _ b).1 e; exact r x q p
  · have s : ((Z.flatMap F.mks ++ M.map (·.2)).map (·.v.toNat)).sum = ((Z.flatMap F.sps).map (·.p.v.toNat)).sum +
        (((Z.flatMap F.mks ++ M.map (·.2)).filter fun n => n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P)).map (·.v.toNat)).sum :=
      sum_split (g := F.sig) _ _ u2 u1 fun a m =>
        let ⟨z, mz, m⟩ := mem_flatMap.1 m; let ⟨_, _, n, mn, e, v⟩ := born z mz a m; ⟨n, pM.subset mn.mem, e, congrArg UInt64.toNat v⟩
    have t := sum_bal F.sps F.mks Z bal
    rw [map_append, sum_append, map_map] at s
    have : (M.map ((fun n : Mk W => n.v.toNat) ∘ (·.2))).sum = (M.map (·.2.v.toNat)).sum := rfl
    omega

end LedgerRules.Safe.Fam
#print axioms LedgerRules.Safe.Fam.OkY.ledger
