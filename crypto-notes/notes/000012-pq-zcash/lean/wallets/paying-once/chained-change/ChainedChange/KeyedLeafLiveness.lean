import ChainedChange.KeyedLineEnds
/-! Under klive the leaf of a key stays under an unspent change, with a path. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)}
theorem Rep.path {w ls} (h : Rep o D w ls) : ∀ l ∈ ls, ∃ s, upT o (l.w o) s = w := by
  induction h with
  | leaf => exact fun l m => ⟨[], mem_singleton.1 m ▸ rfl⟩
  | node _ _ _ u v => exact fun l m => (mem_append.1 m).elim (fun m => let ⟨s, e⟩ := u l m; ⟨(false, _) :: s, congrArg (o.H tj [·, _]) e⟩) fun m => let ⟨s, e⟩ := v l m; ⟨(true, _) :: s, congrArg (o.H tj [_, ·]) e⟩
theorem occ_path {w l} (m : l ∈ occ o D w) : ∃ sh rs s, (tset, sh :: rs) ∈ D ∧ w = o.H tset (sh :: rs) ∧ upT o (l.w o) s ∈ rs := by
  unfold occ at m; split at m; swap; cases m
  next h =>
  obtain ⟨sh, rs, k, e, T, g, u, v⟩ := h.choose_spec
  obtain ⟨t, mt, m⟩ := mem_flatMap.1 (v ▸ m); obtain ⟨s, f⟩ := (g t mt).path l m
  exact ⟨sh, rs, s, k, e, f ▸ u ▸ mem_map_of_mem mt⟩
theorem Walk.last {A : List (Mo W)} : ∀ {s e : Lg W} {I}, Walk s A e → (∀ m ∈ A, m.2.1.1 = rollI o (m.1.w o) m.2.2.add) → s.w o = rollI o (zero o) I →
    e.w o = rollI o (zero o) (A.reverse.flatMap Mo.items ++ I) := by
  induction A with
  | nil => exact fun w _ a => w ▸ a
  | cons m A ih =>
    intro s e I w k a
    simpa using ih (I := m.items ++ I) w.2 (fun n h => k n (.tail _ h)) (by rw [Lg.w, k m (.head _), ← w.1, a, ← (roll_app ..).1]; rfl)
variable (o) in
def Lead (cf : List W → Bool) (au : W) (h : Hl W) (l : Lg W) (s : List (Bool × W)) (I : List (It W)) : Prop := h.n.psi = padL o no (o.H DomainTagNumber.r [h.ev.tau, h.ev.g o au]) h.xs (h.D o) ∧
  cf h.cs = true ∧ h.n.rcm = rcmOf o (tk, h.cs) h.n.psi ∧ upT o (l.w o) s ∈ h.rs ∧ l.w o = rollI o (zero o) I
/-- Device half: on such a head the plain request passes krule (then dlive). -/
theorem Lead.pass {ι cf od au k0} {R : Kr W} {h l s I y c sds m} {q : SReq W} (a : Lead o cf au h l s I) (st : R.strict = false) (w : whole q = true) (i : h.n ∈ q.acts true)
    (u : q.acts false = [c.n, m]) (mc : c.n ≠ m) (mz : m.pk ≠ zero o) (ot : other o no cf sds m = true) (f : R.fit m y = true) (p : R.pay q.hd [] = true) (il : R.isL y = true)
    (k : R.kx y = R.kx l.2) (n : R.nm y = R.nm l.2 + 1) (d : R.dt l.2 ≤ R.dt y) : let x := Kx.plain o R h l s I y c sds
    (∀ g ∈ x.chgs, c.n.psi = padL o no c.rho c.xs (g.D o (rsOf o R x))) → LineRules.pass no (krule o no ι cf R od au k0 q x) = true := by
  intro x g; obtain ⟨a1, a2, a3, a4, a5⟩ := a
  have e : ∀ (r n : W) (t : List W), (rep r [n] t).length = t.length := fun r n t => by induction t with | nil => rfl | cons b t ih => simp only [rep]; split <;> simp [ih]
  have j : x.idx = range h.rs.length := by simp [x, Kx.plain, Kx.idx, flatMap_map, J.idx]
  have g := g _ (.head _)
  simp only [LineRules.pass, krule, j, all_cons, all_nil, Bool.false_or, Bool.and_true, Bool.and_eq_true]
  simp [x, Kx.plain, Kx.p0, Kx.p1, Kx.p2, Kx.pool, Kx.lines, Kx.paid, reps, Mo.rp, Mo.items, rollI, e, nodup_range, ← a1, ← a3, st, w, i, u, mc, mz, ot, f, p, il, k, n, d, a2, a4]
  exact ⟨by simpa [x, Kx.plain, rsOf, Kx.p0, Kx.p1, Kx.p2, Kx.pool, reps, Mo.rp] using g, a5⟩
/-- With a head's evidence and its one root, and no log, an opening to a new key passes krule and klive. -/
theorem carry {ι cf od au vr k0 cj j j' fe} {R : Kr W} {h : Hl W} {r k y c sds m} {q : SReq W} (a1 : h.n.psi = padL o no (o.H DomainTagNumber.r [h.ev.tau, h.ev.g o au]) h.xs (h.D o)) (a2 : cf h.cs = true)
    (a3 : h.n.rcm = rcmOf o (tk, h.cs) h.n.psi) (a4 : h.rs = [r]) (st : R.strict = false) (w : whole q = true) (i : q.acts true = [h.n]) (v : req o ι au q = [(k0 k.1, k.2)])
    (u : q.acts false = [c.n, m]) (mc : c.n ≠ m) (mz : m.pk ≠ zero o) (ot : other o no cf sds m = true) (f : R.fit m y = true) (p : R.pay q.hd [] = true) (il : R.isL y = true)
    (k1 : R.kx (R.o0 k.1) = k.1) (k2 : R.kx y = k.1) (n : R.nm y = R.nm (R.o0 k.1) + 1) (d : R.dt (R.o0 k.1) ≤ R.dt y) (c1 : cj j = true) (c2 : c.n.pk = (pakV o au vr j).pk o P)
    (c3 : c.rho = o.H DomainTagNumber.r [c.ev.tau, c.ev.g o au]) (c4 : cf c.cs = true) (c5 : c.n.rcm = rcmOf o (tk, c.cs) c.n.psi) (c6 : q.chg o P = some fe) (c7 : cj j' = false)
    (c8 : fe.pk = (pakV o au vr j').pk o P) : let x := Kx.carry o R h k y c sds
    (∀ g ∈ x.chgs, c.n.psi = padL o no c.rho c.xs (g.D o (rsOf o R x))) → pass no (krule o no ι cf R od au k0 q x ++ klive o no ι cf R P au vr k0 cj [j, j'] q x) = true := by
  intro x g; have g := g _ (.head _)
  have e : (x.p2 o no R).2.length = 2 := by simp only [x, Kx.carry, Kx.p0, Kx.p1, Kx.p2, Kx.pool, reps, Mo.rp, map, flatMap_cons, flatMap_nil, a4, append_nil, cons_append, nil_append, rep]; split <;> simp [upT]
  simp only [pass, krule, klive, e, all_append, all_cons, all_nil, Bool.false_or, Bool.and_true, Bool.and_eq_true]
  simp [x, Kx.carry, Kx.p0, Kx.p1, Kx.p2, Kx.pool, Kx.lines, Kx.paid, Kx.idx, J.idx, reps, Mo.rp, Mo.items, rollI, upT, Lg.w, range_succ, ← a1, ← a3, ← c2, ← c3, ← c5, st, w, i, v, u, mc, mz, ot, f, p, il, k1, k2, n, d, a2, c1, c4, c6, c7, ← c8]
  simpa [x, Kx.carry, rsOf, Kx.p0, Kx.p1, Kx.p2, Kx.pool, reps, Mo.rp, upT, Lg.w] using g
variable (o P D) in
def LRun (ι : Bool) (cf : List W → Bool) (R : Kr W) (au vr : W) (k0 : W → W) (cj : Nat → Bool) (p : Kp W) : Prop := ∃ js, pass no (klive o no ι cf R P au vr k0 cj js p.1 p.2) = true ∧
  ∀ j ∈ js, j < 2 ^ 256 ∧ keyC o (pakV o au vr j) ⊆ D ∧ (DomainTagNumber.key, [vr, o.num (1 : Nat), o.num j]) ∈ D
variable {Hs : Hist} {F : Fam o P Hs} {Sg lv vs} {Z : List (WB W)} {M ι cf} {R : Kr W} {od au vr k0 cj onl} {L : List (Kp W)} {ps : WB W → Kp W} {x}
theorem Fam.Ok.keepX (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) (G : KLog o ι cf R od P D Sg au k0 onl L) (ch : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z) z)
    (one : OneX o P L x Z) (lv : ∀ p ∈ L, LRun o P D ι cf R au vr k0 cj p) {y} (e : ((Z.filter (·.ln au onl)).filter ((ks R D F ps).holds x)).getLast? = some y)
    (up : ∀ z ∈ Z, y.t < z.t → onl z.b.toHd = true) : ∃ g ∈ (ps y).2.chgs, svn o g.n ∈ (F.mv y).outs ∧ (∀ z ∈ Z, g.n ∉ (F.mv z).ins) ∧
      ∃ l ∈ (ks R D F ps).ox x (g.n, g.D o (rsOf o R (ps y).2)), ∃ s, upT o (Lg.w o l) s ∈ (g.hl o (rsOf o R (ps y).2)).rs := by
  have un : ∀ p ∈ L, (∀ i < (rsOf o R p.2).length, i ∈ p.2.idx) ∧ ∃ js : List Nat, (∀ j ∈ js, j < 2 ^ 256 ∧ keyC o (pakV o au vr j) ⊆ D ∧ (DomainTagNumber.key, [vr, o.num (1 : Nat), o.num j]) ∈ D) ∧
      (∀ g ∈ p.2.chgs, g.n ∈ p.1.acts false ∧ ∃ j ∈ js, cj j = true ∧ g.n.pk = (pakV o au vr j).pk o P) ∧
      ∀ n ∈ p.1.acts true, (∃ h ∈ p.2.leads, h.n = n) ∨ ∃ j ∈ js, cj j = false ∧ n.pk = (pakV o au vr j).pk o P := fun p m => by
    obtain ⟨js, a, b⟩ := lv p m
    simp only [pass, klive, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Bool.and_true, beq_iff_eq, all_eq_true, contains_iff_mem, Bool.or_eq_true, any_eq_true,
      mem_range, Bool.not_eq_true'] at a
    exact ⟨a.1, js, b, a.2.1, a.2.2.1⟩
  have my := (mem_filter.1 (mem_of_getLast? e)).1; have my' := (mem_filter.1 my).1; have hy := (H.body y my').1
  have r := (G.run _ (ch y my).1).1
  obtain ⟨f, js, kj, cg, _⟩ := un _ (ch y my).1
  have mo : ∀ g ∈ (ps y).2.chgs, svn o g.n ∈ (F.mv y).outs := fun g m => (r.run.sees (cx c _) hy r.kl.whole (ch y my).2).2.1 ▸ mem_map_of_mem (cg g m).1
  have sp : ∀ g ∈ (ps y).2.chgs, ∀ z ∈ Z, g.n ∈ (F.mv z).ins → y.t < z.t ∧ z ∈ Z.filter (·.ln au onl) := fun g m z mz i => by
    obtain ⟨a, ma, ea⟩ := mem_map.1 i; obtain ⟨a0, m0, e0⟩ := mem_map.1 (mo g m); obtain ⟨j, mj, _, pk⟩ := (cg g m).2
    obtain ⟨t, lt, n, mn, en, _⟩ := H.birth c (H.body z mz).1 (H.body z mz).2 ma
    obtain ⟨_, _, p0⟩ := hy.ap (mem_filter.1 m0).1
    have n0 : y.omk o (F.at' y.t) a0 ∈ F.mks y := mem_append_left _ (mem_map_of_mem m0)
    have ec : (y.omk o (F.at' y.t) a0).cm o = n.cm o := (p0.out (cx c _) (mem_filter.1 m0).2).1.symm.trans ((congrArg Prod.fst e0).trans
      ((congrArg (Note.cm o) ea.symm).trans ((note_cm (mem_filter.1 ma).2).trans en.symm)))
    have ob := (H.ledger c).oneBirth; rw [map_append, map_flatMap] at ob
    have lt : y.t < z.t := by
      rcases mn with ⟨u, mu, rfl, mn⟩ | mn
      · refine Classical.byContradiction fun q => ?_
        exact absurd lt (by
            obtain ⟨i, ei⟩ := getElem?_of_mem mu; obtain ⟨k, ek⟩ := getElem?_of_mem my'; have pw := (nodup_flatMap.1 (nodup_append.1 ob).1).2
            rcases Nat.lt_trichotomy i k with h | rfl | h
            · exact (pw_get pw ei ek h (mem_map_of_mem mn) (mem_map.2 ⟨_, n0, ec⟩)).elim
            · cases ei.symm.trans ek; exact q
            · exact (pw_get pw ek ei h (mem_map.2 ⟨_, n0, ec⟩) (mem_map_of_mem mn)).elim)
      · exact ((nodup_append.1 ob).2.2 _ (mem_flatMap.2 ⟨y, my', mem_map_of_mem n0⟩) _ (mem_map_of_mem (mem_map_of_mem mn)) ec).elim
    exact ⟨lt, mem_filter.2 ⟨mz, by
      simp only [WB.ln, up z mz lt, Bool.and_true]; exact (H.body z mz).1.own (K := pakV o au vr j) (cx c _) ma (kj j mj).2.1 (ea ▸ pk)⟩⟩
  obtain ⟨_, mh, n, fr⟩ := (H.lineX c G ch one).keep e f (forall_mem_map.2 fun g m z mz i => ⟨(sp g m z (mem_filter.1 mz).1 i).1, by
    have r' := (G.run _ (ch z mz).1).1
    obtain ⟨_, js', kj', _, ci⟩ := un _ (ch z mz).1; obtain ⟨j, mj, cjj, pk⟩ := (cg g m).2
    rcases ci g.n ((r'.run.sees (cx c _) (H.body z (mem_filter.1 mz).1).1 r'.kl.whole (ch z mz).2).1 ▸ i) with ⟨h, mh, eh⟩ | ⟨j', mj', cj', pk'⟩
    · obtain ⟨s, _, ps', _⟩ := r'.kl.head h mh; simp only [hlC, cons_subset, append_subset] at s
      exact mem_map.2 ⟨h, mh, Prod.ext eh (c.padL s.2.1.1 (append_subset.1 (cons_subset.1 (r.kl.chg g m).1).2).1 (ps'.symm.trans (eh ▸ (r.kl.chg g m).2)))⟩
    · obtain ⟨l, k, t⟩ := kj j mj; obtain ⟨l', k', t'⟩ := kj' j' mj'; simp only [keyC, cons_subset] at k k'
      have := pk.symm.trans pk'; simp only [PK.pk, u_on c.ok.on] at this
      have := (c.nc.args t t' (c.two k.1 k'.1 (c.two k.2.2.1 k'.2.2.1 this).1).2).2
      cases c.num _ _ l l' (by simpa using this); simp [cjj] at cj'⟩)
  obtain ⟨g, mg, rfl⟩ := mem_map.1 mh
  obtain ⟨l, ml⟩ := exists_mem_of_ne_nil _ n; obtain ⟨sh, rs, s, k, a, b⟩ := occ_path (mem_filter.1 ml).1
  exact ⟨g, mg, mo g mg, fun z mz i => fr z (sp g mg z mz i).2 i, l, ml, s, by cases (cons.inj (c.nc.args k ((r.kl.chg g mg).1 (.head _)) a.symm).2).2; exact b⟩
/-- a whole press lists every dummy of each form of its txid -/
theorem BOk.dlisted {Au} {N : Slot o P Hs} {z q} (c : Cx o P D) (i : IsD ι N) (h : BOk Au N Sg D z) (r : DRun o ι D au q) (w : whole q = true) (e : q.hd.m o P = z.b.m o P)
    {u} (m : u ∈ z.dkb o P) : u ∈ reqD o ι au q := by
  obtain ⟨a, ma, v, rfl⟩ := mem_dkb.1 m; obtain ⟨k, mk, p⟩ := h.ap ma
  obtain ⟨ks, d, d1, _⟩ := r.dev c; have hd := c.dev_hd h d e
  obtain ⟨j, y, ey, rfl⟩ := (mem_rng (q := q) (k := k)).1 (mem_range'_1.2 (by have := p.lt; simp only [whole, SReq.hi, hd, WB.c, Bool.and_eq_true, beq_iff_eq] at w this; omega))
  have da := h.dact c i ma v
  obtain ⟨_, _, cs, ed, mr⟩ := d1 y (mem_of_getElem? ey) _ (da.key ▸ (c.press_cell h d hd ey).2.1 ▸ key_mem mk)
  rw [da.nk]; show (DummySlotRows.key _ _ _ _, _) ∈ _; rw [c.da da.calls cs ed]; exact mr
/-- If a bundle of the line files O_x, its press showed a move on x, and exactly one unspent change holds a leaf on x;
    that change can lead a line on x that shows the whole true log. -/
theorem Fam.Ok.heldX (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) (G : KLog o ι cf R od P D Sg au k0 onl L) (ch : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z) z)
    (one : OneX o P L x Z) (lv : ∀ p ∈ L, LRun o P D ι cf R au vr k0 cj p) (i : ∀ t, IsD ι (F.N t)) (nr : k0 x ≠ k0 R.root) (inj : ∀ p ∈ L, ∀ g ∈ p.2.orgs, k0 g.1 = k0 x → g.1 = x)
    {z} (mz : z ∈ Z.filter (·.ln au onl)) (f : k0 x ∈ F.dks z) (up : ∀ w ∈ Z, z.t < w.t → onl w.b.toHd = true) : (∃ m ∈ (ps z).2.ms, R.kx m.1.2 = x) ∧
    ∃ y ∈ Z.filter (·.ln au onl), ∃ g ∈ (ps y).2.chgs, svn o g.n ∈ (F.mv y).outs ∧ (∀ z ∈ Z, g.n ∉ (F.mv z).ins) ∧
      (∃ l s, R.kx l.2 = x ∧ Lead o cf au (g.hl o (rsOf o R (ps y).2)) l s (((Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x)).reverse.flatMap Mo.items ++ [R.o0 x])) ∧
      ∀ y' ∈ Z.filter (·.ln au onl), ∀ h ∈ (ks R D F ps).outs y',
        (ks R D F ps).ox x h ≠ [] → (∀ z ∈ Z, h.1 ∉ (F.mv z).ins) → y' = y ∧ h.1 = g.n ∧ ((ks R D F ps).ox x h).length = 1 := by
  have r := (G.run _ (ch z mz).1).1; have La := H.lineX c G ch one
  obtain ⟨u, mu, e⟩ := mem_map.1 f
  have q := (H.body z (mem_filter.1 mz).1).1.dlisted (cx c _) (i _) r.run r.kl.whole (ch z mz).2 mu
  have lv' := fun p m => (lv p m).imp fun _ => And.left
  simp only [pass, klive, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Bool.and_true, beq_iff_eq, all_eq_true, Bool.or_eq_true, any_eq_true] at lv'
  obtain ⟨js, a⟩ := lv' _ (ch z mz).1
  obtain ⟨g, mg, eg⟩ := (a.2.2.2.1 u q).resolve_left (e ▸ nr); have eg := inj _ (ch z mz).1 g mg (eg.trans e)
  have hz : z ∈ (Z.filter (·.ln au onl)).filter ((ks R D F ps).holds x) := mem_filter.2 ⟨mz, by
    have := (La.orgs mz).trans (ite_eq_left (mem_map.2 ⟨g, mg, eg⟩)); simp only [KS.holds, KS.pool, KS.fx, filter_append, this]; simp⟩
  obtain ⟨T, y, ey⟩ := (eq_nil_or_concat' _).resolve_left (ne_nil_of_mem hz)
  have le : z.t ≤ y.t := by
    have s := La.sorted.filter ((ks R D F ps).holds x); rw [ey] at s hz
    exact (mem_append.1 hz).elim (fun h => (pairwise_append.1 s).2.2 z h y (.head _)) fun h => mem_singleton.1 h ▸ Nat.le_refl _
  have ly := (congrArg getLast? ey).trans getLast?_concat
  obtain ⟨k, mk, b1, b2, l, ml, s, b4⟩ := H.keepX c G ch one lv ly fun w m l => up w m (Nat.lt_of_le_of_lt le l)
  have my := (mem_filter.1 (mem_of_getLast? ly)).1; have b3 := ne_nil_of_mem ml
  obtain ⟨_, wk, w⟩ := La.walk; obtain ⟨_, _, _, _, _, _, a', _⟩ := lv' _ (ch y my).1; obtain ⟨⟨a1, a2⟩, a3⟩ := a' k mk
  cases mem_singleton.1 ((w y my _ (mem_map_of_mem mk) b3 fun z m => b2 z (mem_filter.1 m).1).1 ▸ ml)
  refine ⟨eg ▸ a.2.2.2.2.1 g mg, y, my, k, mk, b1, b2, ⟨l, s, beq_iff_eq.1 (mem_filter.1 ml).2, a1 ▸ ((G.run _ (ch y my).1).1.kl.chg k mk).2, a2, a3, b4,
    wk.last (I := [_]) (fun m h => let ⟨_, _, _, g, _⟩ := H.mo c G ch h; g.2.1) rfl⟩, fun y' my h mh n fr => ?_⟩
  obtain ⟨w1, w2, w3⟩ := w y' my h mh n fun z m => fr z (mem_filter.1 m).1
  cases w2.symm.trans ly
  exact ⟨rfl, congrArg Prod.fst (w3 _ (mem_map_of_mem mk) b3).symm, w1 ▸ rfl⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.Ok.heldX
#print axioms LedgerRules.Safe.carry
#print axioms LedgerRules.Safe.Lead.pass
#print axioms LedgerRules.Safe.Fam.Ok.keepX
