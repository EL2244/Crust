import InBand.PrimeInvariantUse
/-! The tests pass off Bad; naming a payment, showing a form and the openings -/
namespace PrivacyGame.PrimeInBand
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
variable {t : Bool → Bool} {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag}
theorem zip_ex {α β} {l : List α} {vs : List β} {a} (e : vs.length = l.length) (m : a ∈ l) : ∃ v, (a, v) ∈ l.zip vs := by
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 m
  exact ⟨vs[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩
theorem Inv.same (I : Inv P C A W σ) (F : σ.Fix ω tm n) {l l' v v'} (m : (l, v) ∈ W) (m' : (l', v') ∈ W)
    (e : l.sym σ.s σ.π = l'.sym σ.s σ.π) : v = v' := by
  obtain ⟨x, i, d⟩ := I.val _ m; obtain ⟨x', i', d'⟩ := I.val _ m'
  cases i.fn (e ▸ i'); exact (ctx F).val d d'
theorem Inv.uniq (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {l l' v} (m : (l, v) ∈ W) (m' : (l', v) ∈ W) :
    l.sym σ.s σ.π = l'.sym σ.s σ.π := by
  obtain ⟨x, i, d⟩ := I.val _ m; obtain ⟨x', i', d'⟩ := I.val _ m'
  cases (ctx F).uniq d d'; exact I.inj k F i i' (.rfl' _)
theorem Inv.root (I : Inv P C A W σ) (k : PubOk C A W) {Z : Body} (hv : wd P Z ∈ A.B) : ∀ x ∈ recs P Z, (∃ w ∈ x.words, w ∉ σ.ans) →
    ∃ y i p, ∃ ℓ : Nat × List Nat, ∃ wd, C.toHist.At i y.u p ∧ (y, body p.n (p false).v (p false).info ℓ.2 ℓ.1 y.f wd) ∈ A.ups ∧
      (∀ κ : Key, κ.Ok p.n → (loc i p y κ, wd κ) ∈ W) ∧ P.ix Z.r = y.e ∧
      (x = .f (wd .fw) y.f (wd .chg) (p false).v (P.ix ℓ.1) (body p.n (p false).v (p false).info ℓ.2 ℓ.1 y.f wd).sg ∨ (∃ q < p.n, x = .d (wd (.A q)) (srt (wd (.tg q false), wd (.tg q true))) (body p.n (p false).v (p false).info ℓ.2 ℓ.1 y.f wd).sg) ∨
        ∃ c w, x = .a c w (body p.n (p false).v (p false).info ℓ.2 ℓ.1 y.f wd).sg) := fun x a ⟨w, b, c⟩ => by
  obtain ⟨-, r, d, e, f⟩ := (I.box _ hv x a).resolve_right fun g => c (g b)
  obtain ⟨i, p, ℓ, wd, g1, g2, g3⟩ := k.ups r d
  refine ⟨r.1, i, p, (ℓ, r.2.sg.memo), wd, g1, g2 ▸ d, g3, e, ?_⟩
  rw [g2] at f
  simp only [recs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at f
  refine f.imp_right (.imp (fun ⟨z, f, e⟩ => ?_) fun e => e.elim (⟨_, _, ·⟩) fun ⟨z, _, e⟩ => ⟨_, z, e.symm⟩)
  simp only [body, List.zip_map', List.mem_map, List.mem_range] at f
  obtain ⟨q, lt, rfl⟩ := f; exact ⟨q, lt, e.symm⟩
theorem Inv.fcw (I : Inv P C A W σ) (F : σ.Fix ω tm n) {u w} (m : (.fw u, w) ∈ W) : w ∉ σ.ans := by
  obtain ⟨x, i, d⟩ := I.val _ m; cases i; exact ((ctx F).entry (x := .fw ..) trivial ((ctx F).hit d)).1
/-- a body with its word that holds a drawn word is the body of a shown form, or holds only its change -/
theorem Inv.held (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {Z : Body} {v}
    (len : Z.pairs.length = Z.sg.names.length) (hv : wd P Z ∈ A.B) (m : v ∈ Z.sg.names ++ vals [Z]) (o : v ∉ σ.ans) :
    ∃ r ∈ A.ups, v = r.2.chg ∨ Z.sg = r.2.sg ∧ Z.pairs.map srt = r.2.pairs.map srt ∧ Z.f = r.2.f ∧ Z.chg = r.2.chg ∧
      P.ix Z.r = P.ix r.2.r := by
  have src := I.root k hv
  have hA : ∀ {u q w}, (.A u q, w) ∈ W → w ∉ σ.ans := fun m => by
    obtain ⟨x, i, d⟩ := I.val _ m; cases i; exact ((ctx F).entry (x := .rk ..) trivial ((ctx F).hit d)).1
  have hc := fun {u w} => I.fcw F (u := u) (w := w)
  have act : ∀ x ∈ Z.sg.names.zip Z.pairs, Rc.d x.1 (srt x.2) Z.sg ∈ recs P Z := fun x m =>
    .tail _ (List.mem_append_left _ (List.mem_map_of_mem m))
  simp only [vals, List.flatMap_singleton, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, List.mem_append] at m
  rcases or_left_comm.1 m with rfl | m
  · obtain ⟨y, i, p, _, wd, -, mu, -, -, e | ⟨_, -, e⟩ | ⟨_, _, e⟩⟩ := src _ (.head _) ⟨_, .tail _ (.head _), o⟩ <;> try cases e
    exact ⟨_, mu, .inl (Rc.f.inj e).2.2.1⟩
  obtain ⟨w, a, b⟩ : ∃ w ∈ Z.sg.names, w ∉ σ.ans := by
    rcases m with m | ⟨z, m, c⟩
    · exact ⟨v, m, o⟩
    · obtain ⟨w, m⟩ := zip_ex len.symm m
      have m : (w, z) ∈ Z.sg.names.zip Z.pairs := by rw [← List.zip_swap]; exact List.mem_map_of_mem m
      obtain ⟨y, i, p, _, wd, -, -, g, -, e | ⟨q, lt, e⟩ | ⟨_, _, e⟩⟩ := src _ (act _ m) ⟨v, by
        simp only [Rc.words, srt, List.mem_cons]; omega, o⟩ <;>
        try (cases e; done)
      exact ⟨w, (List.of_mem_zip m).1, (show w = _ from (Rc.d.inj e).1) ▸ hA (g (.A q) lt)⟩
  obtain ⟨y0, i0, p0, ℓ0, w0, a0, mu0, g0, -, e | ⟨_, -, e⟩ | ⟨_, _, e⟩⟩ :=
    src (.a false w Z.sg) (.tail _ (List.mem_append_right _ (.tail _ (List.mem_map.2 ⟨w, a, rfl⟩)))) ⟨w, .head _, b⟩ <;> try (cases e; done)
  have e0 := (Rc.a.inj e).2.2
  obtain ⟨y, i, p, ℓ, wd, a1, mu, g, ep, e | ⟨_, -, e⟩ | ⟨_, _, e⟩⟩ :=
    src _ (.head _) ⟨_, .head _, e0 ▸ hc (g0 .fw trivial)⟩ <;> try (cases e; done)
  obtain ⟨e1, e2, e3, -, e4, -⟩ := Rc.f.inj e
  have eu : y0.u = y.u := Sym.fw.inj (I.uniq (l' := .fw _) k F (g0 .fw trivial)
    ((show w0 .fw = wd .fw from (congrArg Sg.fw e0).symm.trans e1) ▸ g .fw trivial))
  cases a0.1.symm.trans (eu ▸ a1.1)
  have nm : Z.sg.names = (List.range p0.n).map (wd <| .A ·) := e0 ▸ List.map_congr_left fun q m =>
    I.same F (g0 (.A q) (List.mem_range.1 m)) (g (.A q) (List.mem_range.1 m)) (by simp only [loc, eu])
  refine ⟨_, mu, .inr ?_⟩
  rw [show ℓ0.2 = ℓ.2 from Option.some.inj ((k.ex.um _ mu0).symm.trans (eu ▸ k.ex.um _ mu))] at e0
  obtain ⟨⟨_, _, _, _, _⟩, _, prs, _, _⟩ := Z
  simp only [body, Sg.mk.injEq] at e0 e1 e2 e3 nm len ⊢
  refine ⟨⟨nm, e1, e0.2.2⟩, List.ext_getElem (by simp [len, nm]) fun q l1 l2 => ?_, e2, e3, e4⟩
  have lt : q < p0.n := by simpa using l2
  have l1 : q < prs.length := by simpa using l1
  obtain ⟨y', i', p', _, w', a2, -, g', ep', e | ⟨q', lt', e⟩ | ⟨_, _, e⟩⟩ := src _ (act (wd (.A q), prs[q])
    (List.mem_iff_getElem.2 ⟨q, by simp; omega, by simp [nm]⟩)) ⟨_, .head _, hA (g (.A q) lt)⟩ <;> try (cases e; done)
  obtain ⟨f1, f2, -⟩ := Rc.d.inj e
  obtain ⟨eu, rfl⟩ := Sym.A.inj (I.uniq (l' := .A _ _) k F (g (.A q) lt) ((show wd _ = _ from f1) ▸ g' (.A q') lt'))
  cases a1.1.symm.trans (eu ▸ a2.1); cases a1.2.trans (eu ▸ a2.2).symm
  simp only [List.getElem_map, List.getElem_range, show srt prs[q] = _ from f2]
  congr 2 <;> exact I.same F (g' (.tg q _) lt) (g (.tg q _) lt) (by simp only [loc, Loc.sym, Pos.label, eu, ← ep, ← ep'])
/-- if the books show no repeat, Build meets none -/
theorem Inv.nodup (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {L c xs vs ys}
    (b : Builds P σ.s C.toHist L A c xs vs) (q : List.Forall₂ (Shown C.toHist W) vs ys) : (marks (xs ++ ys)).Nodup := by
  obtain ⟨⟨b1, -, ⟨b2, -⟩, b3, b6⟩, b4, b5⟩ := b
  have p0 := locs_perm (s := σ.s) (I.link.len fun u p a => (k.pays u p a _).1)
  have q0 := List.Perm.flatMap_left vs fun y _ => p0 y
  rw [← List.map_flatMap] at q0
  have r : List.Forall₂ (fun v l => (l, v) ∈ W) (marks ys) (vs.flatMap (locs C.toHist)) := by
    clear b3 b4 b5 b6 q0
    induction q with
    | nil => exact .nil
    | cons a _ ih => exact List.rel_append a.locs ih
  have ex : ∀ {l l' v}, List.Forall₂ (fun v l => (l, v) ∈ W) l l' → v ∈ l → ∃ z ∈ l', (z, v) ∈ W := fun f m =>
    let ⟨_, m⟩ := List.mem_iff_getElem?.1 m; let ⟨z, a, b⟩ := (f2_get f).1 m; ⟨z, List.mem_of_getElem? a, b⟩
  rw [marks_app, List.nodup_append]
  refine ⟨b2, (List.rel_nodup (r := fun v a => ∃ l, (l, v) ∈ W ∧ l.sym σ.s σ.π = a)
    ⟨fun _ _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => I.same F a c (b.trans d.symm), fun _ _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => b ▸ d ▸ I.uniq k F a c⟩
    (List.forall₂_map_right_iff.2 (r.imp fun _ l a => ⟨l, a, rfl⟩))).2 (q0.nodup_iff.2 b4), ?_⟩
  rintro v m _ m' rfl
  obtain ⟨l, a, w⟩ := ex r m'
  have ms := q0.subset (List.mem_map_of_mem a)
  by_cases o : v ∈ σ.ans
  · obtain ⟨x, i, d⟩ := I.val _ w
    obtain ⟨j, p, u, q, _, _, -, -, -, w', -, -, ⟨g, e, -⟩ | ⟨e, -⟩⟩ := I.opened i fun c => ((ctx F).entry c ((ctx F).hit d)).1 o
    swap; rw [show l.sym _ _ = _ from e] at ms; simp [Loc.sym, syms] at ms
    obtain ⟨z, w2, ow⟩ := (k.ok _ w').2.1 g
    refine b3 _ ow ?_ (I.same F w w2 e ▸ m)
    rw [show l.sym _ _ = _ from e] at ms
    simp only [Loc.sym, Pos.label, syms, List.mem_flatMap, List.mem_cons, reduceCtorEq, false_or,
      List.mem_map, lab, Sym.lab.injEq, Prod.mk.injEq, List.mem_append, and_false, exists_false] at ms
    obtain ⟨y, my, p', -, j', -, _, -, f, -⟩ := ms
    have := name_out.1 (congrArg Thing.isOut f); rw [f] at this
    exact List.mem_map.2 ⟨y, my, (Thing.out.inj this).1.symm⟩
  · obtain ⟨Z, z, mz⟩ := List.mem_flatMap.1 m
    obtain ⟨r, mr, e | e⟩ := I.held k F (b1 Z z).1 (b1 Z z).2.2.1 mz o
    · obtain ⟨i, p, ℓ, wd, -, f, g⟩ := k.ups r mr
      refine b6 r mr ?_ (e ▸ m)
      rw [I.uniq (l' := .chg r.1) k F w (by rw [e, f]; exact g .chg trivial)] at ms
      simp only [Loc.sym, syms, List.mem_flatMap, List.mem_cons, List.mem_map, reduceCtorEq, and_false, exists_false, or_false,
        Sym.chg.injEq, List.mem_append, false_or] at ms
      obtain ⟨y, my, -, -, f⟩ := ms
      exact List.mem_map.2 ⟨y, my, f.symm⟩
    obtain ⟨l', a', w'⟩ := ex (k.ups r mr).locs (marks_srt e.1.symm e.2.1.symm e.2.2.2.1.symm mz)
    exact b5 r mr (decide_eq_true ⟨Z, z, e⟩) _ ((p0 _).subset (List.mem_map_of_mem a')) (I.uniq k F w w' ▸ ms)
theorem Inv.nodup2 (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {L c xs vs ys}
    (b : Builds P σ.s C.toHist L A c xs vs) (q : List.Forall₂ (Shown C.toHist W) vs ys) : ((xs ++ ys).map cf).Nodup := by
  obtain ⟨c1, c2, c3⟩ := b.1.2.2.1.2.1
  have sh : ∀ {y Y}, Shown C.toHist W y Y → (.fw y.u, Y.sg.fw) ∈ W ∧ Y.f = y.f := fun ⟨i, p, ℓ, wd, _, e, g⟩ =>
    by rw [e]; exact ⟨g .fw trivial, rfl⟩
  have key : ∀ {y Y z Z}, Shown C.toHist W y Y → Shown C.toHist W z Z → cf Y = cf Z → (y.u, y.f) = (z.u, z.f) := fun a b e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [Sym.fw.inj (I.uniq (l := .fw _) (l' := .fw _) k F (sh a).1 (e1 ▸ (sh b).1)), ← (sh a).2, e2, (sh b).2]
  have ex : ∀ {vs ys Y}, List.Forall₂ (Shown C.toHist W) vs ys → Y ∈ ys → ∃ y ∈ vs, Shown C.toHist W y Y := fun q m =>
    let ⟨_, m⟩ := List.mem_iff_getElem?.1 m; let ⟨y, a, b⟩ := (f2_get q).2 m; ⟨y, List.mem_of_getElem? a, b⟩
  rw [List.map_append, List.nodup_append]
  refine ⟨c1, ?_, List.forall_mem_map.2 fun Z z => List.forall_mem_map.2 fun Y m e => ?_⟩
  · clear b c3
    induction q with
    | nil => exact .nil
    | cons a q ih =>
      refine List.nodup_cons.2 ⟨fun m => ?_, ih (List.nodup_cons.1 c2).2⟩
      obtain ⟨Y, m, e⟩ := List.mem_map.1 m; obtain ⟨y, m, b⟩ := ex q m
      exact (List.nodup_cons.1 c2).1 (List.mem_map.2 ⟨y, m, key b a e⟩)
  obtain ⟨y0, m, a⟩ := ex q m
  obtain ⟨y, i, p, _, wd, -, mu, g, -, f | ⟨_, -, f⟩ | ⟨_, _, f⟩⟩ := I.root k (b.1.1 Z z).2.2.1 _ (.head _)
    ⟨_, .head _, (Prod.mk.inj e).1 ▸ I.fcw F (sh a).1⟩ <;> try (cases f; done)
  obtain ⟨e1, e2, -⟩ := Rc.f.inj f
  have e' : cf Z = cf _ := Prod.ext e1 e2 |>.trans (show (wd .fw, y.f) = cf (body p.n (p false).v (p false).info (p false).memo 0 y.f wd) from rfl)
  exact c3 _ mu (List.mem_map.2 ⟨y0, m, key a (k.ups _ mu) (e.symm.trans e')⟩) (List.mem_map.2 ⟨Z, z, e'⟩)
theorem Inv.unspent (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {x} (m : x ∈ σ.h.notes)
    (u : x.1 ∉ (C.K σ.s).spent) : Det n (unspentT P C.L x.2) true := by
  have X := ctx F
  refine (Det.each _ _ fun _ _ => X.memW _ _).bind (.pure ?_)
  simp only [Bool.not_eq_true', List.any_eq_false, List.forall_mem_map, id, decide_eq_true_eq]
  intro f _ c
  obtain ⟨v, a, e⟩ := List.mem_map.1 c
  obtain ⟨na, z, d, q⟩ := X.entry (x := x.2.nf f) trivial e.symm
  obtain ⟨j, p, y, κ, l, w⟩ := (I.chain v a).resolve_left na
  obtain ⟨z', i, d'⟩ := I.val _ w; cases X.uniq d' d
  generalize g : Loc.sym _ _ _ = b at i
  cases i <;> try exact q
  rename_i ky
  cases κ <;> simp only [loc, Loc.sym, reduceCtorEq, Pos.label, lab, Sym.lab.injEq, Prod.mk.injEq] at g
  obtain ⟨rfl, -⟩ := g
  unfold Side.name at ky; split at ky
  swap; cases ky
  obtain ⟨_, b, c⟩ := k.spent _ (l.resolve_right nofun); cases b.symm.trans (k.ok _ w).1.2.1.1
  refine u (c _ ?_)
  rw [I.key_inj k F m (look_mem ky) q.1 q.2.1 q.2.2.1]
  exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? ‹_›, rfl⟩
theorem DetOf.needAll {α} {f : α → M Bool} {l b} (h : ∀ a ∈ l, Det n (f a) true) : Det n (needAll b f l) () :=
  (Det.each (fun _ => true) l h).bind (by
    simp only [need, List.all_map, Function.comp_def, id, List.all_eq_true, implies_true, if_true]; exact .pure rfl)
theorem Inv.hid (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {b y} (m : y ∈ (C.K σ.s).vers) (o : Dial.ep ∧ form P y ∉ C.forms) :
    Det n (hidT P σ.h b y) true := by
  unfold hidT; cases c : σ.h.plans.lookup y.u; exact .pure rfl
  refine ((ctx F).memW _ _).bind (.pure ?_)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map]
  rintro ⟨v, -, e⟩
  obtain ⟨-, z, d, q⟩ := (ctx F).entry (x := .ch ..) trivial e.symm
  obtain ⟨_, _, g | g, -⟩ | ⟨l, w, i⟩ := I.src _ d; (cases g; exact q); (cases g; exact q)
  obtain ⟨p, a⟩ := look_some (I.link.keys ▸ List.mem_map.2 ⟨_, look_mem c, rfl⟩)
  obtain ⟨p', f, g⟩ := k.vr _ y m; cases f.symm.trans (k.pays _ p a _).2
  have := I.inj k F (I.link.rid (y := form P y) (κ := .chg) ⟨a, rfl⟩ c g trivial (by
    generalize l.sym _ _ = b at i; cases i <;> try exact q.elim
    rename_i a _ b; cases I.link.idx c a q.1; cases c.symm.trans a; exact b)) i q
  cases l <;> try (cases this; done)
  have nn : ∀ y, ny y = y := fun y => by simp [ny, me, o.1]
  have := Sym.chg.inj this; rw [nn, nn] at this; exact o.2 (this ▸ (k.ok _ w).1)
theorem Inv.enter (k : PubOk C A W) {new h b} (I : Inv P C A W σ) (F : σ.Fix ω tm n)
    (e : σ.h = { h with notes := h.notes ++ new }) : Det n (enter b h new) σ.h := by
  refine Det.bind (DetOf.needAll fun x a => ?_) (.pure e.symm)
  refine (Det.eqT _ _).bind ((Det.eqT _ _).bind (.pure ?_))
  have a := List.mem_product.1 (show (x.1, x.2) ∈ _ from a)
  have := I.key_inj k F (y := x.1) (e ▸ List.mem_append_right _ a.1) (y' := x.2) (e ▸ a.2)
  simp at this ⊢; tauto
theorem Inv.free (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {p e b} (en : Fit σ.h (C.K σ.s) p e)
    {r} (w1 : W1 (C.K σ.s) p C.L.length r) : Det n (freeT P b C.L e.ins) () := by
  refine Det.bind (DetOf.needAll fun x m => ?_) (DetOf.needAll fun x m => ?_)
  · obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, b, c⟩ := (f2_get en.ins).2 m
    have := I.unspent k F (look_mem c) (w1.2.2 z (List.mem_of_getElem? b)).1
    exact this
  refine (Det.eqT _ _).bind (.pure ?_)
  have a := List.mem_product.1 (show (x.1, x.2) ∈ _ from m)
  obtain ⟨z, b, c⟩ := (f2_get en.ins).2 (List.mem_zipIdx_iff_getElem?.1 a.1)
  obtain ⟨z', b', c'⟩ := (f2_get en.ins).2 (List.mem_zipIdx_iff_getElem?.1 a.2)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine or_iff_not_imp_right.2 fun g => ?_
  have q := (ctx F).eqv (x := x.1.1.nf 0) (y := x.2.1.nf 0) trivial trivial (not_not.1 g)
  cases I.key_inj k F (look_mem c) (look_mem c') q.1 q.2.1 q.2.2.1
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 b).1 w1.2.1).1 (b.trans b'.symm)
theorem SimOf.got {α β} {sh 𝓑 I} {x : Bool → Hon U → Option α} {a : Bool → Hon U → α} {f : Bool → Hon U → α → M β}
    {k : Bool → Hon U → β → Play Tag}
    (g : ∀ σ, I σ → x σ.s σ.h = some (a σ.s σ.h)) (h : Sim N ω tm sh 𝓑 (fun s h => f s h (a s h) (k s h)) I) :
    Sim (ι := Id U) N ω tm sh 𝓑 (fun s h => (PrimeInBand.got (t s) (x s h) >>= f s h) (k s h)) I :=
  h.mono fun σ _ i _ => ⟨i, fun _ _ c => by rw [g σ i]; exact c⟩
def planOf (p : Pay G) (u : Nat) (l : List (Nat × TE U)) : TE U := (l.lookup u).getD ⟨0, [], [], [], (p false).w, 0, 0, [], [], [], none, none, none⟩
theorem Link.of {ps s} {h : Hon U} {K t π u p} (l : Link P ps s h K t π) (a : ps.lookup u = some p) :
    h.plans.lookup u = some (planOf p u h.plans) := by obtain ⟨e, g⟩ := l.ex a; simp [planOf, g]
variable {J : Bool → List (List Nat) → Hon U → Prop}
theorem sim_show (k : PubOk C A W) {i p y ℓ} {K : Bool → Hon U → Body → Play Tag} (a : C.toHist.At i y.u p)
    {τ} (hJ : ∀ s π h, J s π h → (h.plans.lookup y.u).bind (·.sg) = some τ)
    (hy : y ∈ C.forms) (w2 : ∀ d, 0 ≤ (p d).rest (C.K d) y.f)
    (ih : ∀ b W', W ⊆ W' → (Shown C.toHist W' y b ∧ b.r = ℓ y.e) → PubOk C A W' →
      SimAt N ω C (fun s h => K s h b) (InvJ P C A W' J)) :
    SimAt N ω C (fun s h => showT (t s) C.toHist h ℓ y (K s h)) (InvJ P C A W J) := by
  unfold showT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p y.u h.plans)
    (fun σ i => i.1.link.of a.1) (Sim.bind ?_))
  refine showAll (l := loc i p y) _ k (fun κ m => ⟨?_, by cases κ <;> trivial, fun s π h l j =>
    l.rid a (l.of a.1) (w2 s) ((k.pays _ p a.1 s).1 ▸ mem_keys.1 m) (by have := hJ s π h j; rw [l.of a.1] at this; exact Option.isSome_iff_exists.2 ⟨_, this⟩)⟩) fun vs W1 e1 s1 z1 k1 =>
    ih _ W1 s1 ⟨⟨i, p, _, _, a, rfl, fun κ o => z1 _ (zip_look e1 (mem_keys.2 o))⟩, rfl⟩ k1
  cases κ <;> first | trivial | exact hy | exact ⟨hy, a, mem_keys.1 m⟩
theorem Inv.ow (I : Inv P C A W σ) (ow) : Inv P C { A with ow := ow } W σ := ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.9⟩
theorem zip3 {α β γ} {l : List α} {a : List β} {b : List γ} {x} (m : x ∈ l.zip (a.zip b)) :
    (x.1, x.2.1) ∈ l.zip a ∧ (x.1, x.2.2) ∈ l.zip b := by
  simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some] at m ⊢
  exact ⟨m.imp fun _ g => ⟨g.1, g.2.1⟩, m.imp fun _ g => ⟨g.1, g.2.2⟩⟩
theorem sim_open (k : PubOk C A W) {i p u} {K : Bool → Hon U → _ → Play Tag} (a : C.toHist.At i u p)
    {τ} (hJ : ∀ s π h, J s π h → (h.plans.lookup u).bind (·.sg) = some τ)
    (ih : ∀ b W', W ⊆ W' → b.2.2.2.1 = u → PubOk C (A.opened b) W' → SimAt N ω C (fun s h => K s h b) (InvJ P C (A.opened b) W' J)) :
    SimAt N ω C (fun s h => openT s (t s) C.toHist h u (K s h)) (InvJ P C A W J) := by
  have len := fun d => (k.pays _ p a.1 d).1
  unfold openT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p u h.plans)
    (fun σ i => i.1.link.of a.1) ?_)
  refine Sim.obs (fun s π => (List.range p.n).filterMap fun q => ((p s).opn (slotAt π i q)).map (q, ·, (p s).txt (slotAt π i q)))
    (fun τ b π f => List.filterMap_congr fun q m => by
      have := b.txt f a (List.mem_range.1 m)
      rw [← b.opn f a (List.mem_range.1 m)]; cases e : (p false).opn _; rfl
      rw [this (by rw [e]; rfl)]) fun ol => ?_
  refine Sim.assume (c := ∀ o ∈ ol, o.1 < p.n) (fun σ n i _ o m => ?_) fun lt => ?_
  · simp only [← i.2, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
    obtain ⟨q, b, _, -, rfl⟩ := m; exact b
  let J' := fun s π (h : Hon U) => J s π h ∧ (∀ o ∈ ol, (p s).opn (slotAt π i o.1) = some o.2.1 ∧ (p s).txt (slotAt π i o.1) = o.2.2) ∧
    opens (p s) (planOf p u h.plans) = ol
  have op := fun o m s π h (l : Link P C.pays s h (C.K s) C.t π) (j : J' s π h) =>
    (j.2.1 o m).2 ▸ l.opn a (l.of a.1) (len s ▸ lt o m) (j.2.1 o m).1
  have sg : ∀ {s π h}, Link P C.pays s h (C.K s) C.t π → J s π h → (planOf p u h.plans).sg = some τ := fun l j => by
    have := hJ _ _ _ j; rwa [l.of a.1] at this
  have cp := fun s π h (l : Link P C.pays s h (C.K s) C.t π) (j : J' s π h) => let g := l.ent _ _ _ a.1 (l.of a.1)
    j.2.2 ▸ cells_perm g.2.1 g.1.ins.length_eq.symm (k.ex.hon s _ _ (k.pays _ p a.1 s).2).2
  have cl : ∀ s π h, Link P C.pays s h (C.K s) C.t π → J' s π h → (shut (p s)).length = (p false).memo.length - ol.length :=
    fun s π h l j => by have := (cp s π h l j).length_eq; simp [k.ex.mem _ p a.1 s] at this; omega
  refine Sim.mono (showAll (J := J') (P := P) (l := fun o : Nat × (Ad × Nat) × Nat => .pos (.opn i p u o.1 false)) ol k
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).1 (by rw [sg l j.1]; rfl) _⟩) fun v1 W1 e1 s1 z1 k1 =>
    showAll (l := fun o : Nat × (Ad × Nat) × Nat => .pos (.opn i p u o.1 true)) ol k1
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).1 (by rw [sg l j.1]; rfl) _⟩) fun v2 W2 e2 s2 z2 k2 =>
    showAll (l := fun o : Nat × (Ad × Nat) × Nat => .cel i p u o.1) ol k2
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).2.2⟩) fun ce Wc ec sc zc kc =>
    showAll (l := .fil u) (x := fun s h m => (planOf p u h.plans).cell ((shut (p s)).getD m 0))
    (List.range ((p false).memo.length - ol.length)) kc (fun m g => ⟨trivial, trivial, fun s π h l j => l.fil a.1 (l.of a.1) (by
      have := cl s π h l j ▸ List.mem_range.1 g; rw [getD_lt this, List.getElem?_eq_getElem])⟩) fun fl Wf _ sf _ kf =>
    showAll (l := fun o : Nat × (Ad × Nat) × Nat => .A u o.1) ol kf
    (fun o m => ⟨trivial, trivial, fun s π h l j => .A (l.of a.1) ((l.ent _ _ _ a.1 (l.of a.1)).2.1 ▸ len s ▸ lt o m)⟩) fun v3 Wr e3 sr z3 kr =>
    showAll (l := fun o : Nat × (Ad × Nat) × Nat => .rc i p u o.1 o.2 false) ol kr
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).2.1 _⟩) fun co W3 eo so zo k3 =>
    have s3 := List.Subset.trans sr so
    Sim.weak (showAll (l := fun o : Nat × (Ad × Nat) × Nat => .rc i p u o.1 o.2 true) (J := J')
      (A := { A with ow := A.ow ++ (v1 ++ v2).map (u, ·) }) (K := fun s h ψ => K s h (opd u τ ol (v1 ++ v2) ce fl (v3.zip co) ψ)) ol
      ⟨k3.1, k3.2, k3.3, k3.4, k3.5, k3.6, k3.7, k3.8, fun l m => (k3.9 l m).imp_right
        (·.mono (fun _ => id) (List.subset_append_left ..)), k3.ex.1, k3.ex.2, k3.ex.3, k3.ex.4, k3.ex.5⟩
    (fun o m => ⟨⟨a, lt o m⟩, ⟨fun b => ?_, (zip_ex (vs := v3.zip co) (by simp [*]) m).imp fun _ g =>
      ⟨so (z3 _ (zip3 g).1), zo _ (zip3 g).2⟩, (zip_ex ec m).imp fun _ g => s3 (sf (zc _ g))⟩,
      fun s π h l j => (op o m s π h l j).2.1 _⟩)
      fun ψ W4 e4 s4 z4 k4 => (ih (opd u τ ol (v1 ++ v2) ce fl (v3.zip co) ψ) W4 (fun _ m => s4 (s3 (sf (sc (s2 (s1 m)))))) rfl
        ⟨k4.1, k4.2, k4.3, k4.4, k4.5, k4.6, k4.7, k4.8, k4.9, k4.ex.1, k4.ex.2, k4.ex.3, List.forall_mem_append.2 ⟨k4.ex.4,
          List.forall_mem_map.2 fun o m => ⟨i, p, u, _, _, _, o.2.2.2, s4 (s3 (sf (zc _ (zip3 m).1))), z4 (_, o.2.2.1) (zip3 (zip3 m).2).1,
            ⟨s4 (so (z3 (_, _) (zip3 (zip3 (zip3 m).2).2).1)), s4 (zo (_, _) (zip3 (zip3 (zip3 m).2).2).2)⟩, rfl⟩⟩, fun r m => look_app (k4.ex.5 r m)⟩).weak fun σ n ⟨I, j⟩ _ =>
        ⟨⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, List.forall_mem_append.2 ⟨fun x m => (I.ex.1 x m).mono .rfl (fun _ => id)
          (List.subset_append_left ..), List.forall_mem_singleton.2 ⟨_, p, I.link.of a.1, a.1, fun i' j' o g => ?_⟩⟩, I.ex.2⟩, j.1⟩)
      fun σ n i _ => ⟨i.1.ow _, i.2⟩)
    fun σ n ⟨⟨I, j⟩, e⟩ F => ?_
  · cases b
    exacts [(zip_ex e1 m).imp fun _ g => ⟨s3 (sf (sc (s2 (z1 _ g)))), by simp [(List.of_mem_zip g).2]⟩,
      (zip_ex e2 m).imp fun _ g => ⟨s3 (sf (sc (z2 _ g))), by simp [(List.of_mem_zip g).2]⟩]
  · obtain ⟨x, m, rfl⟩ := List.mem_map.1 ((List.mem_append.1 ((cp _ _ _ I.link j).symm.subset (List.mem_range.2
      ((List.getElem?_eq_some_iff.1 g).1.trans_le (k.ex.hon _ _ _ (k.pays _ p a.1 _).2).2)))).resolve_right (by simp [shut, g]))
    obtain ⟨y, m'⟩ := zip_ex (vs := ce.zip (ψ.zip (v3.zip co))) (by simp [*]) m
    obtain ⟨z, b, c⟩ := I.val _ (s4 (s3 (sf (zc _ (zip3 m').1))))
    rw [b.fn (op x m _ _ _ I.link j).2.2, I.link.cell ⟨I.link.of a.1, p, a.1, g⟩] at c
    exact ⟨_, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem m')), c⟩
  have j' : J' σ.s σ.π σ.h := ⟨j, fun o m => by
    simp only [← e, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨q, -, _, b, rfl⟩ := m; exact ⟨b, rfl⟩, by
    rw [← e, opens, len]
    exact List.filterMap_congr fun q m => by rw [(I.link.place a (I.link.of a.1) (len _ ▸ List.mem_range.1 m)).1]⟩
  refine ⟨⟨I, j'⟩, fun b u' g => ?_⟩
  simp only [j'.2.2, cl _ _ _ I.link j', sg I.link j]
  exact g
theorem sim_cell (k : PubOk C A W) {i p u} {K : Bool → Hon U → _ → Play Tag} (a : C.toHist.At i u p)
    (ih : ∀ b W', W ⊆ W' → b.1 = u → PubOk C A W' → SimAt N ω C (fun s h => K s h b) (InvJ P C A W' J)) :
    SimAt N ω C (fun s h => cellT s (t s) C.toHist h u (K s h)) (InvJ P C A W J) := by
  have len := fun d => (k.pays _ p a.1 d).1
  unfold cellT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p u h.plans)
    (fun σ i => i.1.link.of a.1) ?_)
  refine Sim.obs (fun s π => (List.range p.n).filterMap fun q => ((p s).opn (slotAt π i q)).map (q, ·, (p s).txt (slotAt π i q)))
    (fun τ b π f => List.filterMap_congr fun q m => by
      have := b.txt f a (List.mem_range.1 m)
      rw [← b.opn f a (List.mem_range.1 m)]; cases e : (p false).opn _; rfl
      rw [this (by rw [e]; rfl)]) fun ol => ?_
  refine Sim.assume (c := ∀ o ∈ ol, o.1 < p.n) (fun σ n i _ o m => ?_) fun lt => ?_
  · simp only [← i.2, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
    obtain ⟨q, b, _, -, rfl⟩ := m; exact b
  let J' := fun s π (h : Hon U) => J s π h ∧ (∀ o ∈ ol, (p s).opn (slotAt π i o.1) = some o.2.1 ∧ (p s).txt (slotAt π i o.1) = o.2.2) ∧
    opens (p s) (planOf p u h.plans) = ol
  have op := fun o m s π h (l : Link P C.pays s h (C.K s) C.t π) (j : J' s π h) =>
    (j.2.1 o m).2 ▸ l.opn a (l.of a.1) (len s ▸ lt o m) (j.2.1 o m).1
  have cp := fun s π h (l : Link P C.pays s h (C.K s) C.t π) (j : J' s π h) => let g := l.ent _ _ _ a.1 (l.of a.1)
    j.2.2 ▸ cells_perm g.2.1 g.1.ins.length_eq.symm (k.ex.hon s _ _ (k.pays _ p a.1 s).2).2
  have cl : ∀ s π h, Link P C.pays s h (C.K s) C.t π → J' s π h → (shut (p s)).length = (p false).memo.length - ol.length :=
    fun s π h l j => by have := (cp s π h l j).length_eq; simp [k.ex.mem _ p a.1 s] at this; omega
  refine Sim.mono (showAll (J := J') (P := P) (l := fun o : Nat × (Ad × Nat) × Nat => .cel i p u o.1) ol k
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).2.2⟩) fun ce Wc ec sc zc kc =>
    showAll (l := .fil u) (x := fun s h m => (planOf p u h.plans).cell ((shut (p s)).getD m 0))
    (List.range ((p false).memo.length - ol.length)) kc (fun m g => ⟨trivial, trivial, fun s π h l j => l.fil a.1 (l.of a.1) (by
      have := cl s π h l j ▸ List.mem_range.1 g; rw [getD_lt this, List.getElem?_eq_getElem])⟩) fun fl Wf _ sf _ kf =>
    showAll (l := loc i p ⟨u, 0, 0⟩) (x := fun _ h κ => rid (planOf p u h.plans) 0 0 κ) (K := fun s h v => .ask .tx
      (Sg.ser ⟨v.tail, v.headD 0, (p false).v, (p false).info, (ce ++ fl).insertionSort (· ≤ ·)⟩) fun τ => K s h (u, τ)) (.fw :: (List.range p.n).map .A) kf
    (List.forall_mem_cons.2 ⟨⟨trivial, trivial, fun s π h l j => .fw (l.of a.1)⟩, List.forall_mem_map.2 fun q m => ⟨trivial, trivial,
      fun s π h l j => .A (l.of a.1) ((l.ent _ _ _ a.1 (l.of a.1)).2.1 ▸ len s ▸ List.mem_range.1 m)⟩⟩) fun v W3 _ s3 _ k3 =>
    let ⟨τ, g⟩ := ask_det (P := P) (ω := ω) k3 .tx (Sg.ser ⟨v.tail, v.headD 0, (p false).v, (p false).info, (ce ++ fl).insertionSort (· ≤ ·)⟩)
    Sim.ask (fun σ n i F => ⟨g σ n i.1 F, i.1.hear τ, i.2.1⟩) (ih (u, τ) W3 (fun _ m => s3 (sf (sc m))) rfl k3))
    fun σ n ⟨⟨I, j⟩, e⟩ F => ?_
  have j' : J' σ.s σ.π σ.h := ⟨j, fun o m => by
    simp only [← e, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨q, -, _, b, rfl⟩ := m; exact ⟨b, rfl⟩, by
    rw [← e, opens, len]
    exact List.filterMap_congr fun q m => by rw [(I.link.place a (I.link.of a.1) (len _ ▸ List.mem_range.1 m)).1]⟩
  refine ⟨⟨I, j'⟩, fun b u' g => ?_⟩
  simp only [j'.2.2, cl _ _ _ I.link j']
  exact g
theorem sim_opens : ∀ (l : List Nat) {A W} {K : Bool → Hon U → _ → Play Tag}, PubOk C A W →
    (∀ u ∈ l, ∃ i p τ, C.toHist.At i u p ∧ ∀ s π h, J s π h → (h.plans.lookup u).bind (·.sg) = some τ) → (∀ os W', W ⊆ W' → os.map (·.2.2.2.1) = l → PubOk C (os.foldl Aux.opened A) W' →
      SimAt N ω C (fun s h => K s h os) (InvJ P C (os.foldl Aux.opened A) W' J)) →
    SimAt N ω C (fun s h => each (openT s (t s) C.toHist h) l (K s h)) (InvJ P C A W J)
  | [], _, W, _, k, _, h => h [] W (fun _ => id) rfl k
  | u :: l, A, W, K, k, g, h =>
    let ⟨_, _, _, a, j⟩ := g u (.head _)
    sim_open (K := fun s h b => each (openT s (t s) C.toHist h) l fun os => K s h (b :: os)) k a j fun b _ s1 e k1 =>
      sim_opens l k1 (fun u m => g u (.tail _ m)) fun os W2 s2 e' k2 =>
        h (b :: os) W2 (List.Subset.trans s1 s2) (by rw [List.map_cons, e, e']) k2
theorem perm_sl {l c : List Nat} (p : l.Perm (List.range c.length)) (d : c.Nodup) :
    (perm (l.map (c.getD · 0))).map (l.getD · 0) = perm c := by
  have len : l.length = c.length := by simpa using p.length_eq
  obtain ⟨τ, k, e⟩ := permOf (n := c.length) (f := (l.getD · 0)) (by rw [← len, map_getD, len]; exact p)
  have : l.map (c.getD · 0) = relabel τ c := by
    conv_lhs => rw [← map_getD l, len, List.map_map]
    exact List.map_congr_left fun i m => by simp only [Function.comp, e i (List.mem_range.1 m)]
  rw [this, ← perm_relabel k d]
  exact List.map_congr_left fun i m => (e i (by simpa using (perm_perm _).subset m)).symm
/-- the sorted names are the same under every matching -/
theorem srt_act {sh π τ i x} (f : Fits N sh π) (hx : sh[i]? = some x) (k : Keeps (τ i) x.1) :
    (perm (π.getD i [])).map ((π.getD i []).getD · 0) = (perm ((act τ π).getD i [])).map (((act τ π).getD i []).getD · 0) := by
  rw [← perm_act' f hx k, List.map_map]
  refine List.map_congr_left fun j m => ?_
  obtain ⟨c, e, -⟩ := f.get hx
  have := List.mem_range.1 ((perm_perm _).subset m)
  simp only [List.getD, act, List.getElem?_mapIdx, e, Option.map_some, Option.getD_some, relabel, List.length_map,
    List.length_range] at this ⊢
  simp [this]
theorem sim_name {𝓑 u} {p : Pay G} {K : Bool → Hon U → Play Tag} (ok : ∀ l ∈ W, l.1.Ok C.toHist)
    (nw : C.pays.lookup u = none) (w : ∀ d, (C.K d).pays.lookup u = some (p d) ∧ Shape P (C.K d) (p d) ∧ (p d).slots.length = p.n)
    (kp : ∀ τ, 𝓑 τ → Keeps (τ C.pays.length) p.n)
    (rel : ∀ ns : List Nat, Sim N ω tm (C.toHist.sh ++ [(p.n, fun _ => 0)]) 𝓑 K
      (Inv P { C with pays := C.pays ++ [(u, p)] } A (ns.zipIdx.map (fun x => (.A u x.2, x.1)) ++ W))) :
    Sim N ω tm C.toHist.sh 𝓑 (fun s h => nameT s (t s) [(u, p)] h (K s)) (Inv P C A W) := by
  let en := fun h : Hon U => planOf p u h.pend
  have he : ∀ σ, Inv P C A W σ → σ.h.pend.lookup u = some (en σ.h) := fun σ I => by
    obtain ⟨e, g⟩ := Option.isSome_iff_exists.1 (I.link.has _ _ (w σ.s).1 (w σ.s).2.1); simp [en, planOf, g]
  let e1 := fun s h (c : List Nat) => ({ en h with c := (sl (p s)).map (c.getD · 0), sg := none } : TE U)
  let co := fun s (h : Hon U) j => (en h).rk ((sl (p s)).idxOf j)
  simp only [nameT]
  refine SimOf.got (a := fun _ h => en h) he (Sim.bind ?_)
  refine Sim.plan (x := co) (p := K) (upd := fun s h c => { h with plans := h.plans ++ [(u, e1 s h c)] })
    (I' := fun σ' => ∃ σ c, Inv P C A W σ ∧ c.length = p.n ∧ σ' = ⟨σ.s, σ.π ++ [c],
      { σ.h with plans := σ.h.plans ++ [(u, e1 σ.s σ.h c)] }, ext (co σ.s σ.h) c ++ σ.D, σ.ans⟩) ?_
    (fun σ c I lc => ⟨σ, c, I, lc, rfl⟩) (Sim.obs (fun _ π => (perm (π.getD C.pays.length [])).map
      ((π.getD C.pays.length []).getD · 0)) (fun τ b π f => srt_act (x := (p.n, fun _ => 0)) f (by simp [Hist.sh]) (kp τ b)) fun ns => (rel ns).weak ?_)
  · intro σ c n I lt F
    refine (ctx F).fresh (x := .rk ..) trivial fun z m q => ?_
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, lt', e⟩ := mem_ext m
      rw [e] at q
      have := (List.idxOf_inj ((sl_perm _).symm.subset (List.mem_range.2 (by rw [(w _).2.2]; exact lt)))).1 q.2
      omega
    · rcases I.src _ m with ⟨_, _, g | g, -⟩ | ⟨l, -, g⟩ <;> try (rw [g] at q; exact q)
      obtain ⟨u', e, a, b⟩ : ∃ u' e, σ.h.plans.lookup u' = some e ∧ (en σ.h).t = e.t := by
        generalize z.1 = x at g q; generalize l.sym _ _ = a at g
        cases g with
        | A o => exact ⟨_, _, o, q.1⟩
        | _ => exact q.elim
      obtain ⟨e0, c, d⟩ := I.link.src _ (look_mem a)
      cases I.link.zi _ c _ (look_mem (he σ I)) (d.symm.trans b.symm)
      exact look_none.1 nw (I.link.keys ▸ List.mem_map.2 ⟨_, look_mem a, rfl⟩)
  rintro _ n ⟨⟨σ, c, I, lc, rfl⟩, rfl⟩ F
  have nd : c.Nodup := by
    have := (List.nodup_cons.1 F.nodup).2
    simp only [Hid.L, ext, List.map_append, List.map_reverse, List.map_map, Function.comp_def] at this
    simpa using (List.nodup_append.1 this).1
  have l := I.link
  simp only [show (σ.π ++ [c]).getD C.pays.length [] = c by simp [← l.lenπ]]
  have pm : (sl (p σ.s)).Perm (List.range c.length) := by rw [lc, ← (w σ.s).2.2]; exact sl_perm _
  have l1 : (e1 σ.s σ.h c).c.length = c.length := by simpa [e1] using pm.length_eq
  have key : ∀ q < c.length, co σ.s σ.h ((perm c).getD q 0) = (e1 σ.s σ.h c).rk ((e1 σ.s σ.h c).act q) := fun q lt => by
    have a : (e1 σ.s σ.h c).act q < (sl (p σ.s)).length := (act_lt (l1 ▸ lt)).trans_eq (List.length_map _)
    rw [← (sl_nd _).idxOf_getElem _ a, ← getD_lt (d := 0) a, ← perm_sl pm nd,
      getD_lt (l := List.map _ _) (by rw [List.length_map, perm_len]; exact l1 ▸ lt), List.getElem_map, ← getD_lt (d := 0)]; rfl
  have nl := look_new (y := e1 σ.s σ.h c) (look_none.2 (l.keys ▸ look_none.1 nw))
  have g := l.pend _ _ _ (w σ.s).1 (he σ I)
  have s1 : σ.D ⊆ ext (co σ.s σ.h) c ++ σ.D := fun _ m => List.mem_append_right _ m
  have gr : Grow C.pays (C.pays ++ [(u, p)]) σ.h { σ.h with plans := σ.h.plans ++ [(u, e1 σ.s σ.h c)] } := ⟨look_app, look_app, id⟩
  have sy : ∀ z ∈ W, z.1.sym σ.s (σ.π ++ [c]) = z.1.sym σ.s σ.π := fun z m => sym_app (ok z m) l.lenπ c
  refine ⟨⟨by simp [l.keys], by simp [l.lenπ], fun u' p' e' a b => ?_,
    List.forall_mem_append.2 ⟨l.src, List.forall_mem_singleton.2 ⟨_, look_mem (he σ I), rfl⟩⟩, l.has,
    fun u p e a b => let g := l.pend u p e a b; ⟨g.1, g.2, g.3⟩, l.z, l.zi⟩,
    fun y m => (I.nts y m).mono gr (fun _ => id) s1, I.dom, fun w i a e => (I.adr w i a e).imp (@s1 _) (@s1 _),
    List.forall_mem_append.2 ⟨fun z m => .inr ?_, fun z m => (I.src z m).imp_right
      fun ⟨x, a, b⟩ => ⟨x, List.mem_append_right _ a, sy _ a ▸ b.mono gr⟩⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => ?_,
      fun x m => (I.val x m).imp fun _ g => ⟨sy _ m ▸ g.1.mono gr, s1 g.2⟩⟩, I.box,
    fun v b => (I.chain v b).imp_right fun ⟨i, p, y, κ, c, e⟩ => ⟨i, p, y, κ, c, List.mem_append_right _ e⟩,
    fun x m => (I.ex.1 x m).mono gr s1, I.ex.2.1, fun u' => by
      rw [← I.ex.2.2, List.lookup_append]; cases σ.h.plans.lookup u'; swap; rfl
      simp only [Option.none_or, List.lookup]; split <;> rfl⟩
  · rcases look_cases a with a | ⟨-, a⟩
    · obtain ⟨e0, b0⟩ := l.ex a; cases b.symm.trans (look_app b0)
      obtain ⟨g, o', o⟩ := l.ent u' p' _ a b0
      have := l.lenπ ▸ (List.getElem?_eq_some_iff.1 (look_idx a)).1
      refine ⟨⟨g.1, g.2, g.3⟩, o', o.trans ?_⟩
      rw [List.map_append, List.idxOf_append_of_mem (a := u') (List.mem_map.2 ⟨_, look_mem a, rfl⟩)]
      simp [List.getD, List.getElem?_append_left this]
    · obtain ⟨rfl, rfl⟩ := look_one a
      cases b.symm.trans nl
      refine ⟨⟨g.1, g.2, g.3⟩, l1.trans (lc.trans (w _).2.2.symm), ?_⟩
      rw [List.map_append, List.idxOf_append_of_notMem (look_none.1 nw),
        show (σ.π ++ [c]).getD _ [] = c by simp [← l.lenπ]]
      exact perm_sl pm nd
  · simp only [ext, List.mem_reverse, List.mem_map] at m
    obtain ⟨⟨v, j⟩, m, rfl⟩ := m
    have m := List.mem_zipIdx_iff_getElem?.1 m
    obtain ⟨q, lt, rfl⟩ := List.mem_iff_getElem.1 ((perm_perm c).symm.subset
      (List.mem_range.2 (List.getElem?_eq_some_iff.1 m).1))
    refine ⟨.A u q, List.mem_append_left _ (List.mem_map.2 ⟨(v, q), mem_zi (by simp [lt, List.getD, show c[(perm c)[q]]? = _ from m]), rfl⟩), ?_⟩
    rw [← getD_lt (d := 0), key q (perm_len c ▸ lt)]; exact .A nl (l1 ▸ perm_len c ▸ lt)
  · have m := List.mem_zipIdx_iff_getElem?.1 m
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 m
    have lt' : x.2 < c.length := by simpa [perm_len] using lt
    refine ⟨_, .A nl (l1 ▸ lt'), List.mem_append_left _ ?_⟩
    rw [← key _ lt', ← e, List.getElem_map, ← getD_lt (d := 0), getD_lt (act_lt lt')]
    exact List.mem_reverse.2 (List.mem_map.2 ⟨_, mem_zi (List.getElem?_eq_getElem _), rfl⟩)
theorem sim_names {𝓑} {K : Bool → Hon U → Play Tag} : ∀ (l : List (Nat × Pay G)) {C : Pub G} {W}, (∀ l ∈ W, l.1.Ok C.toHist) →
    (l.map (·.1)).Nodup → (∀ x ∈ l, C.pays.lookup x.1 = none ∧
      ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Shape P (C.K d) (x.2 d) ∧ (x.2 d).slots.length = x.2.n) →
    (∀ τ, 𝓑 τ → KeepsAll (Hist.sh { C.toHist with pays := C.pays ++ l }) τ) →
    (∀ W', W ⊆ W' → (∀ z ∈ W', z ∈ W ∨ ∃ u q, z.1 = .A u q) →
      Sim N ω tm (Hist.sh { C.toHist with pays := C.pays ++ l }) 𝓑 K (Inv P { C with pays := C.pays ++ l } A W')) →
    Sim N ω tm C.toHist.sh 𝓑 (fun s h => nameT s (t s) l h (K s)) (Inv P C A W)
  | [], _, W, _, _, _, _, h => by simp only [List.append_nil] at h; exact h W (fun _ => id) fun _ => .inl
  | x :: l, C, W, ok, nd, w, kp, h => by
    refine (sim_name (t := t) (K := fun s h => nameT s (t s) l h (K s)) ok (w x (.head _)).1 (w x (.head _)).2
      (fun τ b => kp τ b _ (_, fun _ => 0) (by simp [Hist.sh])) fun ns => ?_).mono fun σ _ I _ => ⟨I, fun _ _ g => ?_⟩
    · have := sim_names l (C := { C with pays := C.pays ++ [x] }) (W := ns.zipIdx.map (fun y => (Loc.A x.1 y.2, y.1)) ++ W)
        (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => trivial,
          fun z m => (ok z m).mono (H' := ⟨_, _, _⟩) ⟨List.prefix_append .., fun _ => id, fun _ => id⟩⟩) (List.nodup_cons.1 nd).2
        (fun z m => ⟨look_none.2 (by
          simpa using ⟨by simpa using look_none.1 (w z (.tail _ m)).1, fun e => (List.nodup_cons.1 nd).1
            (List.mem_map.2 ⟨z, m, e⟩)⟩), (w z (.tail _ m)).2⟩) (by simpa using kp) fun W' s g => by
          simpa using h W' (fun _ m => s (List.mem_append_right _ m)) fun z m => (g z m).elim (fun m =>
            (List.mem_append.1 m).symm.imp_right fun m => let ⟨_, _, e⟩ := List.mem_map.1 m; ⟨_, _, (congrArg Prod.fst e).symm⟩) .inr
      simpa [Hist.sh] using this
    simp only [nameT] at g ⊢
    cases e : σ.h.pend.lookup x.1 <;> rw [e] at g <;> exact g
theorem shape_iff {H : Hist G} {β u p} (j : PrivacyGame.J H β) (a : H.pays.lookup u = some p)
    (c : (p false).common = (p true).common) (w : serves (p false).w ((C.K false).owners (p false).ins) (p false).info =
      serves (p true).w ((C.K true).owners (p true).ins) (p true).info) (d) :
    Shape P (C.K d) (p d) ↔ Shape P (C.K false) (p false) := by
  cases d; rfl
  simp only [Side.common, Prod.mk.injEq] at c
  obtain ⟨-, τ, k, e⟩ := j.1.perm (look_mem a)
  simp only [Shape, ← c.1, ← c.2.1, w]
  refine and_congr_right fun _ => ⟨fun h i l => ?_, fun h i l => ?_⟩
  · rw [(j.2.1 _ (look_mem a) i l).1]; exact h _ (e i l ▸ (k i).2 l)
  · have := h _ ((k.symm i).2 l)
    rwa [(j.2.1 _ (look_mem a) _ ((k.symm i).2 l)).1, ← e _ ((k.symm i).2 l), Equiv.apply_symm_apply] at this
theorem news_look {q x} (m : x ∈ C.news q) : (add P C q).pays.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem m)
  obtain ⟨u, p⟩ := x
  cases List.inj_on_of_nodup_map (news_nodup C q) (look_mem e) m rfl
  simp [add, Pub.add, List.lookup_append, (mem_news m).2.1, e]
theorem sim_reveal {C0 : Pub G} {q β ℓ vs out} {xs : List Body} {ok : List Body → Bool} (k : PubOk C A W) (hH : C.toHist = C0.toHist)
    (hK : ∀ d, (C.K d).pays = (C0.pre d q).pays) (hN : ∀ d, (C0.K d).notes = (C.K d).notes) (j : PrivacyGame.J (add P C0 q) β) (pp : PLag P C0 q)
    (pc : ∀ y ∈ C0.vers false q, ∃ p ∈ (add P C0 q).pays.lookup y.u, ∀ d, Shape P (C.K d) (p d))
    (hv : ∀ y ∈ vs, y ∈ (add P C0 q).forms ∧ y.u ∈ (C0.vers false q).map (·.u) ∧ P.ix (ℓ y.e) = y.e ∧
      ∀ d, ∃ z ∈ (C.K d).vers, z.u = y.u ∧ z.f = y.f)
    (hx : ∀ Y ∈ xs, ∃ r, P.ix r = P.ix Y.r ∧ ⟨.wd, r, recs P Y⟩ ∈ A.B)
    (ho : ∀ sg W σ n ys, PubOk { C with toHist := add P C0 q } { A with sg := sg } W → Inv P { C with toHist := add P C0 q } { A with sg := sg } W σ →
      σ.Fix ω tm n → List.Forall₂ (Shown (add P C0 q) W) vs ys → ok ys)
    (ih : ∀ x os A' W', PubOk { C with toHist := add P C0 q } A' W' → SimAt N ω { C with toHist := add P C0 q }
      (fun s h => κ s (.sent [] x os false, h, A')) (Inv P { C with toHist := add P C0 q } A' W')) :
    SimAt N ω C (fun s h => revealT P s (t s) C0 q ℓ vs out xs ok h A (κ s)) (Inv P C A W) := by
  have le : C.toHist.Le (add P C0 q) := hH ▸ le_add P C0 q
  have nw : ∀ x ∈ C0.news q, C.pays.lookup x.1 = none ∧
      ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Shape P (C.K d) (x.2 d) ∧ (x.2 d).slots.length = Pay.n x.2 := fun x m => by
    obtain ⟨a, b, c⟩ := mem_news m
    obtain ⟨y, a, e⟩ := List.mem_map.1 a
    obtain ⟨p, f, g⟩ := pc y a; cases (news_look m).symm.trans (e ▸ f)
    exact ⟨hH ▸ b, fun d => ⟨hK d ▸ c d, g d, by cases d; exacts [rfl, (j.1.perm (look_mem f)).1]⟩⟩
  have k2 : PubOk { C with toHist := add P C0 q } A W :=
    ⟨adm_ex j, fun u p a => (look_cases a).elim (fun a => k.pays u p (hH ▸ a)) fun a d =>
      let g := (nw _ (look_mem a.2)).2 d; ⟨g.2.2, g.1⟩, k.bk, k.vr, k.dom,
      fun u m => (k.spent u m).imp fun _ g => ⟨le.look g.1, g.2⟩, k.gn, fun r m => (k.ups r m).mono le fun _ => id,
      fun l m => (k.ok l m).imp_left (.mono le), k.ex.1, fun u p a => (look_cases a).elim (fun a => k.ex.2 u p (hH ▸ a)) fun b d => by
        obtain ⟨y, c, rfl⟩ := List.mem_map.1 (mem_news (look_mem b.2)).1
        obtain ⟨p', f, g⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 pp).1 y c
        cases a.symm.trans f; cases d; exacts [rfl, (congrArg (·.2.2.2) g).symm],
      fun u m p a => let ⟨_, b, _⟩ := k.spent u m; k.ex.3 u m p (Option.some.inj (a.symm.trans (le.look b)) ▸ b), k.ex.4, k.ex.5⟩
  have at' : ∀ u ∈ (C0.vers false q).map (·.u), ∃ i p, (add P C0 q).At i u p := fun u m => by
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 m; obtain ⟨p, f, -⟩ := pc y a; exact ⟨_, p, f, rfl⟩
  have hc : ∀ s, ∀ y ∈ C0.vers false q, ∀ p ∈ (add P C0 q).pays.lookup y.u, Shape P (C0.K s) (p s) := fun s y a p f => by
    obtain ⟨p', f', g⟩ := pc y a; cases f.symm.trans f'; exact (g s).of (own_eq (hN s) _)
  simp only [revealT, if_pos (hc _)]
  refine Sim.shrink (𝓑' := Adm (add P C0 q)) (Sim.bind (sim_names _ (fun l m => (k.ok l m).1) (news_nodup ..) nw
    (fun τ b => hH ▸ b.keeps) fun W0 s0 g0 => ?_)) fun τ a => a.mono le
  rw [hH]
  refine Sim.weak (Sim.bind (simEach (C := { C with toHist := add P C0 q }) (J := fun _ _ _ => True) (P := P)
    (Q := fun _ u (b : Nat × Nat) => b.1 = u) (fun _ _ _ _ _ g => g) _ (fun u m W K k' ih => let ⟨_, _, a⟩ := at' u m; sim_cell k' a ih)
    (k2.more s0 fun z m => (g0 z m).imp_right fun ⟨_, _, e⟩ => e ▸ ⟨trivial, trivial⟩) fun ms Wc _ qc kc => ?_))
    fun σ _ I _ => ⟨⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.9⟩, trivial⟩
  have em : ms.map (·.1) = (C0.vers false q).map (·.u) := by
    generalize (C0.vers false q).map (·.u) = l at qc; induction qc <;> simp [*]
  have at2 : ∀ u ∈ (C0.vers false q).map (·.u), ∃ i p τ, (add P C0 q).At i u p ∧ ∀ (_ : Bool) (_ : List (List Nat)) (h : Hon U),
      (∀ u, (h.plans.lookup u).bind (·.sg) = (A.sg ++ ms).lookup u) → (h.plans.lookup u).bind (·.sg) = some τ := fun u m =>
    let ⟨i, p, a⟩ := at' u m; let ⟨τ, b⟩ := look_some (l := A.sg ++ ms) (List.map_append ▸ List.mem_append_right _ (em ▸ m))
    ⟨i, p, τ, a, fun _ _ _ j => (j u).trans b⟩
  replace ho := ho (A.sg ++ ms)
  replace hx : ∀ Y ∈ xs, ∃ r, P.ix r = P.ix Y.r ∧ ⟨.wd, r, recs P Y⟩ ∈ ({ A with sg := A.sg ++ ms } : Aux).B := hx
  replace kc : PubOk { C with toHist := add P C0 q } { A with sg := A.sg ++ ms } Wc :=
    ⟨kc.1, kc.2, kc.3, kc.4, kc.5, kc.6, kc.7, kc.8, kc.9, kc.ex.1, kc.ex.2, kc.ex.3, kc.ex.4, kc.ex.5⟩
  refine Sim.move (p' := fun s h => restT P s (t s) C0 q ℓ vs out xs ok h { A with sg := A.sg ++ ms } (κ s))
    (I' := InvJ P { C with toHist := add P C0 q } { A with sg := A.sg ++ ms } Wc fun _ _ h => ∀ u, (h.plans.lookup u).bind (·.sg) = (A.sg ++ ms).lookup u)
    ?_ fun σ n I F => have I' := I.1.seal fun u m => let ⟨_, _, a⟩ := at' u (em ▸ m); Option.isSome_iff_exists.2 (I.1.link.ex a.1)
      ⟨_, σ.D, ⟨I', I'.ex.2.2⟩, rfl, fun _ _ => id⟩
  replace k2 := k2.pays; have kv := k.vr; clear k
  generalize ({ A with sg := A.sg ++ ms } : Aux) = A' at *
  generalize A.sg ++ ms = sg at *
  rename' A => A0, A' => A
  unfold restT
  refine Sim.bind (simEach (C := { C with toHist := add P C0 q }) (P := P) (Q := fun W y b => Shown (add P C0 q) W y b ∧ b.r = ℓ y.e)
    (fun _ _ _ _ s g => ⟨g.1.mono le_rfl' s, g.2⟩) vs (fun y m W K k' ih => ?_) kc fun ys W1 _ q1 k1 => Sim.detB
      (a := ()) (fun σ n I F => ?_) (Sim.bind (sim_opens _ k1 at2 fun os W2 s2 eo k3 => ?_)))
  · obtain ⟨i, p, _, a, j⟩ := at2 _ (hv y m).2.1
    refine sim_show k' a j (hv y m).1 (fun d => ?_) ih
    obtain ⟨z, b, c, e⟩ := (hv y m).2.2.2 d
    obtain ⟨p', f, g⟩ := kv d z b
    cases f.symm.trans (c ▸ (k2 _ p a.1 d).2); exact e ▸ g
  · rw [ho _ _ _ _ k1 I.1 F (q1.imp fun _ _ => And.left)]; exact .pure rfl
  rw [← (fold_opened os A).1] at hx
  have me := eo ▸ (fold_opened os A).2
  generalize os.foldl Aux.opened A = A at *
  have q2 := List.forall₂_iff_zip.1 (f2_zip (f := fill A.me) (S := fun y b => (Shown (add P C0 q) W1 y b ∧
      A.me.lookup y.u = some b.sg.memo) ∧ b.r = ℓ y.e) q1 fun y m b ⟨⟨i, p, l, wd, c, d, e⟩, f⟩ =>
    ⟨⟨⟨i, p, l, wd, c, by rw [d]; rfl, e⟩, by obtain ⟨_, g⟩ := look_some (me (hv y m).2.1); simp [fill, g]⟩, f⟩)
  generalize (vs.zip ys).map (fill A.me) = ys at *
  refine (ih _ _ { A with ups := A.ups ++ vs.zip ys, B := ((xs ++ ys).map (wd P) : List Obj) + A.B
                          pt := A.pt ++ (ys.flatMap (·.sg.memo)).map (·, none) } W2
    ⟨k3.1, k3.2, k3.3, k3.4, k3.5, k3.6, k3.7, List.forall_mem_append.2 ⟨k3.8, fun r m => (q2.2 m).1.1.mono le_rfl' s2⟩,
    k3.9, k3.ex.1, k3.ex.2, k3.ex.3, k3.ex.4, List.forall_mem_append.2 ⟨k3.ex.5, fun r m => (q2.2 m).1.2⟩⟩).weak
    fun σ _ ⟨I, _⟩ _ => ⟨I.1, I.2, I.3, I.4, I.5, I.6, fun o m x c => (Multiset.mem_add.1 m).elim (fun m0 => ?_)
      fun m => (I.box o m x c).imp_left fun ⟨g, r, b, c⟩ => ⟨g, r, List.mem_append_left _ b, c⟩, I.8, I.ex.1,
      List.forall_mem_append.2 ⟨I.ex.2.1, List.forall_mem_map.2 nofun⟩, I.ex.2.2⟩
  obtain ⟨b, m1, rfl⟩ := List.mem_map.1 m0
  rcases List.mem_append.1 m1 with m | m
  · obtain ⟨r, e, g⟩ := hx b m
    exact (I.box _ g x c).imp_left fun ⟨_, r, b, d, c⟩ => ⟨rfl, r, List.mem_append_left _ b, e.symm.trans d, c⟩
  obtain ⟨y, m⟩ := zip_ex q2.1 m
  have m' : (y, b) ∈ vs.zip ys := by rw [← List.zip_swap]; exact List.mem_map_of_mem m
  exact .inl ⟨rfl, (y, b), List.mem_append_right _ m', show P.ix b.r = _ from (q2.2 m').2 ▸ (hv y (List.of_mem_zip m').1).2.2.1, c⟩
end PrivacyGame.PrimeInBand
