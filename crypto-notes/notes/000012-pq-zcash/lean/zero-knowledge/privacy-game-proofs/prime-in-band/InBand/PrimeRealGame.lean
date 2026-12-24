import InBand.PrimeRealBuild
/-! Give, Block, the whole game -/
namespace PrivacyGame.PrimeInBand
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Par} {ω : K Tag Nat → Nat} {s t : Bool} {F : List Frm} {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "EV" => Tm.ev ω
local notation "SC" => scheme (U := U) P
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm × List Frm} {L : Led} {ld : List Nat} {τ : Nat}
  {Q : List (Nat × List (Fin U)) × Nat} {a : Aux} {V : View U}
local notation "RI" => RInv P ω s
local notation "RS" q:max => DenS ω t (stepT P s t F C h a q) (Done P ω s F C σ q)
variable (ω) in
abbrev Oth (x y : Hd × NT U) : Prop := ¬ (x.2.a = y.2.a ∧ x.2.k = y.2.k ∧ x.2.N.rcm.ev ω = y.2.N.rcm.ev ω ∧ x.2.id.ev ω = y.2.id.ev ω)
variable (ω) in
abbrev Kept (K : Book G) (z : Hd × NT U) : Prop :=
  z.2.k ≤ (adrs K z.2.a).length ∧ EV z.2.id = hn (Ho ω) .cm (z.2.N.map EV)
theorem den_enter (new) : DenS ω t (enter t h new) fun h' => h' = { h with notes := h.notes ++ new } ∧
    ∀ x ∈ new, ∀ y ∈ h.notes ++ new, x.1 = y.1 ∨ Oth ω x y := by
  refine (DenS.needAll (fun x : (Hd × NT U) × (Hd × NT U) => decide (x.1.1 = x.2.1 ∨ Oth ω x.1 x.2)) fun x _ => ?_).bind
    fun _ b => .of (.pure rfl) ⟨rfl, fun x m y m' => of_decide_eq_true (b (x, y) (List.mem_product.2 ⟨m, m'⟩))⟩
  refine (Den.eqT _ _).bind ((Den.eqT _ _).bind (.pure ?_))
  rw [Bool.eq_iff_iff]; simp; tauto
variable (ω) in
def St (V : View U) (ns : List (Hd × NT U)) (σ : Priv G) : Prop :=
  ∃ l, view σ = { V with took := l } ∧ l.map (rs ω V.box.2) = ns.map (tk ω)
theorem RInv.take (I : RI K ps fs L ld τ Q h a V) {ns} {y : Hd × NT U} {b} {x : Op} (e : St ω V ns σ)
    (k : y.2.k ≤ (adrs K y.2.a).length) (g : Good P ω C.L y.2 b) (o : ∀ z ∈ ns, Oth ω y z ∧ Kept ω K z)
    (nt : note (Ho ω) V.box.2 (adv ω y.2.a y.2.k, x) = some (y.2.N.map EV))
    (pl : x.elim (fun _ => y.2.k == 0) (fun z => decide (z.1 ∈ C.L.flatten.map (·.sg))) = true) :
    (σ.take SC ω C y.1 y.2.a (adv ω y.2.a y.2.k, x)).1 =
      some (y.2.N.v, y.2.b) ∧
    St ω V (ns ++ [y]) (σ.take SC ω C y.1 y.2.a (adv ω y.2.a y.2.k, x)).2 := by
  obtain ⟨l, e, el⟩ := e
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [y.2.a]) (m := (SC).take (adv ω y.2.a y.2.k, x))
    (x := some (y.2.N.v, y.2.b)) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, e, I.idx k, I.wal,
        show σ.box = V.box from congrArg View.box e, nt, g.bn]
      rw [if_pos]; rfl
      refine ⟨pl, k, g.pk, g.v, g.cm.2, List.forall_mem_map.2 fun z m c => ?_⟩
      obtain ⟨m, d⟩ := List.mem_filter.1 m
      obtain ⟨z', mz, f⟩ := List.mem_map.1 (el ▸ List.mem_map_of_mem m)
      simp only [tk, rs, Prod.mk.injEq] at c f
      replace d : z'.2.a = y.2.a := f.2.1.trans (of_decide_eq_true d)
      rw [← f.2.2.1, ← f.2.2.2] at c
      exact (o z' mz).1 ⟨d.symm, by rw [← I.idx k, ← c.1, ← d, I.idx (o z' mz).2.1], (Prod.mk.inj (Option.some.inj c.2)).1.symm,
        by rw [g.id, (o z' mz).2.2]; simpa using (Prod.mk.inj (Option.some.inj c.2)).2.symm⟩)
  refine ⟨e1, l ++ [(y.1, y.2.a, adv ω y.2.a y.2.k, x)], ?_, by simp only [List.map_append, el, List.map_singleton, rs, nt]; rfl⟩
  rw [show σ.box = (view σ).box from rfl, e] at e2
  simp only [Priv.take, e1, show σ.took = _ from congrArg View.took e]
  exact congrArg (fun W : View U => ({ W with took := l ++ [(y.1, y.2.a, adv ω y.2.a y.2.k, x)] } : View U)) e2
theorem Good.mono {L' b} {x : NT U} (d : Good P ω L x b) (hl : L <+: L') : Good P ω L' x b := by
  have : born L' (hn (Ho ω) .cm (x.N.map EV)) = born L (hn (Ho ω) .cm (x.N.map EV)) := by
    obtain ⟨l, rfl⟩ := hl
    have := d.bn ▸ d.cm.2
    simp only [born] at this ⊢
    rw [List.findIdx_append, if_pos (by omega)]
  exact ⟨d.v, d.pk, ⟨d.cm.1, d.cm.2.trans hl.length_le⟩, this.trans d.bn, d.id⟩
theorem born_on {c} (b : born L c ≤ L.length) : c ∈ vals L.flatten := by
  obtain ⟨x, m, g⟩ := List.findIdx_lt_length.1 b
  exact vals_mono (L := [x]) (by simpa using m) (by simpa using g)
theorem RInv.grow (I : RI K ps fs L ld τ Q h a V) {L' ld' gv' new nb} (hl : L <+: L')
    (ho : ld ⊆ ld') (hf : List.Forall₂ (NR P ω K L' ld' (τ + 1)) new nb)
    (hg : ∀ y ∈ gv', y ∈ a.gv ∨ ∃ w g b, K.adr.lookup (.inl (y.2.1.pk, y.1.2)) = some w ∧
      (g, ⟨w, (adrs K w).idxOf (.inl (y.2.1.pk, y.1.2)) + 1, y.2.1.map .w, .w y.2.2, 0, b⟩) ∈ new) (st : St ω V (h.notes ++ new) σ) :
    RI { K with notes := K.notes ++ nb } ps fs L' ld' (τ + 1) Q { h with notes := h.notes ++ new } { a with gv := gv' }
      (view σ) := by
  obtain ⟨l, e, el⟩ := st
  rw [e]
  refine ⟨I.wal, I.w1, I.w2, I.box, el, List.rel_append (I.nts.imp fun _ _ ⟨a, b, c, d, e, f⟩ =>
    ⟨a, b, c, d.mono hl, e, f.mono (Nat.le_succ _) ho⟩) hf, I.adr, I.adr0, I.nd,
    fun u p b => ?_, I.live, I.live0, I.u1, fun y m => (I.u2 y m).imp_left Nat.lt_succ_of_lt, I.u3, I.a1, I.a2, fun y m =>
      (hg y m).elim (fun m => let ⟨w, g, c, a, b⟩ := I.gvn y m; ⟨w, g, c, a, List.mem_append_left _ b⟩)
      fun ⟨w, g, c, a, b⟩ => ⟨w, g, c, a, List.mem_append_right _ b⟩, I.q, I.ow, I.ti.1, I.ti.2, I.ti.3, I.ti.4⟩
  obtain ⟨c, d, e⟩ := I.pend u p b
  refine ⟨Iff.trans ⟨(·.of (own_app rfl d).symm), (·.of (own_app rfl d))⟩ c, fun x m => ?_, fun z g => ⟨(e z g).1, (e z g).2.1.imp fun _ _ => look_app, by
    rw [rest_app (K := K) rfl d]; exact (e z g).2.2⟩⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (d x m); simp only [look_app g]; rfl
theorem RInv.old (I : RI K ps fs L ld τ Q h a V) {y} (m : y ∈ h.notes) :
    Kept ω K y ∧ Old τ ld y.1 := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨z, -, g⟩ := (f2_get I.nts).1 m; exact ⟨⟨g.2.2.2.2.1, g.2.2.2.1.id⟩, g.2.2.2.2.2⟩
theorem born_mem {c} : ∀ {L : Led}, c ∈ vals L.flatten → c ∈ vals (L.take (L.findIdx (c ∈ vals ·) + 1)).flatten
  | b :: L, m => by
    have va : ∀ a b, vals (a ++ b) = vals a ++ vals b := fun _ _ => List.flatMap_append
    simp only [List.take_succ_cons, List.flatten_cons, va, List.mem_append, List.findIdx_cons] at m ⊢
    refine or_iff_not_imp_left.2 fun g => ?_
    rw [if_neg (mt of_decide_eq_true g)]; exact born_mem (m.resolve_left g)
variable (P ω C σ) in
/-- Take refuses x at address v of wallet w -/
def Fails (w : Fin U) (v : Ad) (x : Op) : Prop := ∀ N, note (Ho ω) σ.box.2 (v, x) = some N →
  ¬ (x.elim (fun _ => ((view σ).cur w).idx ω v == 0) (fun y => decide (y.1 ∈ C.L.flatten.map (·.sg))) = true ∧ N.pk = v.1 ∧ N.v ≤ P.M ∧
    born C.L (hn (Ho ω) .cm N) ≤ C.L.length ∧ ∀ y ∈ ((view σ).held w).2, (y.1, (note (Ho ω) σ.box.2 y).map fun N => (N.rcm, hn (Ho ω) .cm N)) ≠
      (v, some (N.rcm, hn (Ho ω) .cm N)))
theorem RInv.again (I : RC P ω s F C h a (view σ)) {y} (m : y ∈ h.notes) :
    ∃ z ∈ ((view σ).held y.2.a).2, (z.1, (note (Ho ω) σ.box.2 z).map fun N => (N.rcm, hn (Ho ω) .cm N)) =
      (adv ω y.2.a y.2.k, some (EV y.2.N.rcm, hn (Ho ω) .cm (y.2.N.map EV))) := by
  obtain ⟨z, mz, f⟩ := List.mem_map.1 (I.took ▸ List.mem_map_of_mem (f := tk ω) m)
  simp only [tk, rs, Prod.mk.injEq] at f
  exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨mz, decide_eq_true f.2.1⟩), by
    rw [f.2.2.1, show note (Ho ω) σ.box.2 _ = _ from f.2.2.2]; rfl⟩
theorem den_read (I : RC P ω s F C h a (view σ)) {v x w} (wh : (C.K s).adr.lookup (.inl v) = some w) :
    DenS ω t (readT s t (Ho ω .tx (x.getRight?.elim [] (·.1.ser))) C h a v x) fun g => (∃ y, x = .inr y ∧ y.1 ∈ C.L.flatten.map (·.sg) ∧
      note (Ho ω) σ.box.2 (v, x) = g.bind (parse (Ho ω .tx (x.getRight?.elim [] (·.1.ser))) v)) ∨ g = none ∧ Fails P ω C σ w v x := by
  have pk : v = adv ω w _ := Option.some.inj (I.adr _ _ wh)
  unfold readT; split
  · rename_i e
    refine .of (.pure rfl) (.inr ⟨rfl, fun N c d => ?_⟩)
    cases x
    · have := I.idx (idx_le wh); rw [← pk] at this; simp [this] at d
    · simp only [Sum.getRight?_inr, Option.bind_some, if_pos (of_decide_eq_true d.1)] at e
      simp only [note, Sum.elim_inr, e] at c; cases c
  rename_i c e
  obtain ⟨y, ⟨⟩, e⟩ : ∃ y, x = .inr y ∧ _ := by simpa only [Option.bind_eq_some_iff, Sum.getRight?_eq_some_iff] using e
  obtain ⟨on, e⟩ := Option.ite_none_right_eq_some.1 e
  have nt : note (Ho ω) σ.box.2 (v, .inr y) = (σ.box.2.lookup c).bind (parse (Ho ω .tx y.1.ser) v) := by
    simp only [note, Sum.elim_inr, e, txid, Nat.cast_id, List.map_id']; rfl
  split
  rotate_left
  iterate 2
    rename_i g; exact .of (.pure rfl) (.inl ⟨y, rfl, on, by rw [nt, show σ.box.2.lookup c = _ from I.ti.t1 c (by simp [g]), g]; rfl⟩)
  obtain ⟨z, mz, l, ce, tl⟩ := I.ti.t3 c ‹_›
  refine .bind (.needAll _ fun x _ => Den.bind (.eqT _ _) (.bind (.each _ _ fun _ _ => .eqT _ _) (.bind (.memW _ _)
    (.bind (.each (fun j : Hd × NT U => decide (EV j.2.N.pk = EV (x.2.1.mint (.w (Ho ω .tx y.1.ser)) x.2.2).pk) && decide (EV j.2.N.rcm = EV (x.2.1.mint (.w (Ho ω .tx y.1.ser)) x.2.2).rcm) &&
      decide (EV (hn .h .cm j.2.N) = EV (hn .h .cm (x.2.1.mint (.w (Ho ω .tx y.1.ser)) x.2.2))))
      _ fun _ _ => .bind (.eqT _ _) (.bind (.eqT _ _) (.bind (.eqT _ _) (.pure rfl)))) (.pure rfl))))) fun _ g1 =>
    .bind (.needAll _ fun x _ => Den.bind (.eqT _ _) (.pure rfl)) fun _ g2 => .of (.pure rfl) ?_
  obtain ⟨c1, rfl⟩ := Prod.mk.inj ((cell_ev ..).symm.trans ce)
  have g := g1 z (List.mem_filter.2 ⟨mz, decide_eq_true (by_contra fun o => by
    simp only [ents, List.mem_flatMap, List.mem_map, Option.mem_toList] at mz
    obtain ⟨r, -, e, b, i, -, rfl⟩ := mz; cases b.symm.trans (I.live0 _ (look_none.2 o)))⟩)
  rw [c1, decide_eq_true (show c = EV (.w c) from rfl), Bool.not_true, Bool.false_or] at g
  rw [nt, show σ.box.2.lookup c = _ from tl]
  cases o : a.ot.lookup c <;> rw [o] at g
  swap
  · simp only [Option.elim, Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp, id] at g
    refine .inl ⟨y, rfl, on, congrArg (fun l => (some l).bind _) ?_⟩
    rw [if_pos g.1.1]
    exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_iff_zip.2 ⟨g.1.2.symm, fun m => g.2 _ m⟩)
  refine .inr ⟨rfl, fun N n ⟨_, d1, _, d2, d3⟩ => ?_⟩
  rw [nt, show σ.box.2.lookup c = _ from tl] at n
  split at n; swap; cases n
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 n
  simp only [Option.elim, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.any_map,
    List.any_eq_true, Function.comp, id, Bool.and_eq_true] at g g2
  obtain ⟨y, m, ⟨f1, f2⟩, f5⟩ := g.resolve_left (not_or.2 ⟨by omega, fun c => of_decide_eq_false c (born_on d2)⟩)
  obtain ⟨i, m'⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨_, -, nr⟩ := (f2_get I.nts).1 m'
  obtain ⟨f3, f4⟩ := (g2 y m).resolve_right (not_not.2 (nr.2.2.2.1.pk.symm.trans (f1.trans d1)))
  cases wh.symm.trans f3
  obtain ⟨z, mz, f⟩ := I.again m
  exact d3 z mz (by rw [f, f4, ← pk, f2, show hn (Ho ω) .cm (y.2.N.map EV) = _ from f5]; rfl)
theorem rstep_give (I : RC P ω s F C h a (view σ)) {v x0 w} (wh : (C.K s).adr.lookup (.inl v) = some w) :
    RS (.give v x0) := by
  have pk : v = adv ω w _ := Option.some.inj (I.adr _ _ wh)
  have no : Fails P ω C σ w v x0 → Done P ω s F C σ (.give v x0) (.fail, h, a) := fun c => by
    obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [w])
      (m := (SC).take (v, x0)) (x := none) (B := σ.box) (by
        simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some]
        cases e : note (Ho ω) σ.box.2 (v, x0); rfl
        rw [Option.bind_some, if_neg fun d => c _ e ⟨d.1, d.2.2⟩])
    refine ⟨by simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1], ?_⟩
    have : view (answer P.E SC ω s C σ (.give v x0)).2 = view σ := by
      refine Eq.trans ?_ e2; simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1, id]; simp [view, Priv.run]
    rw [this]; exact I.tock
  refine .den (x := Ho ω .tx _) (fun _ => rfl) ((den_read I wh).bind ?_)
  rintro g (⟨y, rfl, on, nt⟩ | ⟨rfl, c⟩)
  swap; exact .of (.pure rfl) (no c)
  cases e : g.bind _ <;> rw [e] at nt; exact .of (.pure rfl) (no fun _ c => by cases nt.symm.trans c)
  rename_i x
  simp only [Option.elim, giveT, wh]
  refine .den (x := hn (Ho ω) .cm x) (fun _ => rfl) ?_
  split
  · rename_i c
    obtain ⟨c0, c1, c2, -⟩ := c
    refine (den_enter _).bind ?_
    rintro _ ⟨rfl, o⟩
    have g : Good P ω C.L ⟨w, (adrs (C.K s) w).idxOf (.inl v) + 1, x.map .w, .w (hn (Ho ω) .cm x), 0,
      born C.L (hn (Ho ω) .cm x)⟩ _ := ⟨c1, c0.trans (congrArg _ pk), ⟨le_rfl, c2⟩, rfl, rfl⟩
    have e := I.take (σ := σ) (y := (.given C.t, ⟨w, _, x.map .w, _, _, _⟩)) (x := .inr y) ⟨_, rfl, I.took⟩ (idx_le wh) g
      (fun z m => ⟨(o _ (.head _) z (List.mem_append_left _ m)).resolve_left fun e => Nat.lt_irrefl _
        (show Old C.t C.landed (.given _) from (show Hd.given C.t = z.1 from e) ▸ (I.old m).2), (I.old m).1⟩)
      (by simp only [← pk]; exact nt) (decide_eq_true on)
    simp only [← pk] at e
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map]; erw [e.1]; rfl, ?_⟩
    simp only [answer, wh, Option.elim, Prod.map, id, RC, nextF, Pub.after, Pub.book]
    exact (I.grow List.prefix_rfl (fun _ => id) (.cons ⟨rfl, rfl, rfl, g, idx_le wh, Nat.lt_succ_self _⟩ .nil)
      (nb := [(.given C.t, ⟨w, x.v, _⟩)]) (fun y m => (List.mem_append.1 m).imp_right fun m => by
        cases List.mem_singleton.1 m; simp only [c0]; exact ⟨w, _, _, wh, .head _⟩) e.2).tock
  · rename_i c
    refine .of (.pure rfl) (no fun N n ⟨_, e, c1, c3, c4⟩ => ?_)
    cases nt.symm.trans n
    refine c ⟨e, c1, c3, fun y m q => ?_⟩
    obtain ⟨w', g, _, d, f⟩ := I.gvn y m
    simp only [Prod.mk.injEq] at q
    rw [q.1, q.2.1, e] at d f; cases wh.symm.trans d
    obtain ⟨z, mz, f'⟩ := I.again f
    exact c4 z mz (by rw [f', ← q.2.2.1, ← q.2.2.2, ← (I.old f).1.2]; simp only [← pk]; rfl)
theorem den_sole (I : RC P ω s F C h a (view σ)) {r p e} (m : r ∈ a.ups) (k : (C.K s).pays.lookup r.1.u = some p)
    (c : h.pend.lookup r.1.u = some e) (pl : h.plans.lookup r.1.u = some (e.live ω)) : DenS ω t (soleT t h a r.1.u p)
      fun _ => ∀ j ∈ shut p, σ.box.2.lookup ((e.ev ω).cell (Ho ω) j).1 = some ((e.ev ω).cell (Ho ω) j).2 := by
  refine .got pl (.bind (.needAll _ fun _ _ => Den.bind (.memW _ _) (.pure rfl)) fun _ g1 =>
    .imp (.needAll _ fun _ _ => Den.bind (.eqT _ _) (.pure rfl)) fun _ g2 j mj => ?_)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at g1 g2
  obtain ⟨-, _, ℓ, c', d, -⟩ := I.a1 r m; cases c.symm.trans c'
  have ce : ((e.ev ω).cell (Ho ω) j).1 = EV (tm ((e.live ω).cell j)) := congrArg Prod.fst (cell_ev e j)
  obtain ⟨_ | z, g⟩ := look_some (x := ((e.ev ω).cell (Ho ω) j).1) (I.ti.t2 r m (by
    rw [d]; exact (List.mem_insertionSort _).2 (List.mem_map_of_mem (List.mem_map_of_mem
      (((I.pend _ _ k).2.2 _ c).1.q.2.2.2 ▸ (List.mem_filter.1 mj).1 : j ∈ List.range e.memo.length)))))
  swap; exact absurd (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem g, rfl⟩, ce⟩) (g1 j mj)
  obtain ⟨x, mx, l, f, tl⟩ := I.ti.t3 _ g
  obtain ⟨e1, rfl⟩ : r.1.u = x.1 ∧ j = x.2.2 := (g2 (j, x) (List.mem_product.2 ⟨mj, mx⟩)).resolve_right
    (not_not.2 (ce.symm.trans (congrArg Prod.fst ((cell_ev ..).symm.trans f)).symm))
  simp only [ents, List.mem_flatMap, List.mem_map, Option.mem_toList] at mx
  obtain ⟨_, -, _, b, _, -, rfl⟩ := mx
  rw [show r.1.u = _ from e1] at pl; cases pl.symm.trans b; exact tl.trans (congrArg (some ·.2) f).symm
theorem fold_st {α β γ} {St : List β → γ → Prop} {f : γ → α → γ} {g : α → List β} {R : β → β → Prop} : ∀ (l : List α) (ns x),
    (∀ a ∈ l, ∀ ns x, St ns x → (∀ x ∈ g a, ∀ y ∈ ns, R y x) → (g a).Pairwise R → St (ns ++ g a) (f x a)) → St ns x →
    (∀ x ∈ l.flatMap g, ∀ y ∈ ns, R y x) → (l.flatMap g).Pairwise R → St (ns ++ l.flatMap g) (l.foldl f x)
  | [], _, _, _, e, _, _ => by simpa using e
  | a :: l, ns, x, h, e, b, c => by
    rw [List.flatMap_cons] at b c ⊢
    obtain ⟨c1, c2, c3⟩ := List.pairwise_append.1 c
    rw [List.foldl_cons, ← List.append_assoc]
    exact fold_st l _ _ (fun a m => h a (.tail _ m)) (h a (.head _) ns x e (fun x m => b x (List.mem_append_left _ m)) c1)
      (fun x m y m' => (List.mem_append.1 m').elim (b x (List.mem_append_right _ m) y) fun m' => c3 y m' x m) c2
theorem made_nd {ε η} {l : List (Nat × Nat)} (nd : (l.map (·.1)).Nodup) :
    (l.flatMap fun x => (ps.lookup x.1).toList.flatMap fun p => madeT ε η K h x.1 x.2 (p s)).Pairwise (·.1 ≠ ·.1) := by
  have sh : ∀ u f, ∀ x ∈ (ps.lookup u).toList.flatMap fun p => madeT ε η K h u f (p s),
      x.1 = .rest u ∨ ∃ j, x.1 = .slot u j := fun y p x m => by
    simp only [madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨_, -, e, -, rfl | ⟨_, -, _, -, rfl⟩⟩ := m; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, (List.pairwise_map.1 nd).imp fun c z m z' m' e => c ?_⟩
  · unfold madeT; cases ps.lookup x.1; exact .nil
    rename_i p
    cases h.plans.lookup x.1; exact .nil
    simp only [Option.toList_some, List.flatMap_singleton, List.pairwise_cons, List.pairwise_filterMap]
    refine ⟨fun z m => ?_, List.Pairwise.filter _ (List.Pairwise.imp («R» := fun o o' => o.1.1 ≠ o'.1.1) ?_ ?_)⟩
    · simp only [List.mem_filterMap, Option.map_eq_some_iff] at m
      obtain ⟨_, -, _, -, rfl⟩ := m; nofun
    · intro o o' c z m z' m'
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m'
      exact fun e => c (Hd.slot.inj e).2
    · have := (List.nodup_append.1 (sl_nd (p s))).2.1
      rw [← List.zipIdx_map_fst 0 (p s).outs, List.map_map] at this
      exact List.pairwise_map.1 this
  · rcases sh _ _ z m with a | ⟨_, a⟩ <;> rcases sh _ _ z' m' with a' | ⟨_, a'⟩ <;> rw [a, a'] at e <;> simp_all
theorem lands_eq (I : RC P ω s F C h a (view σ)) {b : List Body} (n : (b.map (·.sg)).Nodup)
    (hd : ∀ y ∈ (C.K s).vers, y.form P.E ∈ C.forms → form P y ∉ F → ∀ e ∈ h.plans.lookup y.u, EV (tm (rid e (P.ix y.r) y.f .chg)) ∉ vals b)
    {u} (mu : u ∈ C.pays.map (·.1)) :
    ((σ.ups.find? fun x => x.1.u = u && x.1.form P.E ∈ C.forms && holds P b x.2.up.1).map fun x => (x.1.u, x.1.f, P.ix x.1.r)) =
      (a.ups.find? fun x => x.1.u = u && holds P b x.2).map fun x => (u, x.1.f, x.1.e) := by
  have tr : ∀ x ∈ σ.ups, ∀ z ∈ a.ups, form P x.1 = z.1 → holds P b x.2.up.1 = holds P b z.2 := fun x m z m' e => by
    obtain ⟨-, e1, c, d⟩ := I.u1 x m; obtain ⟨-, e2, ℓ, c', d', g⟩ := I.a1 z m'
    rw [← e] at c' d' g; cases c.symm.trans c'; rw [d, d']; simp only [holds, show P.ix (bodyR ω _ _ ℓ).r = _ from g]; rfl
  cases c : σ.ups.find? _ <;> cases c' : a.ups.find? _
  · rfl
  · rename_i z
    have m := List.mem_of_find?_eq_some c'; have g := List.find?_some c'
    obtain ⟨x, mx, e, e'⟩ := (I.a2 _ (I.a1 z m).1).2
    refine absurd ?_ (List.find?_eq_none.1 c x mx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, tr x mx z m e] at g ⊢
    exact ⟨⟨(congrArg Frm.u e).trans g.1, e'⟩, g.2⟩
  · rename_i x
    have m := List.mem_of_find?_eq_some c; have g := List.find?_some c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    obtain ⟨Y, mz⟩ := (I.a2 (form P x.1) (by_contra fun o => by
      obtain ⟨mv, e, k, d⟩ := I.u1 x m; obtain ⟨p, a⟩ := look_some (g.1.1 ▸ mu); obtain ⟨-, -, e', k', pl⟩ := I.live _ _ a
      cases k.symm.trans k'; obtain ⟨Z, z, -, -, -, c, -⟩ := of_decide_eq_true g.2
      exact hd _ mv g.1.2 o _ pl (List.mem_flatMap.2 ⟨Z, z, by rw [c, d]; exact .head _⟩))).1
    refine absurd ?_ (List.find?_eq_none.1 c' _ mz)
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← tr x m _ mz rfl]; exact ⟨g.1.1, g.2⟩
  · rename_i x z
    have g := List.find?_some c; have g' := List.find?_some c'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g g'
    obtain ⟨mv, e1, k, d⟩ := I.u1 x (List.mem_of_find?_eq_some c)
    obtain ⟨-, e2, ℓ, k', d', ep⟩ := I.a1 z (List.mem_of_find?_eq_some c')
    rw [g'.1, ← g.1.1] at k'; cases k.symm.trans k'
    rw [d] at g; rw [d'] at g'
    obtain ⟨Z, z1, s1, -, f1, -, r1⟩ := of_decide_eq_true g.2
    obtain ⟨Z', z2, s2, -, f2, -, r2⟩ := of_decide_eq_true g'.2
    cases List.inj_on_of_nodup_map n z1 z2 (s1.trans s2.symm)
    simp only [Option.map_some, g.1.1, show x.1.f = z.1.f from f1.symm.trans f2,
      show P.ix x.1.r = z.1.e from r1.symm.trans (r2.trans ep)]
theorem rstep_block (I : RC P ω s F C h a (view σ)) (hep : Dial.ep ∨ P.d = 0 ∧ F = C.forms) (nd : (C.pays.map (·.1)).Nodup) (b) : RS (.block b) := by
  simp only [stepT, ← show σ.box.1 = a.B from I.box]
  split
  swap; exact .of (.pure rfl) ⟨congrArg Prod.fst (if_neg ‹_›), by erw [answer, if_neg ‹_›]; exact I.tock⟩
  rename_i hc
  have n6 : (b.map (·.sg)).Nodup := (of_decide_eq_true hc).2.1
  refine (DenS.needAll (fun y => (h.plans.lookup y.u).all fun e => EV (tm (rid e (P.ix y.r) y.f .chg)) ∉ vals b) fun y _ => by
    unfold hidT; cases h.plans.lookup y.u; exacts [.pure rfl, (Den.memW _ _).bind (.pure (by simp))]).bind fun _ hd => ?_
  have le' := fun u (m : u ∈ ((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)) => lands_eq I n6 (fun y m o0 o e c => by
    simpa [show _ = _ from c] using hd y (List.mem_filter.2 ⟨m, decide_eq_true ⟨hep.resolve_right fun g => o (by rw [form_eq g.1, g.2]; exact o0), o⟩⟩)) (List.mem_filter.1 ((List.mem_insertionSort _).1 m)).1
  refine (DenS.each (Q := fun x _ => ∀ p e, C.pays.lookup x.1 = some p → h.pend.lookup x.1 = some e → ∀ j ∈ shut (p s),
    σ.box.2.lookup ((e.ev ω).cell (Ho ω) j).1 = some ((e.ev ω).cell (Ho ω) j).2) _ fun x m => ?_).bind fun _ so => ?_
  · obtain ⟨-, r, mr, e, -⟩ := mem_lands m
    cases mp : C.pays.lookup x.1; exact .inl fun _ => rfl
    rw [← e] at mp ⊢
    obtain ⟨k, -, e, c, pl⟩ := I.live _ _ mp
    exact .got rfl ((den_sole I mr k c pl).imp fun _ g _ _ a b => by cases a; cases c.symm.trans b; exact g)
  obtain ⟨ε, hε⟩ : ∃ ε : Note T → Nat, ∀ N, ε N = born (C.L ++ [b]) (hn (Ho ω) .cm (N.map EV)) := ⟨_, fun _ => rfl⟩
  refine .den (Den.each (date ε) _ fun y _ => (Den.each _ _ fun _ _ => .memW _ _).bind (.pure (by
    simp only [date, hε, born, List.findIdx_map, List.drop_zero, Nat.zero_add]; rfl))) ?_
  have id' : ∀ N : Note T, EV (hn .h .cm N) = hn (Ho ω) .cm (N.map EV) := fun _ => rfl
  rw [made_date]
  refine (den_enter _).bind ?_
  rintro _ ⟨rfl, o⟩
  have hf : List.Forall₂ (fun y z => NR P ω (C.K s) (C.L ++ [b]) (C.landed ++ (lands P C a b).map (·.1)) (C.t + 1) y z ∧
      ¬ Old C.t C.landed y.1)
      ((lands P C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT ε (epo P a b) (C.K s) h x.1 x.2 (p s))
      ((lands P C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p =>
        (p s).made (C.K s) x.1 x.2 (C.L.length + 1)) := f2_flat _ fun x m => f2_flat _ fun p mp => by
    obtain ⟨nl, r, mr, r1, r2, hb⟩ := mem_lands m
    obtain ⟨k, -, e, c, pl⟩ := I.live _ _ (Option.mem_toList.1 mp)
    obtain ⟨v, -, e3, -⟩ := (I.pend _ _ k).2.2 _ c
    obtain ⟨-, e2, ℓ, c', d', -⟩ := I.a1 r mr
    rw [r1] at c'; cases c.symm.trans c'
    rw [d'] at hb
    obtain ⟨Z, z, -, d1, -, d2, -⟩ := of_decide_eq_true hb
    have on : ∀ {N : Note T}, hn (Ho ω) .cm (N.map EV) ∈ _ :: (bodyR ω (e.ev ω) r.1 ℓ).pairs.flatMap (fun p => [p.1, p.2]) →
        ε N ≤ C.L.length + 1 ∧ ε N ≤ (C.L ++ [b]).length := fun {N} m => by
      have : ε N ≤ (C.L ++ [b]).length := by
        rw [hε, born]
        exact List.findIdx_lt_length.2 ⟨b, by simp, decide_eq_true (vals_flat b ▸
          List.mem_flatMap.2 ⟨Z, z, vals_srt d1 d2 (List.mem_append_left _ m)⟩)⟩
      exact ⟨by simpa using this, this⟩
    have ol : x.1 ∈ C.landed ++ (lands P C a b).map (·.1) := List.mem_append_right _ (List.mem_map_of_mem m)
    simp only [madeT, date, pl, Option.toList_some, List.flatMap_singleton, Side.made,
      ← zi_aux (fun o : Nat × Bool × (Ad ⊕ Nat) × Nat => o.2.1), List.filterMap_eq_flatMap_toList]
    refine .cons ⟨⟨rfl, rfl, by simp only [change, TE.live, e3, Side.rest]; omega, ⟨(Nat.sub_le ..).trans v.le.1,
      v.q.1 ▸ rfl, on (by rw [← r2.1, ← r2.2]; exact .head _), (hε _).symm, id' _⟩, Nat.zero_le _, ol⟩, nl⟩ (f2_flat _ fun o i => ?_)
    have g := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 i).1
    obtain ⟨ov, rs⟩ := v.out g
    cases l : (C.K s).adr.lookup o.1.2.2.1; exact .nil
    refine .cons ⟨⟨rfl, rfl, ov, ⟨ov.trans_le (v.le.2 _ (List.mem_of_getElem? g)),
      congrArg Prod.fst (Option.some.inj (rs.symm.trans (I.adr _ _ l))), on (.tail _ ?_), (hε _).symm, id' _⟩, idx_le l, ol⟩, nl⟩ .nil
    obtain ⟨q, lt, f⟩ := List.mem_iff_getElem.1 ((perm_perm (e.live ω).c).symm.subset (List.mem_range.2
      (show (e.ev ω).ins.length + o.2 < _ by
        have := (List.getElem?_eq_some_iff.1 g).1; simp [live_len, Ent.n, TE.ev, TE.ev0, ← v.outs.length_eq, this])))
    rw [← getD_lt (d := 0)] at f
    refine List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (a := q) (List.mem_range.2 (by simpa [perm_len, live_len] using lt)), ?_⟩
    simp only [Ent.word, Ent.tg, show (e.ev ω).act q = _ from f, List.getElem?_eq_none (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, ← out_ev]
    exact .head _
  have gd : ∀ y ∈ (lands P C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT ε (epo P a b) (C.K s) h x.1 x.2 (p s),
      ((∃ k, Good P ω (C.L ++ [b]) y.2 k) ∧ y.2.k ≤ (adrs (C.K s) y.2.a).length) ∧ ¬ Old C.t C.landed y.1 := fun y m => by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, -, g⟩ := (f2_get hf).1 m; exact ⟨⟨⟨_, g.1.2.2.2.1⟩, g.1.2.2.2.2.1⟩, g.2⟩
  have J := fun σ' => I.grow (σ := σ') (List.prefix_append ..) (List.subset_append_left _ _) (hf.imp fun _ _ => And.left) fun _ => .inl
  have pw := (made_nd (ε := ε) (η := epo P a b) (s := s) (h := h) (K := C.K s) (ps := C.pays) (l := lands P C a b) (by
    rw [List.Nodup, List.pairwise_map, lands, List.pairwise_filterMap]
    refine ((List.perm_insertionSort _ _).nodup_iff.2 (nd.filter _)).imp fun c x m y m' => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m'; exact c)).imp_of_mem
    (S := fun y x => Oth ω x y ∧ Kept ω (C.K s) y)
    fun m m' c => ⟨(o _ m' _ (List.mem_append_right _ m)).resolve_left c.symm, (gd _ m).1.2, (gd _ m).1.1.choose_spec.id⟩
  refine .of (.pure rfl) ?_
  replace hc : (SC).valid b ω C.L σ.box = true := hc
  simp only [Done, answer, if_pos hc]
  generalize hl : List.filterMap (fun u => σ.ups.find? _) _ = l
  have le : l.map (fun x => (x.1.u, x.1.f)) = lands P C a b := by
    rw [← hl, List.map_filterMap]; exact List.filterMap_congr fun u m => by
      have := congrArg (Option.map fun x => (x.1, x.2.1)) (le' u m)
      rw [Option.map_map, Option.map_map] at this; exact this
  have lp : ∀ x ∈ l, epo P a b x.1.u = P.ix x.1.r := fun x m => by
    obtain ⟨u, mu, e⟩ := List.mem_filterMap.1 (hl ▸ m)
    obtain ⟨z, c, d⟩ := Option.map_eq_some_iff.1 ((le' u mu).symm.trans (congrArg _ e))
    simp only [Prod.mk.injEq] at d; rw [← d.1, epo, c]; exact d.2.2
  have lm : l ⊆ σ.ups := fun x m => by
    obtain ⟨u, -, e⟩ := List.mem_filterMap.1 (hl ▸ m); exact List.mem_of_find?_eq_some e
  refine ⟨congrArg _ le, ?_⟩
  refine (J _ ?_).tock
  have so := fun x (m : x ∈ l) => ((f2_get so).1 (List.mem_iff_getElem?.1 (le ▸ List.mem_map_of_mem m)).choose_spec).choose_spec.2
  have hb : ∀ x ∈ l, x.2.up.1.sg ∈ (C.L ++ [b]).flatten.map (·.sg) := fun x m => by
    obtain ⟨u, -, e⟩ := List.mem_filterMap.1 (hl ▸ m)
    have e := List.find?_some e
    obtain ⟨Z, z, e, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 e).2
    exact List.mem_map.2 ⟨Z, by simp [z], e⟩
  rw [← le, List.flatMap_map] at o gd pw ⊢
  refine fold_st (St := St ω (view σ)) l h.notes σ
    (fun x m ns σ' st c1 c2 => ?_) ⟨_, rfl, I.took⟩ (fun x m y m' => ⟨(o x m y (List.mem_append_left _ m')).resolve_left
      fun e => (gd x m).2 (e ▸ (I.old m').2), (I.old m').1⟩) pw
  have gd := fun y i => (gd y (List.mem_flatMap.2 ⟨x, m, i⟩)).1
  simp only [land]
  cases mp : C.pays.lookup x.1.u with
  | none => simpa using st
  | some p =>
  obtain ⟨k, -, e, c, pl⟩ := I.live _ _ mp
  have v := ((I.pend _ _ k).2.2 _ c).1
  obtain ⟨-, e2, c', d'⟩ := I.u1 x (lm m)
  cases c.symm.trans c'
  simp only [mp, madeT, date, pl, Option.toList_some, List.flatMap_singleton, List.filterMap_eq_flatMap_toList,
    List.pairwise_cons, List.forall_mem_cons, Option.elim] at c1 c2 gd ⊢
  have kp := (I.take (C := { C with L := C.L ++ [b] }) (x := .inl (_, 0)) st gd.1.2 gd.1.1.choose_spec c1.1 rfl rfl).2
  have hb := hb x m; rw [d'] at hb
  have rs : x.2.rest = (adv ω (p s).w 0, .inl ((change .h (.h .fr [zT e.t]) (e.live ω).tx (epo P a b x.1.u) (tm (.pk e.a 0), e.w - x.1.f)).map EV, 0)) := by
    rw [d', ← v.q.1, lp x m]; rfl
  rw [rs, show x.2.plc = _ from congrArg Made.plc d', made, zip_ops v, List.filter_map, List.foldl_map,
    List.append_cons ns _ (List.flatMap _ _)]
  refine fold_st (St := St ω (view σ)) _ _ _ (fun o i ns σ' st c3 _ => ?_) kp
    (fun z i => List.forall_mem_append.2 ⟨c1.2 z i, List.forall_mem_singleton.2 (c2.1 z i)⟩) c2.2
  have gd := fun y j => gd.2 y (List.mem_flatMap.2 ⟨o, i, j⟩)
  cases l : (C.K s).adr.lookup o.1.2.2.1
  · simpa using st
  have rs : σ'.res o.1.2.2.1 = _ := (congrArg (fun W : View U => resA W.adr o.1.2.2.1) st.choose_spec.1).trans (I.adr _ _ l)
  simp only [l, rs, Option.getD_some, Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.bind_some,
    ← out_ev] at gd c3 ⊢
  refine (I.take (C := { C with L := C.L ++ [b] }) (y := (_, ⟨_, _, _, _, _, _⟩)) (x := .inr (_, _)) st gd.2 gd.1.choose_spec c3 ?_
    (decide_eq_true hb)).2
  obtain ⟨g, sl⟩ := List.mem_filter.1 i
  replace g := List.mem_zipIdx_iff_getElem?.1 g
  have lt := (List.getElem?_eq_some_iff.1 g).1
  have mr := List.mem_range.2 (lt.trans_le v.eks.2)
  have tl := so x m p e mp c o.2 (List.mem_filter.2 ⟨mr, by rw [g]; exact sl⟩)
  have tx : txid (Ho ω) (made (U := U) P (Ho ω) (e.ev ω) x.1.r x.1.f).up.1.sg = (e.ev ω).t := by
    show _ = txid (Ho ω) _; rw [← map_getD (perm _), perm_len, List.map_map, show (e.ev0 ω).c.length = _ from live_len e]; rfl
  simp only [note, Sum.elim_inr, made, body] at tx ⊢
  rw [tx]
  rw [List.getElem?_idxOf (l := (e.ev ω).cells (Ho ω)) ((List.mem_insertionSort _).2 (List.mem_map_of_mem (List.mem_map_of_mem (v.q.2.2.2 ▸ mr : o.2 ∈
    List.range e.memo.length)))), Option.bind_some, show (view σ).box.2.lookup _ = _ from tl, cell_ev, if_pos (v.outs.length_eq ▸ lt)]
  exact if_pos (congrArg Prod.snd (Option.some.inj ((v.out g).2.symm.trans (I.adr _ _ l))))
theorem rsteps (hE : 0 < P.E) (I : RC P ω s F C h a (view σ)) (hep : Dial.ep ∨ P.d = 0 ∧ F = C.forms) (nd : (C.pays.map (·.1)).Nodup) {q}
    (al : C.allows P.E P.M (X P) q) : RS q := by
  cases q with
  | seen => exact rstep_seen I al
  | unseen => exact rstep_unseen I al
  | build => exact rstep_build hE I al
  | block b => exact rstep_block I hep nd b
  | _ =>
    simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at al
    first | exact rstep_hear I (al.2 s).choose_spec _ | exact rstep_give I (al.2 s).choose_spec
theorem after_nd (nd : (C.pays.map (·.1)).Nodup) (q r) : ((C.after P.E q r).pays.map (·.1)).Nodup := by
  have : ((C.pays ++ C.news q).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nd, news_nodup C q, fun x m y m' e => ?_⟩
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m'
    exact look_none.1 (mem_news mz).2.1 (e ▸ m)
  simp only [Pub.after, Pub.book]; split <;> assumption
theorem den_dec (I : RC P ω s F C h a (view σ)) (k c) : DenS ω t (decT s t C h a k c) fun g => rd k g = rd k (σ.box.2.lookup c) := by
  unfold decT; split
  swap; exact .of (.pure rfl) (congrArg _ (I.ti.t1 c ‹_›).symm)
  obtain ⟨z, mz, l, ce, tl⟩ := I.ti.t3 c ‹_›
  refine .bind (.needAll _ fun x _ => Den.bind (.eqT _ _) (.bind (.each _ _ fun _ _ => .eqT _ _) (.bind (.memW _ _)
    (.bind (.each (fun y : Hd × NT U => decide (EV y.2.N.pk = EV (x.2.1.mint x.2.1.tx x.2.2).pk) && decide (EV y.2.N.rcm = EV (x.2.1.mint x.2.1.tx x.2.2).rcm) &&
      decide (EV (hn .h .cm y.2.N) = EV (hn .h .cm (x.2.1.mint x.2.1.tx x.2.2))))
      _ fun _ _ => .bind (.eqT _ _) (.bind (.eqT _ _) (.bind (.eqT _ _) (.pure rfl)))) (.pure rfl))))) fun _ g1 =>
    .bind (.needAll _ fun x _ => Den.bind (.eqT _ _) (.bind (a := ((C.pays.lookup x.1).bind fun p => (p s).outs[x.2.2]?.bind fun o =>
      ((C.K s).adr.lookup o.2.2.1).map (o.2.2.1, ·)).elim true fun y => decide ((adv ω y.2 ((adrs (C.K s) y.2).idxOf y.1 + 1)).2 = k))
      (by cases Option.bind _ _; exacts [.pure rfl, .eqT _ _]) (.pure rfl))) fun _ g2 => .of (.pure rfl) ?_
  obtain ⟨c1, rfl⟩ := Prod.mk.inj ((cell_ev ..).symm.trans ce)
  have g := g1 z mz; have g' := g2 z mz
  rw [c1, decide_eq_true (show c = EV (.w c) from rfl), Bool.not_true, Bool.false_or] at g g'
  rw [show σ.box.2.lookup c = _ from tl]
  cases o : a.ot.lookup c <;> rw [o] at g g'
  swap
  · simp only [Option.elim, Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp, id] at g
    refine congrArg (fun l => rd k (some l)) (Eq.symm ?_)
    rw [if_pos g.1.1]
    exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_iff_zip.2 ⟨g.1.2.symm, fun m => g.2 _ m⟩)
  split; swap; rfl
  rw [decide_eq_false (Nat.not_le.2 ‹_›)] at g'
  simp only [ents, List.mem_flatMap, List.mem_map, Option.mem_toList] at mz
  obtain ⟨r, -, e, b, i, -, rfl⟩ := mz
  cases q : Option.bind _ _ <;> rw [q] at g'; cases g'
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at q
  obtain ⟨p, mp, o', go, w, l, rfl⟩ := q
  obtain ⟨f, -, e0, d, pl⟩ := I.live _ _ mp; cases b.symm.trans pl
  have := congrArg Prod.snd (Option.some.inj ((((I.pend _ _ f).2.2 _ d).1.out go).2.symm.trans (I.adr _ _ l)))
  rw [rd, rd, Option.filter_some, if_neg]; rfl
  exact fun e => by simpa [← this, ← Option.some.inj (of_decide_eq_true e), TE.ek, TE.live] using g'
theorem after_F (hep : Dial.ep ∨ P.d = 0 ∧ F = C.forms) (q r) : Dial.ep ∨ P.d = 0 ∧ nextF P F C q r = (C.after P.E q r).forms :=
  hep.imp_right fun ⟨a, b⟩ => ⟨a, by subst b; cases q <;> cases r <;> simp only [nextF, shown, form_eq a] <;> first | rfl | (cases ‹PrivacyGame.Kind› <;> rfl)⟩
theorem den_call (L B T c) (n : ∀ d x, c ≠ .dec d x) :
    ∃ r, Den ω (callT P L B c) r ∧ (SC).call c ω L (B, T) = (r.1, r.1.2, T ++ r.2) := by
  cases c with
  | dec => exact absurd rfl (n _ _)
  | ask c => exact ⟨_, fun _ => rfl, rfl⟩
  | step x D => exact ⟨_, (Den.each (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (·.val (Ho ω)) D fun _ _ _ => rfl).bind
      (.pure rfl), rfl⟩
theorem real_game (hE : 0 < P.E) (A : Adv G) : ∀ {F C h a σ}, RC P ω s F C h a (view σ) → (Dial.ep ∨ P.d = 0 ∧ F = C.forms) → (C.pays.map (·.1)).Nodup →
    (gameT P s t A F C h a).run ω = game P.E P.M SC (X P) ω s A C σ ∨ (gameT P s t A F C h a).run ω = t := by
  induction A with
  | out b => exact fun _ _ _ => .inl rfl
  | call c k ih =>
    intro F C h a σ I hep nd
    by_cases n : ∀ d x, c ≠ .dec d x
    swap
    · simp only [not_forall, not_not] at n
      obtain ⟨d, x, rfl⟩ := n
      rw [gameT, Play.run]
      rcases den_dec (t := t) I _ x with d | ⟨_, e, d⟩
      · exact .inr (d _)
      rw [d, e, game, ← show σ.box.1 = a.B from I.box]; exact ih _ I hep nd
    obtain ⟨r, d, e⟩ := den_call (P := P) (ω := ω) (U := U) C.L a.B σ.box.2 c n
    rw [gameT, d, game, show σ.box = (a.B, σ.box.2) from Prod.ext I.box rfl, e]; swap; exact n
    have l := fun c => look_map some c r.2
    exact ih _ ⟨I.wal, I.w1, I.w2, rfl, took_app I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, I.u2, I.u3,
      I.a1, I.a2, I.gvn, I.q, I.ow, I.ti.app rfl (fun _ => id) (fun c _ => by erw [l]; cases r.2.lookup c <;> rfl)
      (fun c g => by erw [l] at g; simp at g) (fun _ => .inl) I.ti.me⟩ hep nd
  | query q k ih =>
    intro F C h a σ I hep nd
    simp only [gameT, game]
    split
    swap; · cases q <;> exact ih _ (C := { C with t := C.t + 1 }) I.tock hep nd
    rcases rsteps (t := t) hE I hep nd ‹_› with g | ⟨r, ⟨e, J⟩, d⟩
    · exact .inr (g _)
    · rw [d, e]; exact ih _ J (after_F hep _ _) (after_nd nd _ _)
theorem real_play (hE : 0 < P.E) (hep : Dial.ep ∨ P.d = 0) (A : Adv G) :
    (playT P s t A).run ω = play P.E P.M (scheme P) (X P) ω s A ∨ (playT P s t A).run ω = t :=
  real_game hE A (F := []) (C := .init) (h := ⟨[], [], []⟩) ⟨fun _ => ⟨rfl, rfl⟩, nofun, fun _ _ => ⟨rfl, fun _ => rfl⟩, rfl, rfl,
    .nil, nofun, fun _ _ => rfl, fun _ => List.nodup_singleton _, nofun, nofun, fun _ _ => rfl, nofun, nofun, nofun, nofun,
    nofun, nofun, ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, nofun⟩, nofun, fun _ _ => rfl, nofun, nofun, nofun⟩ (hep.imp_right (⟨·, rfl⟩)) .nil
end PrivacyGame.PrimeInBand
