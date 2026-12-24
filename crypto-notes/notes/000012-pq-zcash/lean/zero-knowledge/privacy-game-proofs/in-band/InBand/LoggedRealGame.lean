import InBand.LoggedRealBuild
/-! Give, Block and the whole game -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E : Nat} {P : Par} {ω : K Tag Nat → Nat} {s t : Bool} {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)} {a : Aux}
  {L : Led} {ld : List Nat} {τ : Nat}
local notation "EV" => Tm.ev ω
local notation "SC" => scheme (U := U) P
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {V : View U}
local notation "RI" => RInv E P ω s
local notation "RS" q:max => DenS ω t (stepT P E s t C h a q) (Done E P ω s C σ q)
local notation "G" => sig U
variable (ω) in
abbrev Oth (x y : Hd × NT U) : Prop := ¬ (x.2.a = y.2.a ∧ x.2.x.k = y.2.x.k ∧ EV x.2.x.c = EV y.2.x.c)
theorem den_enter (new) : DenS ω t (enter t h new) fun h' => h' = { h with notes := h.notes ++ new } ∧
    ∀ x ∈ new, ∀ y ∈ h.notes ++ new, x.1 = y.1 ∨ Oth ω x y := by
  refine (DenS.needAll (fun x : (Hd × NT U) × (Hd × NT U) => decide (x.1.1 = x.2.1 ∨ Oth ω x.1 x.2)) fun x _ => ?_).bind
    fun _ b => .of (.pure rfl) ⟨rfl, fun x m y m' => of_decide_eq_true (b (x, y) (List.mem_product.2 ⟨m, m'⟩))⟩
  refine (Den.eqT _ _).bind (.pure ?_)
  rw [Bool.eq_iff_iff]; simp; tauto
theorem idx_lt {c} : L.findIdx (c ∈ leaves ·) < L.length ↔ c ∈ L.flatMap leaves := by
  rw [List.findIdx_lt_length]; simp only [List.mem_flatMap, decide_eq_true_eq]
theorem good_new {b w k B z c} {x : Note T} (v : x.v ≤ P.M) (pk : EV x.pk = pkv ω w k) (l : k ≤ (adrs K w).length)
    (i : EV (cmT x) ∈ leaves b) (o : EV (cmT x) ∉ L.flatMap leaves)
    (d : noteAt (Ho ω) (L ++ [b]) B k (adv ω w k, z.map EV) = some (x.map EV)) :
    Good P ω K (L ++ [b]) B (mkNT w k x z c) (L.length + 1) :=
  ⟨v, pk, rfl, rfl, by rw [List.findIdx_append, if_neg (by exact mt idx_lt.1 o)]; simp [List.findIdx_cons, mkNT, i], by simp, l, d⟩
theorem Good.app {b B} {x : NT U} {k} (g : Good P ω K L B x k) : Good P ω K (L ++ [b]) B x k :=
  ⟨g.v, g.pk, g.rcm, g.c, by rw [List.findIdx_append, if_pos (by have := g.le; have := g.bn; omega), g.bn],
    by have := g.le; simp; omega, g.k, B.append_nil ▸ noteAt_app [b] [] g.nt⟩
theorem RInv.take (I : RI K ps fs L ld τ h a V) {ns} {y : Hd × NT U} {b} (e : view σ = { V with took := ns.map (tk ω) })
    (g : Good P ω K C.L V.box.2 y.2 b) (o : ∀ z ∈ ns, Oth ω y z ∧ ∃ b, Good P ω K C.L V.box.2 z.2 b) :
    (σ.take SC ω C y.1 y.2.a (adv ω y.2.a y.2.x.k, y.2.o.map EV)).1 = some (y.2.N.v, b) ∧
    view (σ.take SC ω C y.1 y.2.a (adv ω y.2.a y.2.x.k, y.2.o.map EV)).2 = { V with took := (ns ++ [y]).map (tk ω) } := by
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [y.2.a])
    (m := (SC).take (adv ω y.2.a y.2.x.k, y.2.o.map EV)) (x := some (y.2.N.v, b)) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, e, I.idx g.k, I.wal, ← cm_ev, ← g.c, g.bn,
        show σ.box = V.box from congrArg View.box e, g.nt]
      rw [if_pos]; rfl
      refine ⟨g.k, g.pk, g.v, idx_lt.1 (by have := g.le; have := g.bn; omega), List.forall_mem_map.2 fun z m c N u c' => ?_⟩
      obtain ⟨m, d⟩ := List.mem_filter.1 m
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      replace d : z.2.a = y.2.a := of_decide_eq_true d
      obtain ⟨o, _, f⟩ := o z mz
      have k : y.2.x.k = z.2.x.k := by rw [← I.idx g.k, ← show adv ω z.2.a z.2.x.k = _ from c, ← d, I.idx f.k]
      cases f.nt.symm.trans (k ▸ u)
      exact o ⟨d.symm, k, c'.symm.trans f.c.symm⟩)
  refine ⟨e1, ?_⟩
  rw [show σ.box = (view σ).box from rfl, e] at e2
  simp only [Priv.take, e1, show σ.took = _ from congrArg View.took e, List.map_append]
  exact congrArg (fun W : View U => ({ W with took := ns.map (tk ω) ++ [tk ω y] } : View U)) e2
theorem RInv.grow (I : RI K ps fs L ld τ h a V) {K' : Book G} {L' ld' gv' new nb} (ha : K'.adr = K.adr) (hp : K'.pays = K.pays)
    (hv : K'.vers = K.vers) (hn : K'.notes = K.notes ++ nb) (hl : ∀ (x : NT U) b, Good P ω K L V.box.2 x b → Good P ω K L' V.box.2 x b)
    (ho : ld ⊆ ld') (hf : List.Forall₂ (NR P ω K L' V.box.2 ld' (τ + 1)) new nb)
    (hg : ∀ y ∈ gv', y ∈ a.gv ∨ ∃ z ∈ new, K.adr.lookup (.inl y.2.1) = some z.2.a ∧ EV z.2.N.pk = y.2.1.1 ∧ EV z.2.x.c = y.2.2) :
    RI K' ps fs L' ld' (τ + 1) { h with notes := h.notes ++ new } { a with gv := gv' }
      { V with took := (h.notes ++ new).map (tk ω) } := by
  refine RInv.tick (K := { K with notes := K.notes ++ nb }) ?_ ha hn hp hv le_rfl
  refine ⟨I.wal, I.box, rfl, (List.rel_append (I.nts.imp fun _ _ ⟨a, b, c, d, f⟩ =>
    ⟨a, b, c, hl _ _ d, f.mono (Nat.le_succ _) ho⟩) hf).imp fun _ _ ⟨a, b, c, d, f⟩ =>
      ⟨a, b, c, ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩, f⟩, I.adr, I.adr0, I.nd,
    fun u p b => ?_, I.pend0, I.live, I.live0, I.u1,
    fun y m => (I.u2 y m).imp_left Nat.lt_succ_of_lt, I.u3, I.a1, fun y m => ?_⟩
  · obtain ⟨d, e1, e2, e3⟩ := I.pend u p b
    refine ⟨fun x m => ?_, (planned_app (K := K) rfl d).trans e1, e2, fun e c => let ⟨e3, e4, e5, e6⟩ := e3 e c
      ⟨e3, e4.imp fun _ _ ⟨z, f, g⟩ => ⟨z, look_app f, g⟩, by rw [rest_app (K := K) rfl d]; exact e5, e6⟩⟩
    obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (d x m); simp only [look_app g]; rfl
  · exact (hg y m).elim (fun m => let ⟨w, b, c⟩ := I.gvn y m; ⟨w, List.mem_append_left _ b, c⟩)
      fun ⟨w, b, c⟩ => ⟨w, List.mem_append_right _ b, c⟩
theorem RInv.old (I : RI K ps fs L ld τ h a V) {y} (m : y ∈ h.notes) : (∃ b, Good P ω K L V.box.2 y.2 b) ∧ Old τ ld y.1 := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨z, -, g⟩ := (f2_get I.nts).1 m; exact ⟨⟨_, g.2.2.2.1⟩, g.2.2.2.2⟩
theorem RInv.cell (I : RI K ps fs L ld τ h a V) (uq : Uniq a) {r e q c} (m : r ∈ a.ups) (d : h.pend.lookup r.1.u = some e)
    (g : r.2.pts[q]? = some c) (o : (a.tab.lookup c).join = none) : V.box.2.lookup c = some ((e.real ω).cell (Ho ω) q) := by
  obtain ⟨l, f⟩ := Option.ne_none_iff_exists'.1 (I.box.2.t3 r m c (List.mem_of_getElem? g))
  obtain ⟨r', m', b⟩ := (I.box.2.t2 c l f).resolve_left fun b => by rw [b] at o; cases o
  obtain ⟨q', b⟩ := List.mem_iff_getElem?.1 b
  obtain ⟨u, rfl⟩ : r.1.u = r'.1.u ∧ q = q' := uq r m r' m' _ (mem_zi g) (c, q') (mem_zi (by
    rw [(I.a1 r' m').2.1, pts_eq, List.getElem?_map, b]; rfl)) rfl
  simp only [Logged.mk, ← u, d, made, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range] at b
  obtain ⟨_, ⟨_, rfl⟩, ⟨⟩⟩ := b; exact f
section
variable (I : RC E P ω s C h a (view σ)) {v : Ad} {x : Opn Nat} {w : Fin U} (wh : (C.K s).adr.lookup (.inl v) = some w)
include I wh
theorem take_none (g : ∀ y ∈ cellAt C.L x, ∀ l ∈ σ.box.2.lookup y.2, ∀ N ∈ trial (Ho ω) v x y.1 l, N.v ≤ P.M →
    ∃ z ∈ h.notes, z.2.a = w ∧ EV z.2.N.pk = v.1 ∧ EV z.2.x.c = (N.tri (Ho ω)).cm (Ho ω)) :
    Done E P ω s C σ (.give v x) (.fail, h, a) := by
  have pk : v = adv ω w _ := Option.some.inj (I.adr _ _ wh)
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [w])
    (m := (SC).take (v, x)) (x := none) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, (congrArg _ pk).trans (I.idx (idx_le wh))]
      refine congrArg (·, _) (Option.bind_eq_none_iff.2 fun N e => if_neg fun ⟨_, _, c2, _, c4⟩ => ?_)
      obtain ⟨y, e, e'⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨l, e', e''⟩ := Option.bind_eq_some_iff.1 e'
      obtain ⟨z, m, rfl, b, c⟩ := g y e l e' N e'' c2
      obtain ⟨_, f⟩ := (I.old m).1
      have k := List.inj_on_of_nodup_map (I.nd _) (List.mem_range.2 (Nat.lt_succ_of_le f.k))
        (List.mem_range.2 (Nat.lt_succ_of_le (idx_le wh))) (f.pk.symm.trans (b.trans (congrArg Ad.pk pk)))
      exact c4 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨I.took ▸ List.mem_map_of_mem m, decide_eq_true rfl⟩))
        ((congrArg _ k).trans pk.symm) (z.2.N.map EV) (by rw [← k]; exact f.nt) (f.c.symm.trans c))
  refine ⟨by simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1], ?_⟩
  have : view (answer E SC ω s C σ (.give v x)).2 = view σ := by
    refine Eq.trans ?_ e2; simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1, id]; simp [view, Priv.run]
  rw [this]; exact I.tock
theorem den_try {y l} (hy : cellAt C.L x = some y) (hl : σ.box.2.lookup y.2 = some l) :
    DenS ω t (tryT P s t C h a v x y.1 l) (Done E P ω s C σ (.give v x)) := by
  have pk : v = adv ω w _ := Option.some.inj (I.adr _ _ wh)
  simp only [tryT, wh]
  refine .den (x := ω (.call .pad _)) (fun _ => rfl) (.den (x := ω (.call .own _)) (fun _ => rfl)
    (.den (x := ω (.call .cm _)) (fun _ => rfl) ?_))
  generalize hc : ω (.call .cm _) = c
  split <;> rename_i d
  · refine (den_enter _).bind ?_
    rintro _ ⟨rfl, o⟩
    have xe : (x.map .w).map EV = x := by obtain ⟨_, _, _ | _⟩ := x <;> simp only [Opn.map, ev_w] <;> rfl
    have g : Good P ω (C.K s) C.L σ.box.2 ⟨w, ⟨(adrs (C.K s) w).idxOf (.inl v) + 1, .w (l.getD 0 0), .w c⟩,
        ⟨.w v.1, l.getD 2 0, .w (ω (.call .pad ((x.q + 1) :: x.id))), .w (l.getD 0 0)⟩, x.map .w, .w 0⟩
        (C.L.findIdx (c ∈ leaves ·) + 1) := ⟨d.2.1, congrArg Ad.pk pk, rfl, hc.symm, rfl, idx_lt.2 ?_, idx_le wh, by
      rw [← pk, xe, noteAt, if_neg nofun, hy, Option.bind_some, hl]; subst hc; exact if_pos d.1⟩
    swap
    · obtain ⟨Y, y1, y2⟩ := Option.bind_eq_some_iff.1 hy
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 y2
      obtain ⟨b, y2, y3⟩ := List.mem_flatten.1 (List.mem_of_find?_eq_some y1)
      exact List.mem_flatMap.2 ⟨b, y2, List.mem_flatMap.2 ⟨Y, y3, .tail _ (List.mem_of_getElem? d.1.2.2)⟩⟩
    have e := I.take (σ := σ) (y := (.given C.t, _)) (by rw [← I.took]) g fun z m =>
      ⟨(o _ (.head _) z (List.mem_append_left _ m)).resolve_left fun e => Nat.lt_irrefl _
        (show Old C.t C.landed (.given _) from (show Hd.given C.t = z.1 from e) ▸ (I.old m).2), (I.old m).1⟩
    simp only [← pk, xe] at e
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map]; erw [e.1], ?_⟩
    simp only [answer, wh, Option.elim, Prod.map, id]
    erw [e.2]
    exact I.grow (by rfl) (by rfl) (by rfl) (by rfl) (fun _ _ => id) (fun _ => id) (by
        rw [wh]; exact .cons ⟨rfl, rfl, rfl, g, Nat.lt_succ_self _⟩ .nil)
      fun y m => (List.mem_append.1 m).imp_right fun m => by
        cases List.mem_singleton.1 m; exact ⟨_, .head _, wh, rfl, rfl⟩
  · refine .of (.pure rfl) (take_none I wh fun _ e _ e' N f0 c2 => ?_)
    cases hy.symm.trans e; cases hl.symm.trans e'
    obtain ⟨f, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 f0
    obtain ⟨y, m, q⟩ := List.mem_map.1 (not_not.1 fun n => d ⟨hc ▸ f, c2, n⟩)
    obtain ⟨z, mz, d, f, g⟩ := I.gvn y m
    rw [q] at d f g; exact ⟨z, mz, Option.some.inj (d.symm.trans wh), f, g.trans hc.symm⟩
theorem rstep_give : RS (.give v x) := by
  simp only [stepT]
  cases hy : cellAt C.L x; exact .of (.pure rfl) (take_none I wh (hy ▸ nofun))
  rename_i y; simp only [Option.elim]
  cases hj : (a.tab.lookup y.2).join; swap; exact den_try I wh hy (I.box.2.t1 _ _ (Option.join_eq_some_iff.1 hj))
  cases hr : a.ups.find? (y.2 ∈ ·.2.pts)
  · refine .of (.pure rfl) (take_none I wh fun _ e l e' => ?_)
    cases hy.symm.trans e
    obtain ⟨r, m, b⟩ := (I.box.2.t2 _ l e').resolve_left fun b => by rw [b] at hj; cases hj
    exact absurd (decide_eq_true ((I.a1 r m).2.1 ▸ pts_eq ▸ List.mem_map_of_mem b)) (List.find?_eq_none.1 hr r m)
  rename_i r
  refine (DenS.need _).bind fun _ uq => ?_
  cases mp : C.pays.lookup r.1.u; exact .inl fun _ => by simp only [openT, mp]; rfl
  obtain ⟨k, sz, e, c, pl⟩ := I.live _ _ mp
  have sv := ((I.pend _ _ k).2.2.2 e c).1
  have hl := I.cell (of_decide_eq_true uq) (List.mem_of_find?_eq_some hr) c
    (List.getElem?_idxOf (of_decide_eq_true (List.find?_some hr :))) hj
  refine (den_open (y := r.1) mp pl sv sz.2).bind fun os po => ?_
  generalize r.2.pts.idxOf y.2 = q at *
  cases ho : os.find? (·.2.2.q = q) with
  | some o =>
    refine den_try I wh hy (hl.trans (congrArg _ ?_))
    have m := po.subset (List.mem_of_find?_eq_some ho); have eq := of_decide_eq_true (List.find?_some ho :)
    simp only [openR, made, zip_ops sv, List.mem_filterMap, List.mem_map, Option.map_eq_some_iff] at m
    obtain ⟨_, ⟨z, m, rfl⟩, b, g, rfl⟩ := m
    have m := List.mem_zipIdx_iff_getElem?.1 m
    subst eq
    have lt : z.2 < (e.real ω).co.length := by
      have := lt_of m; have := sv.lt; simp [Pl.real, Pl.can, Pl.ord, Pl.ent, Ent.map]; omega
    obtain ⟨b', r1, -, r3⟩ := sv.at (q := (perm (e.real ω).co).idxOf z.2) ((perm_idx lt).symm ▸ m)
    have := (out_name (u := 0) (List.mem_of_getElem? m)).2
    cases r : z.1.2.1; swap; cases g.symm.trans (this.1 r)
    obtain ⟨_, r4, r5⟩ := this.2 r; cases g.symm.trans r5; rw [r4] at r1; cases r1
    simp only [txtOf, Option.elim, Ent.cell, Ent.out, r3]; rfl
  | none =>
    refine DenS.bind (.got pl (.got wh (.den (x := ω (.call .pad _)) (fun _ => rfl) (.needAll (fun m => !decide (EV _ = m) ||
      (h.notes.map fun z => z.2.a = w && EV z.2.N.pk = v.1 && EV z.2.x.c = m).any id) fun m _ => Den.bind (.eqT _ _) (Den.bind
        (Den.each _ _ fun _ _ => Den.bind (.eqT _ _) (Den.bind (.eqT _ _) (.pure rfl))) (.pure rfl)))))) fun _ g =>
      .of (.pure rfl) (take_none I wh fun _ e _ e' N f0 _ => ?_)
    cases hy.symm.trans e; cases hl.symm.trans e'
    obtain ⟨f, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 f0
    have := g _ (Option.mem_toList.2 f.2.2)
    rw [decide_eq_true (by simp only [Ent.cell, Pl.real, outAt_map]; rfl)] at this
    simpa [and_assoc, -Prod.exists] using this
end
theorem den_dec (I : RC E P ω s C h a (view σ)) (d c) :
    DenS ω t (decT P s t C h a d c) (· = rd (Ho ω .rk [d]) (σ.box.2.lookup c)) := by
  unfold decT
  cases hj : (a.tab.lookup c).join; swap
  · exact .of (fun _ => rfl) (congrArg _ (I.box.2.t1 _ _ (Option.join_eq_some_iff.1 hj)).symm)
  cases hr : a.ups.find? (c ∈ ·.2.pts)
  · refine .of (.pure rfl) ?_
    cases e' : σ.box.2.lookup c; rfl
    obtain ⟨r, m, b⟩ := (I.box.2.t2 _ _ e').resolve_left fun b => by rw [b] at hj; cases hj
    exact absurd (decide_eq_true ((I.a1 r m).2.1 ▸ pts_eq ▸ List.mem_map_of_mem b)) (List.find?_eq_none.1 hr r m)
  rename_i r; simp only [Option.elim]
  refine (DenS.need _).bind fun _ uq => ?_
  cases mp : C.pays.lookup r.1.u; exact .inl fun _ => by simp only [openT, mp]; rfl
  rename_i p
  obtain ⟨k, sz, e, c', pl⟩ := I.live _ _ mp
  have sv := ((I.pend _ _ k).2.2.2 e c').1
  have hl := I.cell (of_decide_eq_true uq) (List.mem_of_find?_eq_some hr) c'
    (List.getElem?_idxOf (of_decide_eq_true (List.find?_some hr :))) hj
  refine (den_open (y := r.1) mp pl sv sz.2).bind fun os po => .den (x := Ho ω .rk [d]) (fun _ => rfl) ?_
  rw [show σ.box.2.lookup c = _ from hl]
  generalize r.2.pts.idxOf c = q at *
  cases ho : os.find? (·.2.2.q = q) with
  | some o =>
    refine .of (.pure rfl) (congrArg (fun l => rd _ (some l)) (Eq.symm ?_))
    have m := po.subset (List.mem_of_find?_eq_some ho); have eq := of_decide_eq_true (List.find?_some ho :)
    simp only [openR, made, zip_ops sv, List.mem_filterMap, List.mem_map, Option.map_eq_some_iff] at m
    obtain ⟨_, ⟨z, m, rfl⟩, b, g, rfl⟩ := m
    have m := List.mem_zipIdx_iff_getElem?.1 m
    subst eq
    have lt : z.2 < (e.real ω).co.length := by
      have := lt_of m; have := sv.lt; simp [Pl.real, Pl.can, Pl.ord, Pl.ent, Ent.map]; omega
    obtain ⟨b', r1, -, r3⟩ := sv.at (q := (perm (e.real ω).co).idxOf z.2) ((perm_idx lt).symm ▸ m)
    have := (out_name (u := 0) (List.mem_of_getElem? m)).2
    cases r : z.1.2.1; swap; cases g.symm.trans (this.1 r)
    obtain ⟨_, r4, r5⟩ := this.2 r; cases g.symm.trans r5; rw [r4] at r1; cases r1
    simp only [txtOf, Option.elim, Ent.cell, Ent.out, r3]; rfl
  | none =>
    refine DenS.bind (Q := fun _ => ((e.real ω).outAt q).ek = Ho ω .rk [d] → Ho ω .rk [d] = 0) (.got pl (.got mp ?_)) fun _ g =>
      .of (.pure rfl) (by
        rw [rd, Option.filter_some, if_neg fun c => (of_decide_eq_true c).2 (g (Option.some.inj (of_decide_eq_true c).1))]; rfl)
    cases o : (p s).outs[(perm (e.real ω).co).getD q 0]? <;> erw [o]
    · refine .of (.pure rfl) fun c => c.symm.trans ?_
      rw [Ent.outAt, List.getElem?_eq_none (by
        have := List.getElem?_eq_none_iff.1 o; rw [sv.outs.length_eq] at this; simpa [Pl.real, Pl.can, Pl.ord, Pl.ent, Ent.map] using this)]; rfl
    obtain ⟨b', r1, -, r3⟩ := sv.at o
    simp only [Option.elim]
    cases l : (C.K s).adr.lookup _; exact .inl fun _ => rfl
    cases r1.symm.trans (I.adr _ _ l)
    refine .den (.pure rfl) (DenS.imp (DenS.needAll _ fun _ _ => Den.bind (.eqT _ _) (.pure rfl)) fun _ g c => ?_)
    rw [r3] at c; exact absurd c (of_decide_eq_false ((Bool.not_eq_true' _).mp (g _ (List.mem_range.2 (Nat.mod_lt _ (by omega))))))
theorem made_nd {l : List (Nat × Nat)} (nd : (l.map (·.1)).Nodup) : (newT s C h l).Pairwise (·.1 ≠ ·.1) := by
  have sh : ∀ u f, ∀ x ∈ (C.pays.lookup u).toList.flatMap fun p => madeT (C.K s) h u f (p s),
      x.1 = .rest u ∨ ∃ j, x.1 = .slot u j := fun y p x m => by
    simp only [madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨_, -, e, -, rfl | ⟨_, -, _, -, rfl⟩⟩ := m; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, (List.pairwise_map.1 nd).imp fun c z m z' m' e => c ?_⟩
  · unfold madeT; cases C.pays.lookup x.1; exact .nil
    rename_i p
    cases h.plans.lookup x.1; exact .nil
    simp only [Option.toList_some, List.flatMap_singleton, List.pairwise_cons, List.pairwise_filterMap]
    refine ⟨fun z m => ?_, List.Pairwise.filter _ (List.Pairwise.imp (R := fun o o' => o.1.1 ≠ o'.1.1) ?_ ?_)⟩
    · simp only [List.mem_filterMap, Option.map_eq_some_iff] at m
      obtain ⟨_, -, _, -, rfl⟩ := m; nofun
    · intro o o' c z m z' m'
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m'
      exact fun e => c (Hd.slot.inj e).2
    · have := outs_nd (p s)
      rw [← List.zipIdx_map_fst 0 (p s).outs, List.map_map] at this
      exact List.pairwise_map.1 this
  · rcases sh _ _ z m with a | ⟨_, a⟩ <;> rcases sh _ _ z' m' with a' | ⟨_, a'⟩ <;> rw [a, a'] at e <;> simp_all
theorem pw_ne {α} {r : α → α → Prop} {l : List α} (h : l.Pairwise r) {a b} (ha : a ∈ l) (hb : b ∈ l) (n : a ≠ b) :
    r a b ∨ r b a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  rcases Nat.lt_trichotomy i j with c | rfl | c
  exacts [.inl (List.pairwise_iff_getElem.1 h i j hi hj c), absurd rfl n, .inr (List.pairwise_iff_getElem.1 h j i hj hi c)]
theorem lands_eq (I : RC E P ω s C h a (view σ)) {b u B} (vl : valid P C.L b B)
    (gd : ∀ x ∈ hidden s C h a, EV (tm x.1) ∉ (b.filter (·.r = x.2)).map (·.chg)) (mu : u ∈ C.pays.map (·.1)) :
    ((σ.ups.find? fun x => x.1.u = u && x.1.form E ∈ C.forms && x.2.up.1 ∈ b).map fun x => (x.1.u, x.1.f)) =
      (a.ups.find? fun x => x.1.u = u && x.2 ∈ b).map fun x => (u, x.1.f) := by
  have tr : ∀ x z : Ver, (x.u, x.r, x.f) = (z.u, z.r, z.f) → (mk P ω h.pend x).up = (mk P ω h.pend z).up ∧ x.form E = z.form E := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨⟩; exact ⟨rfl, rfl⟩
  cases c : σ.ups.find? _ <;> cases c' : a.ups.find? _
  · rfl
  · rename_i z
    have g := List.find?_some c'
    obtain ⟨f, d, x, mx, sx, e⟩ := I.a1 z (List.mem_of_find?_eq_some c')
    refine absurd ?_ (List.find?_eq_none.1 c _ ((I.up (w := (x, mk P ω h.pend x))).2 ⟨mx, sx, rfl⟩))
    simp only [Bool.and_eq_true, decide_eq_true_eq, d, tr x z.1 e] at g ⊢
    exact ⟨⟨(Prod.mk.inj e).1.trans g.1, f⟩, g.2⟩
  · rename_i x
    have m := I.up.1 (List.mem_of_find?_eq_some c); have g := List.find?_some c
    simp only [Bool.and_eq_true, decide_eq_true_eq, m.2.2] at g
    obtain ⟨⟨rfl, -⟩, g⟩ := g
    obtain ⟨p, d⟩ := look_some mu
    obtain ⟨-, -, e, d, f⟩ := I.live _ _ d
    obtain ⟨z, mz, e⟩ := List.mem_map.1 (show (x.1.u, x.1.r, x.1.f) ∈ a.ups.map fun r => (r.1.u, r.1.r, r.1.f) from
      by_contra fun n => gd _ (List.mem_filterMap.2 ⟨x.1, List.mem_filter.2 ⟨m.1, decide_eq_true n⟩, by rw [f]; rfl⟩)
        (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨g, decide_eq_true rfl⟩, by rw [mk, d, word_ev]; rfl⟩))
    refine absurd ?_ (List.find?_eq_none.1 c' _ mz)
    simp only [Bool.and_eq_true, decide_eq_true_eq, (I.a1 z mz).2.1, tr _ _ e]; exact ⟨(Prod.mk.inj e).1, g⟩
  · rename_i x z
    have m := I.up.1 (List.mem_of_find?_eq_some c); have m' := List.mem_of_find?_eq_some c'
    have g := List.find?_some c; have g' := List.find?_some c'
    simp only [Bool.and_eq_true, decide_eq_true_eq, (I.a1 z m').2.1, m.2.2] at g g'
    obtain ⟨⟨rfl, -⟩, g⟩ := g
    obtain ⟨-, al, fr, -⟩ := of_decide_eq_true vl
    have sp : ∀ y, (mk P ω h.pend y).up.1 ∈ b → (C.L.length + P.g) / P.E ∈ span P y.r := fun y m => by
      have : y.r ≤ C.L.length ∧ C.L.length < y.r + P.A := (al _ m).1
      have a : y.r / P.E ≤ (C.L.length + P.g) / P.E := Nat.div_le_div_right (by omega)
      have b : (C.L.length + P.g) / P.E ≤ (y.r + P.g + P.A - 1) / P.E := Nat.div_le_div_right (by omega)
      simp only [span, List.mem_range'_1]; omega
    obtain ⟨v, c1, c2⟩ := I.clash (H := ⟨[], [], []⟩) nofun (sv_some m.2.1) (I.a2 m') ⟨sp _ g, sp _ g'.2, .inl g'.1.symm⟩
    exact congrArg (fun Y : Bun => some (x.1.u, Y.f)) (by_contra fun n =>
      (pw_ne (files_pw fr.2) g g'.2 n).elim (· v c1 c2) (· v c2 c1))
theorem rstep_block (I : RC E P ω s C h a (view σ)) (nd : (C.pays.map (·.1)).Nodup) (b) : RS (.block b) := by
  have vl : (SC).valid b ω C.L σ.box = valid P C.L b a.B := congrArg (valid P C.L b) I.box.1
  simp only [stepT, ← vl]
  split
  swap; exact .of (.pure rfl) ⟨congrArg Prod.fst (if_neg ‹_›), by simp only [answer, if_neg ‹_›]; exact I.tock⟩
  rename_i hc
  refine (DenS.needAll (fun x : Id U × Nat => !decide (EV (tm x.1) ∈ (b.filter (·.r = x.2)).map (·.chg))) fun x _ => ?_).bind
    fun _ g1 => ?_
  · exact (Den.memW _ _).bind (.pure rfl)
  refine (DenS.needAll (fun x : Hd × NT U => !decide (EV x.2.x.c ∈ C.L.flatMap leaves)) fun x _ => ?_).bind
    fun _ g2 => (DenS.need _).bind fun _ g3 => (DenS.needAll (fun x : Hd × NT U =>
      !decide (EV x.2.cell ∈ (a.tab.filter (·.2.isSome)).map (·.1))) fun x _ => ?_).bind fun _ g4 => (den_enter _).bind ?_
  · exact (Den.memW _ _).bind (.pure rfl)
  · exact (Den.memW _ _).bind (.pure rfl)
  rintro _ ⟨rfl, o⟩
  have hf : List.Forall₂ (fun y z => NR P ω (C.K s) (C.L ++ [b]) σ.box.2 (C.landed ++ (lands C a b).map (·.1)) (C.t + 1) y z ∧
      ¬ Old C.t C.landed y.1) (newT s C h (lands C a b))
      ((lands C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p =>
        (p s).made (C.K s) x.1 x.2 (C.L.length + 1)) := f2_flat _ fun x m => f2_flat _ fun p mp => by
    obtain ⟨nl, -, r, mr, r1, r2, hb⟩ := mem_lands m
    obtain ⟨k, -, e, c, pl⟩ := I.live _ _ (Option.mem_toList.1 mp)
    obtain ⟨v, -, e3, -⟩ := (I.pend _ _ k).2.2.2 e c
    obtain ⟨Y, y1⟩ := Option.isSome_iff_exists.1 (show ((C.L ++ [b]).flatten.find? (·.bs = r.2.bs)).isSome from
      List.find?_isSome.2 ⟨r.2, by simp [hb], by simp⟩)
    have y2 := (of_decide_eq_true g3).2 r mr Y (List.mem_of_find?_eq_some y1) (of_decide_eq_true (List.find?_some y1 :))
    have y3 := fun q z => I.cell (q := q) (c := z) (of_decide_eq_true g3).1 mr (r1 ▸ c)
    rw [(I.a1 r mr).2.1, mk, r1, c] at hb y1 y2 y3
    have g2 := fun y i => And.intro (g2 y (List.mem_flatMap.2 ⟨x, m, List.mem_flatMap.2 ⟨p, mp, i⟩⟩))
      (g4 y (List.mem_flatMap.2 ⟨x, m, List.mem_flatMap.2 ⟨p, mp, i⟩⟩))
    have ol : x.1 ∈ C.landed ++ (lands C a b).map (·.1) := List.mem_append_right _ (List.mem_map_of_mem m)
    simp only [madeT, pl, Option.toList_some, List.flatMap_singleton, Side.made, Bool.not_eq_true', decide_eq_false_iff_not,
      ← zi_aux (fun o : Nat × Bool × (Ad ⊕ Nat) × Nat => o.2.1), List.filterMap_eq_flatMap_toList] at g2 ⊢
    refine .cons ⟨⟨rfl, rfl, show e.e.w - x.2 = _ by simp only [e3, Side.rest]; omega, good_new
      ((Nat.sub_le ..).trans v.w) (v.a ▸ rfl) (Nat.zero_le _) ?_ (g2 _ (.head _)).1 rfl, ol⟩, nl⟩ (f2_flat _ fun o i => ?_)
    · refine List.mem_flatMap.2 ⟨_, hb, ?_⟩
      rw [cm_ev, chg_ev, ← r2]; exact .head _
    · have g2 := fun y j => g2 y (.tail _ (List.mem_flatMap.2 ⟨o, i, j⟩))
      have i := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 i).1
      have l : (e.real ω).co.length = e.e.N - 1 := by simp [Pl.real, Pl.can, Pl.ord, Pl.ent, Ent.map]
      have lt : o.2 < (e.real ω).co.length := by have := lt_of i; have := v.lt; omega
      obtain ⟨y, r1, r2, r3⟩ := v.at (q := (perm (e.real ω).co).idxOf o.2) ((perm_idx lt).symm ▸ i)
      have r4 := r3
      rw [Pl.real, outAt_map, Out.map, Out.mk.injEq] at r3
      cases l' : (C.K s).adr.lookup o.1.2.2.1; exact .nil
      simp only [l'] at g2 ⊢
      cases r1.symm.trans (I.adr _ _ l')
      have lq : (perm (e.real ω).co).idxOf o.2 < (e.real ω).N - 1 := l ▸ perm_len _ ▸ List.idxOf_lt_length_of_mem
        ((perm_perm _).symm.subset (List.mem_range.2 lt))
      refine .cons ⟨⟨rfl, rfl, r3.2.2.1, good_new (r3.2.2.1.trans_le r2) r3.1
        (idx_le l') (List.mem_flatMap.2 ⟨_, hb, .tail _ ?_⟩) (g2 _ (.head _)).1 ?_, ol⟩, nl⟩ .nil
      · rw [cm_ev, out_ev]; exact List.mem_map.2 ⟨_, List.mem_range.2 lq, rfl⟩
      have g := (g2 _ (.head _)).2
      simp only [mkNT, word_ev] at g
      simp only [made, bun, Option.map_some, Option.getD_some, List.getElem?_map] at y1 y2 y3
      change noteAt _ _ _ _ (_, ⟨_, (perm (e.real ω).co).idxOf o.2, none⟩) = _
      rw [out_ev, noteAt, if_neg nofun, cellAt, id_ev]
      erw [y1]
      simp only [Option.bind_some, y2, List.getElem?_map, List.getElem?_range lq, Option.map_some, trial]
      erw [y3 _ _ (by rw [List.getElem?_range lq]; rfl) (Option.eq_none_iff_forall_ne_some.2 fun l j => g (List.mem_map.2
        ⟨_, List.mem_filter.2 ⟨look_mem (Option.join_eq_some_iff.1 j), rfl⟩, rfl⟩))]
      change trial _ _ _ _ _ = some ((e.real ω).out (Ho ω) ((perm (e.real ω).co).idxOf o.2))
      simp only [trial, y2, List.getElem?_map, List.getElem?_range lq, Option.map_some, Ent.word, Ent.out, Ent.cell, r4]
      exact if_pos ⟨rfl, rfl, rfl⟩
  have gd : ∀ y ∈ newT s C h (lands C a b), (∃ k, Good P ω (C.K s) (C.L ++ [b]) σ.box.2 y.2 k) ∧ ¬ Old C.t C.landed y.1 := fun y m => by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, -, g⟩ := (f2_get hf).1 m; exact ⟨⟨_, g.1.2.2.2.1⟩, g.2⟩
  have J := I.grow (K' := (C.after E (.block b) (.joined (lands C a b))).K s) rfl rfl rfl rfl (fun _ _ => Good.app)
    (List.subset_append_left _ _) (hf.imp fun _ _ => And.left) (fun _ => .inl)
  have pw := (made_nd (s := s) (h := h) (C := C) (l := lands C a b) (by
    rw [List.Nodup, List.pairwise_map, lands, List.pairwise_filterMap]
    refine ((List.perm_insertionSort _ _).nodup_iff.2 (nd.filter _)).imp fun c x m y m' => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m'; exact c)).imp_of_mem
    (S := fun y x => Oth ω x y ∧ ∃ k, Good P ω (C.K s) (C.L ++ [b]) σ.box.2 y.2 k)
    fun m m' c => ⟨(o _ m' _ (List.mem_append_right _ m)).resolve_left c.symm, (gd _ m).1⟩
  refine .of (.pure rfl) ?_
  simp only [Done, answer, if_pos hc]
  generalize hl : List.filterMap (fun u => σ.ups.find? _) _ = l
  have le : l.map (fun x => (x.1.u, x.1.f)) = lands C a b := by
    rw [← hl, List.map_filterMap]; exact List.filterMap_congr fun u m =>
      lands_eq I hc (fun x m => by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using g1 x m)
        (List.mem_filter.1 ((List.mem_insertionSort _).1 m)).1
  have lm : l ⊆ σ.ups := fun x m => by
    obtain ⟨u, -, e⟩ := List.mem_filterMap.1 (hl ▸ m); exact List.mem_of_find?_eq_some e
  refine ⟨congrArg _ le, ?_⟩
  suffices e : view _ = _ by rw [e]; exact J
  rw [← le, newT, List.flatMap_map] at o gd pw ⊢
  refine fold_st (St := fun ns σ' => view σ' = { view σ with took := ns.map (tk ω) }) l h.notes σ
    (fun x m ns σ' st c1 c2 => ?_) (by rw [← I.took]) (fun x m y m' => ⟨(o x m y (List.mem_append_left _ m')).resolve_left
      fun e => (gd x m).2 (e ▸ (I.old m').2), (I.old m').1.imp fun _ => Good.app⟩) pw
  have gd := fun y i => (gd y (List.mem_flatMap.2 ⟨x, m, i⟩)).1
  simp only [land]
  cases mp : C.pays.lookup x.1.u with
  | none => simpa using st
  | some p =>
  obtain ⟨k, -, e, c, pl⟩ := I.live _ _ mp
  have v := ((I.pend _ _ k).2.2.2 e c).1
  have d' : x.2 = made P (Ho ω) (e.real ω) x.1 := by rw [(I.up.1 (lm m)).2.2, mk, c]; rfl
  simp only [mp, madeT, pl, Option.toList_some, List.flatMap_singleton, List.filterMap_eq_flatMap_toList,
    List.pairwise_cons, List.forall_mem_cons, Option.elim] at c1 c2 gd ⊢
  have kp := (I.take (C := { C with L := C.L ++ [b] }) (y := (.rest x.1.u, _)) st gd.1.choose_spec c1.1).2
  have rs : x.2.rest = (adv ω (p s).w 0, Opn.map EV ⟨(e.can ω).ent.id .h, 0, some ((e.can ω).ent.change .h x.1.f, 0)⟩) := by
    simp only [d', Opn.map, Option.map_some, chg_ev, id_ev, ← v.a]; rfl
  rw [rs, d', made, zip_ops v, List.filter_map, List.foldl_map, List.append_cons ns _ (List.flatMap _ _)]
  refine fold_st (St := fun ns σ' => view σ' = { view σ with took := ns.map (tk ω) }) _ _ _ (fun o i ns σ' st c3 _ => ?_) kp
    (fun z i => List.forall_mem_append.2 ⟨c1.2 z i, List.forall_mem_singleton.2 (c2.1 z i)⟩) c2.2
  have gd := fun y j => gd.2 y (List.mem_flatMap.2 ⟨o, i, j⟩)
  cases l : (C.K s).adr.lookup o.1.2.2.1
  · simpa using st
  have rs : σ'.res o.1.2.2.1 = _ := (congrArg (fun W : View U => resA W.adr o.1.2.2.1) st).trans (I.adr _ _ l)
  simp only [l, rs, Option.getD_some, Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.bind_some,
    Pl.real, ← id_ev] at gd c3 ⊢
  exact (I.take (C := { C with L := C.L ++ [b] }) (y := (_, mkNT _ _ _ _ _)) st gd.choose_spec c3).2
theorem after_nd (nd : (C.pays.map (·.1)).Nodup) (q r) : ((C.after E q r).pays.map (·.1)).Nodup := by
  have : ((C.pays ++ C.news q).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nd, news_nodup C q, fun x m y m' e => ?_⟩
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m'
    exact look_none.1 (mem_news mz).2.1 (e ▸ m)
  simp only [Pub.after, Pub.book]; split <;> assumption
variable {X' : Pub (sig U) → Query (sig U) → Bool}
theorem real_game (hP : P.Ok) (hX : Covers E P X') (A : Adv G) : ∀ {C h a σ}, RC E P ω s C h a (view σ) → (C.pays.map (·.1)).Nodup →
    (gameT P E s t X' A C h a).run ω = game E P.M SC X' ω s A C σ ∨ (gameT P E s t X' A C h a).run ω = t := by
  induction A with
  | out b => exact fun _ _ => .inl rfl
  | call c k ih =>
    intro C h a σ I nd
    have tb := fun D => a.ups.append_nil ▸ I.box.2.app (.call (H := Ho ω) D)
    rw [game, show σ.box = (a.B, σ.box.2) from Prod.ext I.box.1 rfl]
    cases c with
    | ask c => exact ih _ ⟨I.1, ⟨rfl, tb [c]⟩, I.3, I.tab _, I.5, I.6, I.7, I.8, I.9, I.10, I.11, I.12, I.13, I.14, I.15, I.16⟩ nd
    | dec d x =>
      rw [gameT]
      rcases den_dec (t := t) I d x with d | ⟨_, rfl, d⟩
      · exact .inr (d _)
      rw [d]; exact ih _ ⟨I.1, ⟨rfl, I.box.2⟩, I.3, I.4, I.5, I.6, I.7, I.8, I.9, I.10, I.11, I.12, I.13, I.14, I.15, I.16⟩ nd
    | free Y g D =>
      rw [gameT, Den.each (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (·.val (Ho ω)) D fun _ _ _ => rfl]
      exact ih _ ⟨I.1, ⟨rfl, tb D⟩, I.3, I.tab _, I.5, I.6, I.7, I.8, I.9, I.10, I.11, I.12, I.13, I.14, I.15, I.16⟩ nd
  | query q k ih =>
    intro C h a σ I nd
    simp only [gameT, game]
    split
    swap; · cases q <;> exact ih _ (C := { C with t := C.t + 1 }) I.tock nd
    have al := hX _ _ ‹_›
    have : DenS ω t (stepT P E s t C h a q) (Done E P ω s C σ q) := by
      cases q with
      | seen => exact rstep_seen hP I al
      | unseen => exact rstep_unseen hP I al
      | build => exact rstep_build I al
      | hear x y => exact rstep_hear I x y
      | block b => exact rstep_block I nd b
      | give v x =>
        simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at al
        exact rstep_give I (al.2 s).choose_spec
    rcases this with g | ⟨r, ⟨e, J⟩, d⟩
    · exact .inr (g _)
    · rw [d, e]; exact ih _ J (after_nd nd _ _)
theorem real_play (hP : P.Ok) (hX : Covers E P X') (A : Adv G) :
    (playT P E s t X' A).run ω = play E P.M SC X' ω s A ∨ (playT P E s t X' A).run ω = t :=
  real_game hP hX A (C := .init) (h := ⟨[], [], [], _⟩) ⟨fun _ => ⟨rfl, rfl⟩,
    ⟨rfl, fun _ => iff_of_true rfl rfl, nofun, nofun, nofun⟩, rfl, .nil, nofun, ⟨fun _ _ => rfl, nofun⟩,
    fun _ => List.nodup_singleton _, nofun, fun _ _ => rfl, nofun, fun _ _ => rfl, rfl, nofun, nofun, nofun,
    nofun⟩ .nil
end PrivacyGame.Logged
