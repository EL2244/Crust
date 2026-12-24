import Game.CappedRealHearBuild
/-! Give, Block, the whole game -/
namespace PrivacyGame.PrimeOpaque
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
  z.2.k ≤ (adrs K z.2.a).length ∧ EV z.2.id = hn (Ho ω) .cm (z.2.opn ω).N
theorem den_enter (new) : DenS ω t (enter t h new) fun h' => h' = { h with notes := h.notes ++ new } ∧
    ∀ x ∈ new, ∀ y ∈ h.notes ++ new, x.1 = y.1 ∨ Oth ω x y := by
  refine (DenS.needAll (fun x : (Hd × NT U) × (Hd × NT U) => decide (x.1.1 = x.2.1 ∨ Oth ω x.1 x.2)) fun x _ => ?_).bind
    fun _ b => .of (.pure rfl) ⟨rfl, fun x m y m' => of_decide_eq_true (b (x, y) (List.mem_product.2 ⟨m, m'⟩))⟩
  refine (Den.eqT _ _).bind ((Den.eqT _ _).bind (.pure ?_))
  rw [Bool.eq_iff_iff]; simp; tauto
theorem RInv.take (I : RI K ps fs L ld τ Q h a V) {ns} {y : Hd × NT U} {b} (e : view σ = { V with took := ns.map (tk ω) })
    (k : y.2.k ≤ (adrs K y.2.a).length) (g : Good P ω C.L y.2 b) (o : ∀ z ∈ ns, Oth ω y z ∧ Kept ω K z) :
    (σ.take SC ω C y.1 y.2.a (pkv ω y.2.a y.2.k, y.2.opn ω)).1 =
      some (y.2.N.v, y.2.b) ∧
    view (σ.take SC ω C y.1 y.2.a (pkv ω y.2.a y.2.k, y.2.opn ω)).2 = { V with took := (ns ++ [y]).map (tk ω) } := by
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [y.2.a]) (m := (SC).take (pkv ω y.2.a y.2.k, y.2.opn ω))
    (x := some (y.2.N.v, y.2.b)) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, e, I.idx k, I.wal, g.bn]
      rw [if_pos]; rfl
      refine ⟨k, g.pk, g.v, g.cm.2, List.forall_mem_map.2 fun z m c => ?_⟩
      obtain ⟨m, d⟩ := List.mem_filter.1 m
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      simp only [tk, Prod.mk.injEq] at c
      replace d : z.2.a = y.2.a := of_decide_eq_true d
      exact (o z mz).1 ⟨d.symm, by rw [← I.idx k, ← c.1, ← d, I.idx (o z mz).2.1], c.2.1.symm,
        by rw [g.id, (o z mz).2.2]; simpa using c.2.2.symm⟩)
  refine ⟨e1, ?_⟩
  rw [show σ.box = (view σ).box from rfl, e] at e2
  simp only [Priv.take, e1, show σ.took = _ from congrArg View.took e, List.map_append]
  exact congrArg (fun W : View U => ({ W with took := ns.map (tk ω) ++ [tk ω y] } : View U)) e2
theorem Good.mono {L' b} {x : NT U} (d : Good P ω L x b) (hl : L <+: L') : Good P ω L' x b := by
  have : (x.opn ω).born (Ho ω) L' = (x.opn ω).born (Ho ω) L := by
    obtain ⟨l, rfl⟩ := hl
    have := d.bn ▸ d.cm.2.1
    simp only [Opn.born, born] at this ⊢
    rw [List.drop_append_of_le_length (by omega), List.findIdx_append, if_pos (by rw [List.length_drop]; omega)]
  exact ⟨d.v, d.pk, ⟨d.cm.1, d.cm.2.1.trans hl.length_le, d.cm.2.2⟩, this.trans d.bn, d.id⟩
theorem RInv.grow (I : RI K ps fs L ld τ Q h a V) {L' ld' gv' new nb} (hl : L <+: L')
    (ho : ld ⊆ ld') (hf : List.Forall₂ (NR P ω K L' ld' (τ + 1)) new nb)
    (hg : ∀ y ∈ gv', y ∈ a.gv ∨ ∃ w g b, K.adr.lookup (.inl y.2.1.N.pk) = some w ∧
      (g, ⟨w, (adrs K w).idxOf (.inl y.2.1.N.pk) + 1, y.2.1.N.map .w, .w y.2.2, y.2.1.lo, b⟩) ∈ new) :
    RI { K with notes := K.notes ++ nb } ps fs L' ld' (τ + 1) Q { h with notes := h.notes ++ new } { a with gv := gv' }
      { V with took := (h.notes ++ new).map (tk ω) } := by
  refine ⟨I.wal, I.w1, I.w2, I.box, rfl, List.rel_append (I.nts.imp fun _ _ ⟨a, b, c, d, e, f⟩ =>
    ⟨a, b, c, d.mono hl, e, f.mono (Nat.le_succ _) ho⟩) hf, I.adr, I.adr0, I.nd,
    fun u p b => ?_, I.live, I.live0, I.u1, fun y m => (I.u2 y m).imp_left Nat.lt_succ_of_lt, I.u3, I.a1, I.a2, fun y m =>
      (hg y m).elim (fun m => let ⟨w, g, c, a, b⟩ := I.gvn y m; ⟨w, g, c, a, List.mem_append_left _ b⟩)
      fun ⟨w, g, c, a, b⟩ => ⟨w, g, c, a, List.mem_append_right _ b⟩, I.q, I.ow⟩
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
theorem rstep_give (I : RC P ω s F C h a (view σ)) {v x w} (wh : (C.K s).adr.lookup (.inl v) = some w) :
    RS (.give v x) := by
  have pk : v = pkv ω w _ := Option.some.inj (I.adr _ _ wh)
  simp only [stepT, wh]
  refine .den (x := hn (Ho ω) .cm x.N) (fun _ => rfl) ?_
  split
  · rename_i c
    obtain ⟨rfl, c1, c2, -⟩ := c
    refine (den_enter _).bind ?_
    rintro _ ⟨rfl, o⟩
    have g : Good P ω C.L ⟨w, (adrs (C.K s) w).idxOf (.inl x.N.pk) + 1, x.N.map .w, .w (hn (Ho ω) .cm x.N), x.lo,
      x.born (Ho ω) C.L⟩ _ := ⟨c1, pk, ⟨le_rfl, c2⟩, rfl, rfl⟩
    have e := I.take (σ := σ) (y := (.given C.t, ⟨w, _, x.N.map .w, _, _, _⟩)) (by rw [← I.took]) (idx_le wh) g
      fun z m => ⟨(o _ (.head _) z (List.mem_append_left _ m)).resolve_left fun e => Nat.lt_irrefl _
        (show Old C.t C.landed (.given _) from (show Hd.given C.t = z.1 from e) ▸ (I.old m).2), (I.old m).1⟩
    simp only [← pk] at e
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map]; erw [e.1]; rfl, ?_⟩
    simp only [answer, wh, Option.elim, Prod.map, id]
    erw [e.2]
    simp only [RC, nextF, Pub.after, Pub.book, wh]
    exact (I.grow List.prefix_rfl (fun _ => id) (.cons ⟨rfl, rfl, rfl, g, idx_le wh, Nat.lt_succ_self _⟩ .nil)
      (nb := [(.given C.t, ⟨w, x.N.v, _⟩)]) fun y m => (List.mem_append.1 m).imp_right fun m => by
        cases List.mem_singleton.1 m; exact ⟨w, _, _, wh, .head _⟩).tock
  · rename_i c
    obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [w])
      (m := (SC).take (v, x)) (x := none) (B := σ.box) (by
        simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, I.took]
        rw [if_neg]
        rintro ⟨-, e, c1, c3, c4⟩
        refine c ⟨e, c1, c3, fun y m q => ?_⟩
        obtain ⟨w', g, _, d, f⟩ := I.gvn y m
        simp only [Prod.mk.injEq] at q
        rw [q.1, e] at d f; cases wh.symm.trans d
        exact c4 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem f, by simp [tk]⟩))
          (by rw [← q.2.1, ← q.2.2, show y.2.2 = _ from (I.old f).1.2]; simp only [tk, ← pk]; rfl))
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1], ?_⟩
    have : view (answer P.E SC ω s C σ (.give v x)).2 = view σ := by
      refine Eq.trans ?_ e2; simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1, id]; simp [view, Priv.run]
    rw [this]; exact I.tock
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
    ((σ.ups.find? fun x => x.1.u = u && x.1.form P.E ∈ C.forms && holds P b x.2.up).map fun x => (x.1.u, x.1.f, P.ix x.1.r)) =
      (a.ups.find? fun x => x.1.u = u && holds P b x.2).map fun x => (u, x.1.f, x.1.e) := by
  have tr : ∀ x ∈ σ.ups, ∀ z ∈ a.ups, form P x.1 = z.1 → holds P b x.2.up = holds P b z.2 := fun x m z m' e => by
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
  simp only [stepT, ← show σ.box = a.B from I.box]
  split
  swap; exact .of (.pure rfl) ⟨congrArg Prod.fst (if_neg ‹_›), by erw [answer, if_neg ‹_›]; exact I.tock⟩
  rename_i hc
  have n6 : (b.map (·.sg)).Nodup := (of_decide_eq_true hc).2.1
  refine (DenS.needAll (fun y => (h.plans.lookup y.u).all fun e => EV (tm (rid e (P.ix y.r) y.f .chg)) ∉ vals b) fun y _ => by
    unfold hidT; cases h.plans.lookup y.u; exacts [.pure rfl, (Den.memW _ _).bind (.pure (by simp))]).bind fun _ hd => ?_
  have le' := fun u (m : u ∈ ((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)) => lands_eq I n6 (fun y m o0 o e c => by
    simpa [show _ = _ from c] using hd y (List.mem_filter.2 ⟨m, decide_eq_true ⟨hep.resolve_right fun g => o (by rw [form_eq g.1, g.2]; exact o0), o⟩⟩)) (List.mem_filter.1 ((List.mem_insertionSort _).1 m)).1
  obtain ⟨ε, hε⟩ : ∃ ε : Note T → Nat, ∀ N, ε N = born (C.L ++ [b]) (hn (Ho ω) .cm (N.map EV)) 0 := ⟨_, fun _ => rfl⟩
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
        ε N ≤ C.L.length + 1 ∧ ε N ≤ (C.L ++ [b]).length ∧ (0 < 0 → 0 < N.v) := fun {N} m => by
      have : ε N ≤ (C.L ++ [b]).length := by
        rw [hε, born, Nat.zero_add]
        exact List.findIdx_lt_length.2 ⟨b, by simp, decide_eq_true (vals_flat b ▸
          List.mem_flatMap.2 ⟨Z, z, vals_srt d1 d2 (List.mem_append_left _ m)⟩)⟩
      exact ⟨by simpa using this, this, nofun⟩
    have ol : x.1 ∈ C.landed ++ (lands P C a b).map (·.1) := List.mem_append_right _ (List.mem_map_of_mem m)
    simp only [madeT, date, pl, Option.toList_some, List.flatMap_singleton, Side.made,
      ← zi_aux (fun o : Nat × Bool × (Nat ⊕ Nat) × Nat => o.2.1), List.filterMap_eq_flatMap_toList]
    refine .cons ⟨⟨rfl, rfl, by simp only [change, TE.live, e3, Side.rest]; omega, ⟨(Nat.sub_le ..).trans v.le.1,
      v.q.1 ▸ rfl, on (by rw [← r2.1, ← r2.2]; exact .head _), (hε _).symm, id' _⟩, Nat.zero_le _, ol⟩, nl⟩ (f2_flat _ fun o i => ?_)
    have g := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 i).1
    obtain ⟨ov, rs⟩ := v.out g
    cases l : (C.K s).adr.lookup o.1.2.2.1; exact .nil
    refine .cons ⟨⟨rfl, rfl, ov, ⟨ov.trans_le (v.le.2 _ (List.mem_of_getElem? g)),
      Option.some.inj (rs.symm.trans (I.adr _ _ l)), on (.tail _ ?_), (hε _).symm, id' _⟩, idx_le l, ol⟩, nl⟩ .nil
    obtain ⟨q, lt, f⟩ := List.mem_iff_getElem.1 ((perm_perm (e.live ω).c).symm.subset (List.mem_range.2
      (show (e.ev ω).ins.length + o.2 < _ by
        have := (List.getElem?_eq_some_iff.1 g).1; simp [live_len, Ent.n, TE.ev, ← v.outs.length_eq, this])))
    rw [← getD_lt (d := 0)] at f
    refine List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (a := q) (List.mem_range.2 (by simpa [perm_len, live_len] using lt)), ?_⟩
    simp only [Ent.word, Ent.tg, show (e.ev ω).act q = _ from f, List.getElem?_eq_none (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, ← out_ev]
    exact .head _
  have gd : ∀ y ∈ (lands P C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT ε (epo P a b) (C.K s) h x.1 x.2 (p s),
      ((∃ k, Good P ω (C.L ++ [b]) y.2 k) ∧ y.2.k ≤ (adrs (C.K s) y.2.a).length) ∧ ¬ Old C.t C.landed y.1 := fun y m => by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, -, g⟩ := (f2_get hf).1 m; exact ⟨⟨⟨_, g.1.2.2.2.1⟩, g.1.2.2.2.2.1⟩, g.2⟩
  have J := I.grow (List.prefix_append ..) (List.subset_append_left _ _) (hf.imp fun _ _ => And.left) fun _ => .inl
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
  suffices e : view _ = _ by rw [e]; exact J.tock
  rw [← le, List.flatMap_map] at o gd pw ⊢
  refine fold_st (St := fun ns σ' => view σ' = { view σ with took := ns.map (tk ω) }) l h.notes σ
    (fun x m ns σ' st c1 c2 => ?_) (by rw [← I.took]) (fun x m y m' => ⟨(o x m y (List.mem_append_left _ m')).resolve_left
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
  have kp := (I.take (C := { C with L := C.L ++ [b] }) st gd.1.2 gd.1.1.choose_spec c1.1).2
  have rs : x.2.rest = (pkv ω (p s).w 0, ⟨(change .h (.h .fr [zT e.t]) (e.live ω).tx (epo P a b x.1.u) (tm (.pk e.a 0), e.w - x.1.f)).map EV, 0⟩) := by
    rw [d', ← v.q.1, lp x m]; rfl
  rw [rs, show x.2.ops = _ from congrArg Made.ops d', made, zip_ops v, List.filter_map, List.foldl_map,
    List.append_cons ns _ (List.flatMap _ _)]
  refine fold_st (St := fun ns σ' => view σ' = { view σ with took := ns.map (tk ω) }) _ _ _ (fun o i ns σ' st c3 _ => ?_) kp
    (fun z i => List.forall_mem_append.2 ⟨c1.2 z i, List.forall_mem_singleton.2 (c2.1 z i)⟩) c2.2
  have gd := fun y j => gd.2 y (List.mem_flatMap.2 ⟨o, i, j⟩)
  cases l : (C.K s).adr.lookup o.1.2.2.1
  · simpa using st
  have rs : σ'.res o.1.2.2.1 = _ := (congrArg (fun W : View U => resA W.adr o.1.2.2.1) st).trans (I.adr _ _ l)
  simp only [l, rs, Option.getD_some, Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.bind_some,
    ← out_ev] at gd c3 ⊢
  exact (I.take (C := { C with L := C.L ++ [b] }) (y := (_, ⟨_, _, _, _, _, _⟩)) st gd.2 gd.1.choose_spec c3).2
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
theorem after_F (hep : Dial.ep ∨ P.d = 0 ∧ F = C.forms) (q r) : Dial.ep ∨ P.d = 0 ∧ nextF P F C q r = (C.after P.E q r).forms :=
  hep.imp_right fun ⟨a, b⟩ => ⟨a, by subst b; cases q <;> cases r <;> simp only [nextF, shown, form_eq a] <;> first | rfl | (cases ‹PrivacyGame.Kind› <;> rfl)⟩
theorem den_call (L B c) : Den ω (callT P L B c) ((SC).call c ω L B).1 ∧ ((SC).call c ω L B).2 = ((SC).call c ω L B).1.2 := by
  cases c with
  | ask c => exact ⟨fun _ => rfl, rfl⟩
  | step x D => exact ⟨(Den.each (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (·.val (Ho ω)) D fun _ _ _ => rfl).bind
      (.pure rfl), rfl⟩
theorem real_game (hE : 0 < P.E) (A : Adv G) : ∀ {F C h a σ}, RC P ω s F C h a (view σ) → (Dial.ep ∨ P.d = 0 ∧ F = C.forms) → (C.pays.map (·.1)).Nodup →
    (gameT P s t A F C h a).run ω = game P.E P.M SC (X P) ω s A C σ ∨ (gameT P s t A F C h a).run ω = t := by
  induction A with
  | out b => exact fun _ _ _ => .inl rfl
  | call c k ih =>
    intro F C h a σ I hep nd
    obtain ⟨d, e⟩ := den_call (P := P) (ω := ω) (U := U) C.L a.B c
    rw [gameT, d, game, show σ.box = a.B from I.box, e]
    exact ih _ ⟨I.wal, I.w1, I.w2, rfl, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, I.u2, I.u3,
      I.a1, I.a2, I.gvn, I.q, I.ow⟩ hep nd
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
    nofun, nofun, ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, nofun⟩, nofun⟩ (hep.imp_right (⟨·, rfl⟩)) .nil
end PrivacyGame.PrimeOpaque
