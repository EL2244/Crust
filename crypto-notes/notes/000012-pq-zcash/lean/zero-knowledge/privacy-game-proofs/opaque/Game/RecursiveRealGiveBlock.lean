import Game.RecursiveRealShowing
/-! Give and Block -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω : K Tag Nat → Nat} {s t : Bool}
  {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ET" => envT (U := U) S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
local notation "EV" => Tm.ev ω
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {L : Chain} {ld : List Nat} {τ : Nat}
  {a : Aux} {V : View U}
local notation "RI" => RInv P S R ω s
local notation "SC" => scheme (U := U) P S R
variable {rq : Nat → Option (List (Nat × Nat))}
local notation "RS" q:max => DenS ω t (stepT P R s t ET rq C h a q) (Done P S R ω s C σ q)
variable (ω) in
abbrev Oth (x y : Hd × NT U) : Prop :=
  ¬ (x.2.a = y.2.a ∧ x.2.k = y.2.k ∧ x.2.N.rcm.ev ω = y.2.N.rcm.ev ω ∧ x.2.N.ψ.ev ω = y.2.N.ψ.ev ω)
theorem den_enter (ch new) : DenS ω t (enter P t ET ch h new) fun h' => h' = { h with notes := h.notes ++ new } ∧
    (∀ x ∈ new, Unsp P S ω ch x.2) ∧ ∀ x ∈ new, ∀ y ∈ h.notes ++ new, x.1 = y.1 ∨ Oth ω x y := by
  refine (DenS.needAll _ fun _ _ => DenOf.unspentT _ _).bind fun _ a => (DenS.needAll
    (fun x : (Hd × NT U) × (Hd × NT U) => decide (x.1.1 = x.2.1 ∨ Oth ω x.1 x.2)) fun x _ => ?_).bind fun _ b =>
    .of (.pure rfl) ⟨rfl, fun x m => of_decide_eq_true (a x m),
      fun x m y m' => of_decide_eq_true (b (x, y) (List.mem_product.2 ⟨m, m'⟩))⟩
  refine (Den.eqT _ _).bind ((Den.eqT _ _).bind (.pure ?_))
  rw [Bool.eq_iff_iff]; simp; tauto
theorem Good.cm {x : NT U} (g : (x.N.map EV).pk = (x.full S ω).pk (Hω ω)) :
    (x.full S ω).cm (Hω ω) = ((x.N.map EV).tri (Hω ω)).cm (Hω ω) := by
  simp only [Full.cm, Full.tri, Full.note, ← g]; rfl
theorem born_pad {c} (l : Leaf (fullChain P L) c) : P.L < born (fullChain P L) c ∧ born (fullChain P L) c < (fullChain P L).length := by
  refine ⟨?_, List.findIdx_lt_length.2 (by simpa using l)⟩
  rw [born, fullChain, List.findIdx_append, if_neg (by rw [List.findIdx_lt_length]; simp [leaves])]; simp; omega
theorem good_new {b} {y : NT U} (v : y.N.v ≤ P.M) (pk : (y.N.map EV).pk = (y.full S ω).pk (Hω ω))
    (i : (cmT y.N).ev ω ∈ leaves b) (o : (cmT y.N).ev ω ∉ L.flatMap leaves) : Good P S ω (L ++ [b]) y (L.length + 1) := by
  refine ⟨v, pk, ?_, by simp⟩
  rw [Good.cm pk, ← homω.tri, ← homω.cm, born, fullChain, ← List.append_assoc, List.findIdx_append, if_neg]
  · simp [List.findIdx_cons, i]; omega
  · rw [List.findIdx_lt_length]
    rintro ⟨c, m, d⟩
    rcases List.mem_append.1 m with m | m
    · simp [List.eq_of_mem_replicate m, leaves] at d
    · exact o (List.mem_flatMap.2 ⟨c, m, of_decide_eq_true d⟩)
theorem Good.app {b} {x : NT U} {k} (g : Good P S ω L x k) : Good P S ω (L ++ [b]) x k := by
  refine ⟨g.v, g.pk, ?_, by have := g.le; simp; omega⟩
  have := g.bn; rw [born, fullChain] at this
  rw [born, fullChain, ← List.append_assoc, List.findIdx_append, this, if_pos (by have := g.le; simp; omega)]
theorem f2_flat {α β γ} {Q : β → γ → Prop} {f : α → List β} {g : α → List γ} : ∀ l : List α,
    (∀ a ∈ l, List.Forall₂ Q (f a) (g a)) → List.Forall₂ Q (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a :: l, h => List.rel_append (h a (.head _)) (f2_flat l fun b m => h b (.tail _ m))
theorem RInv.take (I : RI K ps fs L ld τ h a V) {ns} {y : Hd × NT U} {b} (e : view σ = { V with took := ns.map (tk S ω) })
    (k : y.2.k ≤ (adrs K y.2.a).length) (g : Good P S ω C.L y.2 b) (u : Unsp P S ω (fullChain P C.L) y.2) (r : Rules P (fullChain P C.L))
    (o : ∀ z ∈ ns, Oth ω y z ∧ z.2.k ≤ (adrs K z.2.a).length) :
    (σ.take SC ω C y.1 y.2.a (pkv S ω y.2.a y.2.k, y.2.N.map EV)).1 = some (y.2.N.v, b) ∧
    view (σ.take SC ω C y.1 y.2.a (pkv S ω y.2.a y.2.k, y.2.N.map EV)).2 = { V with took := (ns ++ [y]).map (tk S ω) } := by
  obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [y.2.a])
    (m := (SC).take (pkv S ω y.2.a y.2.k, y.2.N.map EV)) (x := some (y.2.N.v, b)) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, e, I.idx k, I.wal]
      rw [if_pos, show (ER).H = Hω ω from rfl, ← Good.cm g.pk, g.bn, Nat.add_sub_cancel_left]; rfl
      refine ⟨k, g.v, g.accept u (rules_ep r), List.forall_mem_map.2 fun z m c => ?_⟩
      obtain ⟨m, d⟩ := List.mem_filter.1 m
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      simp only [tk, Prod.mk.injEq] at c
      replace d : z.2.a = y.2.a := of_decide_eq_true d
      exact (o z mz).1 ⟨d.symm, by rw [← I.idx k, ← c.1, ← d, I.idx (o z mz).2], c.2.1.symm, c.2.2.symm⟩)
  refine ⟨e1, ?_⟩
  rw [show σ.box = (view σ).box from rfl, e] at e2
  simp only [Priv.take, e1, show σ.took = _ from congrArg View.took e, List.map_append]
  exact congrArg (fun W : View U => ({ W with took := ns.map (tk S ω) ++ [tk S ω y] } : View U)) e2
theorem RInv.grow (I : RI K ps fs L ld τ h a V) {K' : Book G} {L' ld' gv' new nb} (ha : K'.adr = K.adr) (hp : K'.pays = K.pays)
    (hv : K'.vers = K.vers) (hn : K'.notes = K.notes ++ nb) (hl : ∀ (x : NT U) b, Good P S ω L x b → Good P S ω L' x b)
    (ho : ld ⊆ ld') (hf : List.Forall₂ (NR P S ω K L' ld' (τ + 1)) new nb)
    (hg : ∀ y ∈ gv', y ∈ a.gv ∨ ∃ w g, K.adr.lookup (.inl y.2.pk) = some w ∧
      (g, ⟨w, (adrs K w).idxOf (.inl y.2.pk) + 1, y.2.map .w⟩) ∈ new) (he : Rules P (fullChain P L')) :
    RI K' ps fs L' ld' (τ + 1) { h with notes := h.notes ++ new } { a with gv := gv' }
      { V with took := (h.notes ++ new).map (tk S ω) } := by
  refine RInv.tick (K := { K with notes := K.notes ++ nb }) ?_ ha hn hp hv le_rfl
  refine ⟨I.wal, I.w1, I.w2, I.box, rfl, List.rel_append (I.nts.imp
    fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, hl _ _ d, e, f.mono (Nat.le_succ _) ho⟩) hf, I.adr, I.adr0, I.nd,
    fun u p b => ?_, I.live, I.live0, I.u1, fun y m => (I.u2 y m).imp_left Nat.lt_succ_of_lt, I.u3, I.a1, I.a2, fun y m =>
      (hg y m).elim (fun m => let ⟨w, g, a, b⟩ := I.gvn y m; ⟨w, g, a, List.mem_append_left _ b⟩)
      fun ⟨w, g, a, b⟩ => ⟨w, g, a, List.mem_append_right _ b⟩, he⟩
  obtain ⟨c, d, e⟩ := I.pend u p b
  refine ⟨c, fun x m => ?_, fun z g => ⟨(e z g).1, (e z g).2.1.imp fun _ _ => look_app, by
    rw [rest_app (K := K) rfl d]; exact (e z g).2.2⟩⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (d x m); simp only [look_app g]; rfl
theorem RInv.old (I : RI K ps fs L ld τ h a V) {y} (m : y ∈ h.notes) : y.2.k ≤ (adrs K y.2.a).length ∧ Old τ ld y.1 := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨z, -, g⟩ := (f2_get I.nts).1 m; exact g.2.2.2.2
theorem rstep_give (I : RC P S R ω s C h a (view σ)) {v x w} (wh : (C.K s).adr.lookup (.inl v) = some w) :
    RS (.give v x) := by
  have pk : v = pkv S ω w _ := Option.some.inj (I.adr _ _ wh)
  simp only [stepT, wh]
  refine .den (x := ω (.call .own [x.rcm, x.pk])) (fun _ => rfl) (.den (x := (x.tri (Hω ω)).cm (Hω ω)) (fun _ => rfl) ?_)
  split
  · rename_i c
    obtain ⟨rfl, c1, c2, -⟩ := c
    refine (den_enter _ _).bind ?_
    rintro _ ⟨rfl, u, o⟩
    have b := born_pad c2
    have g : Good P S ω C.L ⟨w, (adrs (C.K s) w).idxOf (.inl x.pk) + 1, x.map .w⟩
        (born (fullChain P C.L) ((x.tri (Hω ω)).cm (Hω ω)) - P.L) :=
      ⟨c1, pk, by rw [Good.cm (x := ⟨w, _, x.map .w⟩) pk]; exact (Nat.add_sub_cancel' b.1.le).symm, by rw [fullChain_len] at b; omega⟩
    have e := I.take (σ := σ) (y := (.given C.t, ⟨w, _, x.map .w⟩)) (by rw [← I.took]) (idx_le wh) g (u _ (.head _))
      I.rules fun z m => ⟨(o _ (.head _) z (List.mem_append_left _ m)).resolve_left fun e => Nat.lt_irrefl _
        (show Old C.t C.landed (.given _) from (show Hd.given C.t = z.1 from e) ▸ (I.old m).2), (I.old m).1⟩
    simp only [← pk] at e
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map]; erw [e.1]; rfl, ?_⟩
    simp only [answer, wh, Option.elim, Prod.map, id]
    erw [e.2]
    exact I.grow (by rfl) (by rfl) (by rfl) (by rfl) (fun _ _ => id) (fun _ => id) (by
        rw [wh]; exact .cons ⟨rfl, rfl, rfl, g, idx_le wh, Nat.lt_succ_self _⟩ .nil)
      (fun y m => (List.mem_append.1 m).imp_right fun m => by
        cases List.mem_singleton.1 m; exact ⟨w, _, wh, .head _⟩) I.rules
  · rename_i c
    obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [w])
      (m := (SC).take (v, x)) (x := none) (B := σ.box) (by
        have ix := I.idx (idx_le wh); rw [← pk] at ix
        simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, ix, I.wal, I.took]
        rw [if_neg]
        rintro ⟨-, c1, ⟨c2, c3, -⟩, c4⟩
        have e : x.pk = v := c2.trans pk.symm
        refine c ⟨e, c1, Good.cm (x := ⟨w, _, x.map .w⟩) c2 ▸ c3, fun y m q => ?_⟩
        obtain ⟨w', g, d, f⟩ := I.gvn y m
        simp only [Prod.mk.injEq] at q
        rw [q.1, e] at d f; cases wh.symm.trans d
        exact c4 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem f, by simp [tk]⟩))
          (by rw [← q.2.1, ← q.2.2]; simp only [tk, ← pk]; rfl))
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1], ?_⟩
    have : view (answer P.E SC ω s C σ (.give v x)).2 = view σ := by
      refine Eq.trans ?_ e2; simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1, id]; simp [view, Priv.run]
    rw [this]; exact I.tock

theorem fold_st {α β γ} {St : List β → γ → Prop} {f : γ → α → γ} {g : α → List β} {Q : β → β → Prop} : ∀ (l : List α) (ns x),
    (∀ a ∈ l, ∀ ns x, St ns x → (∀ x ∈ g a, ∀ y ∈ ns, Q y x) → (g a).Pairwise Q → St (ns ++ g a) (f x a)) → St ns x →
    (∀ x ∈ l.flatMap g, ∀ y ∈ ns, Q y x) → (l.flatMap g).Pairwise Q → St (ns ++ l.flatMap g) (l.foldl f x)
  | [], _, _, _, e, _, _ => by simpa using e
  | a :: l, ns, x, h, e, b, c => by
    rw [List.flatMap_cons] at b c ⊢
    obtain ⟨c1, c2, c3⟩ := List.pairwise_append.1 c
    rw [List.foldl_cons, ← List.append_assoc]
    exact fold_st l _ _ (fun a m => h a (.tail _ m)) (h a (.head _) ns x e (fun x m => b x (List.mem_append_left _ m)) c1)
      (fun x m y m' => (List.mem_append.1 m').elim (b x (List.mem_append_right _ m) y) fun m' => c3 y m' x m) c2
theorem made_nd {l : List (Nat × Nat)} (nd : (l.map (·.1)).Nodup) :
    (l.flatMap fun x => (ps.lookup x.1).toList.flatMap fun p => madeT P ET K h x.1 x.2 (p s)).Pairwise (·.1 ≠ ·.1) := by
  have sh : ∀ u f, ∀ x ∈ (ps.lookup u).toList.flatMap fun p => madeT P ET K h u f (p s),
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
theorem lands_eq (hP : P.Ok) (I : RC P S R ω s C h a (view σ)) {b} (r : Rules P (fullChain P (C.L ++ [b])))
    (n : N6 (fullChain P (C.L ++ [b]))) (u) :
    ((σ.ups.find? fun x => x.1.u = u && x.1.form P.E ∈ C.forms && holds b x.2.up.1).map fun x => (x.1.u, x.1.f)) =
      (a.ups.find? fun x => x.1.u = u && holds b x.2).map fun x => (u, x.1.f) := by
  rw [fullChain, ← List.append_assoc] at r n
  have tr : ∀ x ∈ σ.ups, ∀ z ∈ a.ups, x.1.form P.E = z.1 → holds b x.2.up.1 = holds b z.2 := fun x m z m' e => by
    obtain ⟨-, e1, an, c, d⟩ := I.u1 x m; obtain ⟨-, e2, ℓ, c', d'⟩ := I.a1 z m'
    rw [← e] at c' d'; cases c.symm.trans c'; rw [d, d']; rfl
  cases c : σ.ups.find? _ <;> cases c' : a.ups.find? _
  · rfl
  · rename_i z
    have m := List.mem_of_find?_eq_some c'; have g := List.find?_some c'
    obtain ⟨x, mx, e⟩ := (I.a2 _ (I.a1 z m).1).2
    refine absurd ?_ (List.find?_eq_none.1 c x mx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, tr x mx z m e] at g ⊢
    exact ⟨⟨(congrArg Frm.u e).trans g.1, e ▸ (I.a1 z m).1⟩, g.2⟩
  · rename_i x
    have m := List.mem_of_find?_eq_some c; have g := List.find?_some c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    obtain ⟨Y, mz⟩ := (I.a2 _ g.1.2).1
    refine absurd ?_ (List.find?_eq_none.1 c' _ mz)
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← tr x m _ mz rfl]; exact ⟨g.1.1, g.2⟩
  · rename_i x z
    have g := List.find?_some c; have g' := List.find?_some c'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g g'
    obtain ⟨mv, e1, an, k, d⟩ := I.u1 x (List.mem_of_find?_eq_some c)
    obtain ⟨-, e2, ℓ, k', d'⟩ := I.a1 z (List.mem_of_find?_eq_some c')
    rw [g'.1, ← g.1.1] at k'; cases k.symm.trans k'
    obtain ⟨p, b⟩ := Option.isSome_iff_exists.1 (I.u2 _ mv).2.1
    rw [d] at g; rw [d'] at g'
    simp only [Option.map_some, g.1.1,
      ← fee_one hP r n ((I.pend _ _ b).2.2 _ k).1.ok.2.2.2.2.2.2.2.2.2.2 g.2 g'.2]; rfl
theorem rstep_block (hP : P.Ok) (I : RC P S R ω s C h a (view σ)) (nd : (C.pays.map (·.1)).Nodup) (b) : RS (.block b) := by
  simp only [stepT]
  refine .den (x := (SC).valid b ω C.L σ.box) ((Den.each (fun x => (decide (N5 P (Hω ω) (· ∈ a.B.v) (· ∈ a.B.s)
    (anchor P (Hω ω) ((fullChain P (C.L ++ [b])).take x.2.ℓ)) x.2), x.2.eff.tx (Hω ω))) _
      fun x _ => (Den.shw _).bind ((Den.shw _).bind (.pure ?_))).bind (.pure ?_)) ?_
  · rw [ev_anchor, txT, homω.h, ev_w]; rfl
  · rw [show σ.box = mb a.B from I.box]
    simp only [scheme, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq, decide_eq_decide, and_assoc,
      List.map_map, mb, Multiset.mem_coe]; rfl
  split
  swap; exact .of (.pure rfl) ⟨congrArg Prod.fst (if_neg ‹_›), by simp only [answer, if_neg ‹_›]; exact I.tock⟩
  rename_i hc
  obtain ⟨⟨he, -⟩, n6, -⟩ := of_decide_eq_true hc
  refine (DenS.needAll (fun x : Hd × NT U => !decide ((cmT x.2.N).ev ω ∈ C.L.flatMap leaves)) fun x _ => ?_).bind
    fun _ g2 => (den_enter _ _).bind ?_
  · exact (Den.memW _ _).bind (.pure rfl)
  rintro _ ⟨rfl, u, o⟩
  have hf : List.Forall₂ (fun y z => NR P S ω (C.K s) (C.L ++ [b]) (C.landed ++ (lands C a b).map (·.1)) (C.t + 1) y z ∧
      ¬ Old C.t C.landed y.1)
      ((lands C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT P ET (C.K s) h x.1 x.2 (p s))
      ((lands C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p =>
        (p s).made (C.K s) x.1 x.2 (C.L.length + 1)) := f2_flat _ fun x m => f2_flat _ fun p mp => by
    obtain ⟨nl, r, mr, r1, r2, hb⟩ := mem_lands m
    obtain ⟨k, -, e0, d, c, pl, eo⟩ := I.live _ _ (Option.mem_toList.1 mp)
    obtain ⟨v, -, e3⟩ := (I.pend _ _ k).2.2 _ c
    obtain ⟨-, e2, ℓ, c', d'⟩ := I.a1 r mr
    rw [r1] at c'; cases c.symm.trans c'
    replace v := v.dec d
    replace e3 : ({ e0 with dec := d } : Entry U T).q.w = _ := e3
    replace d' : r.2 = formR P S ω (({ e0 with dec := d } : Entry U T).ev ω) r.1 ℓ := d'
    generalize ({ e0 with dec := d } : Entry U T) = e at *
    rw [d'] at hb
    obtain ⟨Z, z, d1, d2, -⟩ := of_decide_eq_true hb
    have g2 := fun y i => g2 y (List.mem_flatMap.2 ⟨x, m, List.mem_flatMap.2 ⟨p, mp, i⟩⟩)
    have ol : x.1 ∈ C.landed ++ (lands C a b).map (·.1) := List.mem_append_right _ (List.mem_map_of_mem m)
    simp only [madeT, pl, Option.toList_some, List.flatMap_singleton, Side.made, Bool.not_eq_true', decide_eq_false_iff_not,
      ← zi_aux (fun o : Nat × Bool × (Nat ⊕ Nat) × Nat => o.2.1), List.filterMap_eq_flatMap_toList] at g2 ⊢
    refine .cons ⟨⟨rfl, rfl, by simp only [Entry.change, e3, Side.rest]; omega, good_new
      ((Nat.sub_le ..).trans v.ok.2.2.2.2.2.2.1) ((congrArg (fun q : Req T => EV q.pks) v.q).trans
        (payee_ev (S := S) (.addr (p s).w 0))) ?_ (g2 _ (.head _)), Nat.zero_le _, ol⟩, nl⟩ (f2_flat _ fun o i => ?_)
    · refine List.mem_flatMap.2 ⟨Z, z, List.mem_append_right _ ?_⟩
      rw [d2, homω.cm, homω.tri, eo.change, ← r2]; exact .head _
    · have g2 := fun y j => g2 y (.tail _ (List.mem_flatMap.2 ⟨o, i, j⟩))
      obtain ⟨pk, d, rs, ou⟩ := v.out (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 i).1)
      cases l : (C.K s).adr.lookup o.1.2.2.1; exact .nil
      simp only [l, ou, Option.getD_some] at g2 ⊢
      obtain ⟨q, g⟩ := ord_out (E := ET) d
      have : (tm P ET (rid ET e r.1.e 0 (.tg q false))).ev ω ∈ leaves b :=
        List.mem_flatMap.2 ⟨Z, z, List.mem_append_left _ (by
          rw [d1, formR, pairs_ev hP eo _ 0, List.map_map]; exact List.mem_map.2 ⟨q, List.mem_range.2 (ord_lt g), rfl⟩)⟩
      rw [rid_out g] at this
      exact .cons ⟨⟨rfl, rfl, rfl, good_new (v.ok.2.2.2.2.1 _ (List.mem_map_of_mem (List.mem_of_getElem? d)))
        (Option.some.inj (rs.symm.trans (I.adr _ _ l))) this (g2 _ (.head _)), idx_le l, ol⟩, nl⟩ .nil
  have gd : ∀ y ∈ (lands C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT P ET (C.K s) h x.1 x.2 (p s),
      ((∃ k, Good P S ω (C.L ++ [b]) y.2 k) ∧ y.2.k ≤ (adrs (C.K s) y.2.a).length) ∧ ¬ Old C.t C.landed y.1 := fun y m => by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, -, g⟩ := (f2_get hf).1 m; exact ⟨⟨⟨_, g.1.2.2.2.1⟩, g.1.2.2.2.2.1⟩, g.2⟩
  have J := I.grow (K' := (C.after P.E (.block b) (.joined (lands C a b))).K s) rfl rfl rfl rfl (fun _ _ => Good.app)
    (List.subset_append_left _ _) (hf.imp fun _ _ => And.left) (fun _ => .inl) he
  have pw := (made_nd (P := P) (S := S) (ω := ω) (s := s) (h := h) (K := C.K s) (ps := C.pays) (l := lands C a b) (by
    rw [List.Nodup, List.pairwise_map, lands, List.pairwise_filterMap]
    refine ((List.perm_insertionSort _ _).nodup_iff.2 (nd.filter _)).imp fun c x m y m' => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m'; exact c)).imp_of_mem
    (S := fun y x => Oth ω x y ∧ y.2.k ≤ (adrs (C.K s) y.2.a).length)
    fun m m' c => ⟨(o _ m' _ (List.mem_append_right _ m)).resolve_left c.symm, (gd _ m).1.2⟩
  refine .of (.pure rfl) ?_
  simp only [Done, answer, if_pos hc]
  generalize hl : List.filterMap (fun u => σ.ups.find? _) _ = l
  have le : l.map (fun x => (x.1.u, x.1.f)) = lands C a b := by
    rw [← hl, List.map_filterMap]; exact List.filterMap_congr fun u _ => lands_eq hP I he n6 u
  have lm : l ⊆ σ.ups := fun x m => by
    obtain ⟨u, -, e⟩ := List.mem_filterMap.1 (hl ▸ m); exact List.mem_of_find?_eq_some e
  refine ⟨congrArg _ le, ?_⟩
  suffices e : view _ = _ by rw [e]; exact J
  rw [← le, List.flatMap_map] at u o gd pw ⊢
  refine fold_st (St := fun ns σ' => view σ' = { view σ with took := ns.map (tk S ω) }) l h.notes σ
    (fun x m ns σ' st c1 c2 => ?_) (by rw [← I.took]) (fun x m y m' => ⟨(o x m y (List.mem_append_left _ m')).resolve_left
      fun e => (gd x m).2 (e ▸ (I.old m').2), (I.old m').1⟩) pw
  have gd := fun y i => And.intro (gd y (List.mem_flatMap.2 ⟨x, m, i⟩)).1 (u y (List.mem_flatMap.2 ⟨x, m, i⟩))
  simp only [land]
  cases mp : C.pays.lookup x.1.u with
  | none => simpa using st
  | some p =>
  obtain ⟨k, -, e0, d, c, pl, eo⟩ := I.live _ _ mp
  have v := ((I.pend _ _ k).2.2 _ c).1.dec d
  obtain ⟨-, e2, an, c', d'⟩ := I.u1 x (lm m)
  cases c.symm.trans c'
  replace d' : x.2 = madeR P S ω (({ e0 with dec := d } : Entry U T).ev ω) x.1 an := d'
  generalize ({ e0 with dec := d } : Entry U T) = e at *
  simp only [mp, madeT, pl, Option.toList_some, List.flatMap_singleton, List.filterMap_eq_flatMap_toList,
    List.pairwise_cons, List.forall_mem_cons, Option.elim] at c1 c2 gd ⊢
  have kp := (I.take (C := { C with L := C.L ++ [b] }) st gd.1.1.2 gd.1.1.1.choose_spec gd.1.2 he c1.1).2
  have rs : x.2.rest = (pkv S ω (p s).w 0, (e.change P ET x.1.f).map EV) := by
    rw [d', eo.change, pkv, ← payee_ev, ← show EV e.q.pks = _ from congrArg (fun q : Req T => EV q.pks) v.q]; rfl
  rw [rs, show x.2.ops = opsR S ω (e.ev ω) by rw [d']; rfl, zip_ops v eo, List.filter_map, List.foldl_map,
    List.append_cons ns _ (List.flatMap _ _)]
  refine fold_st (St := fun ns σ' => view σ' = { view σ with took := ns.map (tk S ω) }) _ _ _ (fun o i ns σ' st c3 _ => ?_) kp
    (fun z i => List.forall_mem_append.2 ⟨c1.2 z i, List.forall_mem_singleton.2 (c2.1 z i)⟩) c2.2
  have gd := fun y j => gd.2 y (List.mem_flatMap.2 ⟨o, i, j⟩)
  cases l : (C.K s).adr.lookup o.1.2.2.1
  · simpa using st
  have rs : σ'.res o.1.2.2.1 = _ := (congrArg (fun W : View U => resA W.adr o.1.2.2.1) st).trans (I.adr _ _ l)
  simp only [l, rs, Option.getD_some, Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.bind_some] at gd c3 ⊢
  exact (I.take (C := { C with L := C.L ++ [b] }) (y := (_, ⟨_, _, _⟩)) st gd.1.2 gd.1.1.choose_spec gd.2 he c3).2
end PrivacyGame.Recursive
