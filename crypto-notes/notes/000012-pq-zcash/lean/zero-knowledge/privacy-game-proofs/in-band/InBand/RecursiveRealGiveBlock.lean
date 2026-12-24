import InBand.RecursiveRealShowing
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
theorem RInv.good (I : RI K ps fs L ld τ h a V) {y} (m : y ∈ h.notes) : (y.2.N.map EV).pk = pkv S ω y.2.a y.2.k := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨z, -, g⟩ := (f2_get I.nts).1 m; exact g.2.2.2.1.pk
theorem f2_mem' {α β} {Q : α → β → Prop} {l l' x} (g : List.Forall₂ Q l l') (m : x ∈ l) : ∃ y ∈ l', Q x y := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨y, a, b⟩ := (f2_get g).1 m; exact ⟨y, List.mem_of_getElem? a, b⟩
variable (S ω) in
def St (V : View U) (ns : List (Hd × NT U)) (σ : Priv G) : Prop :=
  ∃ raw, view σ = { V with took := raw } ∧ List.Forall₂ (TK S ω V.tab) raw ns
variable (S ω) in
abbrev Nw (K : Book G) (y z : Hd × NT U) : Prop :=
  Oth ω y z ∧ z.2.k ≤ (adrs K z.2.a).length ∧ (z.2.N.map (Tm.ev ω)).pk = pkv S ω z.2.a z.2.k
theorem RInv.take (I : RI K ps fs L ld τ h a V) {ns} {y : Hd × NT U} {b} {x : Nat × Opn} (e : St S ω V ns σ)
    (k : y.2.k ≤ (adrs K y.2.a).length) (g : Good P S ω C.L y.2 b) (u : Unsp P S ω (fullChain P C.L) y.2) (r : Rules P (fullChain P C.L))
    (o : ∀ z ∈ ns, Nw S ω K y z) (x1 : pkOf x.1 = pkv S ω y.2.a y.2.k) (x2 : V.tab.res x.2 = some (y.2.N.map EV))
    (x3 : if x.2.1.isSome then y.2.k = 0 else x.2.2 ∈ C.L.flatten.flatMap (·.eff.memo) ∧ ∀ z ∈ V.tab.dec x.2.2, z.ek = ekOf x.1) :
    (σ.take SC ω C y.1 y.2.a x).1 = some (y.2.N.v, b) ∧ St S ω V (ns ++ [y]) (σ.take SC ω C y.1 y.2.a x).2 := by
  obtain ⟨raw, e, tk⟩ := e
  obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [y.2.a])
    (m := (SC).take x) (x := some (y.2.N.v, b)) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, e, I.idx k x1, I.wal,
        show σ.box.2 = V.tab from congrArg View.tab e, x2]
      rw [if_pos, show (ER).H = Hω ω from rfl, ← Good.cm g.pk, g.bn, Nat.add_sub_cancel_left]; rfl
      refine ⟨x3, k, g.v, g.accept u (rules_ep r), List.forall_mem_map.2 fun z m N n c => ?_⟩
      obtain ⟨m, d⟩ := List.mem_filter.1 m
      obtain ⟨z', mz, -, t1, -, t2⟩ := f2_mem' tk m
      cases t2.symm.trans n
      simp only [Prod.mk.injEq] at c
      replace d : z'.2.a = y.2.a := t1.symm.trans (of_decide_eq_true d)
      exact (o z' mz).1 ⟨d.symm, by
        rw [← I.idx k x1, ← d, I.idx (o z' mz).2.1 (x1.trans (g.pk.symm.trans (c.1.symm.trans (o z' mz).2.2)))], c.2.1.symm, c.2.2.symm⟩)
  refine ⟨e1, raw ++ [(y.1, y.2.a, x)], ?_, List.rel_append tk (.cons ⟨rfl, rfl, x1, x2⟩ .nil)⟩
  rw [show σ.box.1 = (view σ).box from rfl, show σ.box.2 = (view σ).tab from rfl, e] at e2
  simp only [Priv.take, e1, show σ.took = _ from congrArg View.took e]
  exact congrArg (fun W : View U => ({ W with took := raw ++ [(y.1, y.2.a, x)] } : View U)) e2
theorem RInv.grow (I : RI K ps fs L ld τ h a V) {K' : Book G} {L' ld' gv' new nb} (ha : K'.adr = K.adr) (hp : K'.pays = K.pays)
    (hv : K'.vers = K.vers) (hn : K'.notes = K.notes ++ nb) (hl : ∀ (x : NT U) b, Good P S ω L x b → Good P S ω L' x b)
    (ho : ld ⊆ ld') (hf : List.Forall₂ (NR P S ω K L' ld' (τ + 1)) new nb)
    (hg : ∀ y ∈ gv', y ∈ a.gv ∨ ∃ v w g, (K.adr.lookup (.inl v) = some w ∧ pkOf v = y.2.pk) ∧
      (g, ⟨w, (adrs K w).idxOf (.inl v) + 1, y.2.map .w⟩) ∈ new) (he : Rules P (fullChain P L')) {raw}
    (tk : List.Forall₂ (TK S ω V.tab) raw (h.notes ++ new)) :
    RI K' ps fs L' ld' (τ + 1) { h with notes := h.notes ++ new } { a with gv := gv' }
      { V with took := raw } := by
  refine RInv.tick (K := { K with notes := K.notes ++ nb }) ?_ ha hn hp hv le_rfl
  refine ⟨I.wal, I.w1, I.w2, I.box, tk, List.rel_append (I.nts.imp
    fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, hl _ _ d, e, f.mono (Nat.le_succ _) ho⟩) hf, I.adr, I.adr0, I.nd,
    fun u p b => ?_, I.live, I.live0, I.u1, fun y m => (I.u2 y m).imp_left Nat.lt_succ_of_lt, I.u3, I.a1, I.a2, fun y m =>
      (hg y m).elim (fun m => let ⟨v, w, g, a, b⟩ := I.gvn y m; ⟨v, w, g, a, List.mem_append_left _ b⟩)
      fun ⟨v, w, g, a, b⟩ => ⟨v, w, g, a, List.mem_append_right _ b⟩, he, I.tb.1, I.tb.2, I.tb.3, I.tb.4, I.tb.5⟩
  obtain ⟨c, d, e⟩ := I.pend u p b
  refine ⟨c, fun x m => ?_, fun z g => ⟨(e z g).1, (e z g).2.1.imp fun _ _ => look_app, by
    rw [rest_app (K := K) rfl d]; exact (e z g).2.2⟩⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (d x m); simp only [look_app g]; rfl
theorem RInv.old (I : RI K ps fs L ld τ h a V) {y} (m : y ∈ h.notes) : y.2.k ≤ (adrs K y.2.a).length ∧ Old τ ld y.1 := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨z, -, g⟩ := (f2_get I.nts).1 m; exact g.2.2.2.2
theorem give_fail (I : RC P S R ω s C h a (view σ)) {v x w} (wh : (C.K s).adr.lookup (.inl v) = some w)
    (n : ∀ N, σ.box.2.res x = some N → x.1 = none → x.2 ∈ C.L.flatten.flatMap (·.eff.memo) → (∀ z ∈ σ.box.2.dec x.2, z.ek = ekOf v) →
      N.pk = pkOf v → N.v ≤ P.M → Leaf (fullChain P C.L) ((N.tri (Hω ω)).cm (Hω ω)) →
      ∃ y ∈ h.notes, y.2.a = w ∧ (EV y.2.N.pk, EV y.2.N.rcm, EV y.2.N.ψ) = (N.pk, N.rcm, N.ψ)) :
    Done P S R ω s C σ (.give v x) (.fail, h, a) := by
  obtain ⟨_, ⟨⟩, pk, -⟩ := I.adr _ _ wh
  obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [w])
    (m := (SC).take (v, x)) (x := none) (B := σ.box) (by
      simp only [scheme, List.map_cons, List.head?_cons, Option.bind_some, View.held, I.idx (idx_le wh) pk, I.wal]
      cases e : σ.box.2.res x; rfl
      rw [Option.bind_some, if_neg]
      rintro ⟨c0, -, c1, ⟨c2, c3, -⟩, c4⟩
      split at c0; cases c0
      obtain ⟨y, m, b, c⟩ := n _ e (by simp_all) c0.1 c0.2 (c2.trans pk.symm) c1 (Good.cm (x := ⟨w, _, Note.map .w _⟩) c2 ▸ c3)
      obtain ⟨z, mz, -, t1, -, t2⟩ := f2_mem' I.took.flip m
      exact c4 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨mz, decide_eq_true (t1.trans b)⟩)) _ t2 c)
  refine ⟨by simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1], ?_⟩
  have : view (answer P.E SC ω s C σ (.give v x)).2 = view σ := by
    refine Eq.trans ?_ e2; simp only [answer, wh, Option.elim, Prod.map, Priv.take, e1, id]; simp [view, Priv.run]
  rw [this]; exact I.tock
theorem rgive (I : RC P S R ω s C h a (view σ)) {v c x w} (wh : (C.K s).adr.lookup (.inl v) = some w)
    (x2 : σ.box.2.res (none, c) = some x) (x3 : c ∈ C.L.flatten.flatMap (·.eff.memo) ∧ ∀ z ∈ σ.box.2.dec c, z.ek = ekOf v) :
    DenS ω t (giveT P s t ET C h a v x) (Done P S R ω s C σ (.give v (none, c))) := by
  obtain ⟨_, ⟨⟩, pk, -⟩ := I.adr _ _ wh
  simp only [giveT, wh]
  refine .den (x := ω (.call .own [x.rcm, x.pk])) (fun _ => rfl) (.den (x := (x.tri (Hω ω)).cm (Hω ω)) (fun _ => rfl) ?_)
  split
  · rename_i c
    obtain ⟨c0, c1, c2, -⟩ := c
    refine (den_enter _ _).bind ?_
    rintro _ ⟨rfl, u, o⟩
    have b := born_pad c2
    have g : Good P S ω C.L ⟨w, (adrs (C.K s) w).idxOf (.inl v) + 1, x.map .w⟩
        (born (fullChain P C.L) ((x.tri (Hω ω)).cm (Hω ω)) - P.L) := ⟨c1, c0.trans pk, by
      rw [Good.cm (x := ⟨w, _, x.map .w⟩) (c0.trans pk)]; exact (Nat.add_sub_cancel' b.1.le).symm, by rw [fullChain_len] at b; omega⟩
    obtain ⟨e, raw, e', tk⟩ := I.take (σ := σ) (y := (.given C.t, ⟨w, _, x.map .w⟩)) (x := (v, none, c)) ⟨_, rfl, I.took⟩ (idx_le wh) g
      (u _ (.head _)) I.rules (fun z m => ⟨(o _ (.head _) z (List.mem_append_left _ m)).resolve_left fun e => Nat.lt_irrefl _
        (show Old C.t C.landed (.given _) from (show Hd.given C.t = z.1 from e) ▸ (I.old m).2), (I.old m).1, I.good m⟩) pk x2 x3
    refine .of (.pure rfl) ⟨by simp only [answer, wh, Option.elim, Prod.map]; erw [e]; rfl, ?_⟩
    simp only [answer, wh, Option.elim, Prod.map, id]
    erw [e']
    exact I.grow (by rfl) (by rfl) (by rfl) (by rfl) (fun _ _ => id) (fun _ => id) (by
        rw [wh]; exact .cons ⟨rfl, rfl, rfl, g, idx_le wh, Nat.lt_succ_self _⟩ .nil)
      (fun y m => (List.mem_append.1 m).imp_right fun m => by
        cases List.mem_singleton.1 m; exact ⟨v, w, _, ⟨wh, c0.symm⟩, .head _⟩) I.rules tk
  · rename_i c
    refine .of (.pure rfl) (give_fail I wh fun N e _ _ _ c0 c1 c2 => ?_)
    cases x2.symm.trans e
    by_contra n
    refine c ⟨c0, c1, c2, fun y m q => ?_⟩
    obtain ⟨v', w', g, d, f⟩ := I.gvn y m
    cases I.tb.pki _ (look_mem wh) _ (look_mem d.1) _ rfl _ rfl (c0.symm.trans ((Prod.mk.inj q).1.symm.trans d.2.symm))
    cases wh.symm.trans d.1
    exact n ⟨_, f, rfl, q⟩
theorem den_dead (v c x) : ∃ b, Den ω (deadT P s ET C h v c x) b ∧ (b → name U ω 2 x.1 x.2 = c → ∃ e, h.plans.lookup x.1 = some e ∧
    ∀ N ∈ e.out ET x.2, EV N.pk = pkOf v → EV (cmT N) ∈ C.L.flatMap leaves → ∃ y ∈ h.notes, (C.K s).adr.lookup (.inl v) = some y.2.a ∧
      (EV y.2.N.pk, EV y.2.N.rcm, EV y.2.N.ψ) = (EV N.pk, EV N.rcm, EV N.ψ)) := by
  unfold deadT
  by_cases g : name U ω 2 x.1 x.2 = c
  swap; exact ⟨true, (Den.eqT _ _).bind (by rw [if_neg (by exact fun e => g (of_decide_eq_true e))]; exact .pure rfl), fun _ => (absurd · g)⟩
  have : ∀ {m m' : M Bool} {b}, Den ω m b → Den ω (eqT (nmT P ET 2 x.1 x.2) (.w c) >>= fun b => if b then m else m') b :=
    fun d => (Den.eqT _ _).bind (by rw [if_pos (decide_eq_true (by exact g))]; exact d)
  cases h.plans.lookup x.1; exact ⟨false, this (.pure rfl), nofun⟩
  simp only [Option.elim, Option.some.injEq, exists_eq_left']
  cases Entry.out ET _ x.2; exact ⟨true, this (.pure rfl), nofun⟩
  rename_i N
  refine ⟨_, this ((Den.eqT _ _).bind ((Den.memW _ _).bind (Den.bind (Den.each (fun y => (C.K s).adr.lookup (.inl v) = some y.2.a &&
    EV y.2.N.pk = EV N.pk && EV y.2.N.rcm = EV N.rcm && EV y.2.N.ψ = EV N.ψ) _ fun y _ => ?_) (.pure rfl)))), ?_⟩
  · exact (Den.eqT _ _).bind ((Den.eqT _ _).bind ((Den.eqT _ _).bind (.pure rfl)))
  rintro b - _ ⟨⟩ c1 c2
  simpa [c1, c2, Tm.ev, and_assoc] using b
theorem den_known (I : RC P S R ω s C h a (view σ)) : DenS ω t (each (openT P s t ET C.toHist h) (C.pays.map (·.1))) fun os =>
    ∀ x z, (known a.enc os.flatten).find? (·.c = x) = some z → ∃ z', σ.box.2.dec x = some z' ∧ z'.N = z.N ∧ z'.ek = z.ek ∧ z'.txt = z.txt := by
  refine (DenS.each (Q := fun u b => ∀ o ∈ b, pkOf o.2.1.1 ≠ 0 →
    ∃ z, σ.box.2.dec o.2.2.2 = some z ∧ o.2.2.1 = some (z.N, z.txt) ∧ z.ek = ekOf o.2.1.1) _ fun u m => ?_).imp fun os ho x z e => ?_
  · obtain ⟨p, b⟩ := look_some m
    obtain ⟨k, c, e, d, f, g, eo⟩ := I.live _ _ b
    have sv := ((I.pend _ _ k).2.2 e f).1.dec d
    refine (den_open b g sv eo c).imp fun l pm o mo nz => ?_
    have := pm.subset mo
    simp only [openR, zip_ops sv eo, List.mem_filterMap, List.mem_map, Option.map_eq_some_iff] at this
    obtain ⟨_, ⟨⟨⟨_, _, _, _⟩, j⟩, m, rfl⟩, ⟨_, _⟩, e1, rfl⟩ := this
    have g := List.mem_zipIdx_iff_getElem?.1 m
    have g' := opn_out e1; rw [oi_out g, g] at g'; cases g'
    obtain ⟨y, o1, ⟨_, ⟨⟩, o2⟩, o3⟩ := sv.out g
    have l : j < e.q.text.length := sv.tx.symm ▸ (sv.rm _ m).resolve_right fun c => nz (c.2 _ rfl)
    obtain ⟨z, z1, z2, p', _, _, k', g', z3, z4, z5⟩ := I.tb.dec f l (List.getElem?_eq_some_iff.1 o1).1
    cases k.symm.trans k'; cases g.symm.trans g'; cases z3
    simp only [o3, Option.getD_some, if_neg (show (Note.map EV (outN S ω _ y _ _)).pk ≠ 0 from o2 ▸ nz)]
    erw [← eo.out, o3] at z2
    exact ⟨z, z1, by rw [z5, ← Option.some.inj z2], z4⟩
  rw [known, List.find?_append, Option.or_eq_some_iff] at e
  rcases e with e | ⟨-, e⟩
  · exact ⟨z, by rw [Tab.dec, List.find?_append, show σ.box.2.1 = a.enc from I.tb.enc, e]; rfl, rfl, rfl, rfl⟩
  have := List.find?_some e
  obtain ⟨o, m, g⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some e)
  obtain ⟨l, ml, m⟩ := List.mem_flatten.1 m
  obtain ⟨u, -, f⟩ := f2_mem' ho.flip ml
  split at g; cases g
  obtain ⟨z', z1, z2, z3⟩ := f o m ‹_›
  rw [z2] at g; cases g
  exact ⟨z', (show o.2.2.2 = x from of_decide_eq_true this) ▸ z1, rfl, z3, rfl⟩
theorem den_lock (k c x) : ∃ b, Den ω (lockT P s ET C k c x) b ∧ (b → name U ω 2 x.1 x.2 = c → ∃ p, C.pays.lookup x.1 = some p ∧
    ∀ o ∈ (p s).outs[x.2]?, o.2.2.1.getLeft?.any (pkOf · = 0) ∨ ∃ w, (C.K s).adr.lookup o.2.2.1 = some w ∧ ∀ i < 8, name U ω 1 w i ≠ k) := by
  unfold lockT
  by_cases g : name U ω 2 x.1 x.2 = c
  swap; exact ⟨true, (Den.eqT _ _).bind (by rw [if_neg (by exact fun e => g (of_decide_eq_true e))]; exact .pure rfl), fun _ => (absurd · g)⟩
  have : ∀ {m m' : M Bool} {b}, Den ω m b → Den ω (eqT (nmT P ET 2 x.1 x.2) (.w c) >>= fun b => if b then m else m') b :=
    fun d => (Den.eqT _ _).bind (by rw [if_pos (decide_eq_true (by exact g))]; exact d)
  cases C.pays.lookup x.1; exact ⟨false, this (.pure rfl), nofun⟩
  simp only [Option.elim_some, Option.some.injEq, exists_eq_left']
  rename_i p
  cases (p s).outs[x.2]?; exact ⟨true, this (.pure rfl), nofun⟩
  simp only [Option.elim_some, Option.mem_def, Option.some.injEq, forall_eq']
  split; exact ⟨true, this (.pure rfl), fun _ _ => .inl ‹_›⟩
  cases (C.K s).adr.lookup _; exact ⟨false, this (.pure rfl), nofun⟩
  rename_i w
  exact ⟨_, this (Den.bind (Den.each (fun i => decide (name U ω 1 w i = k)) _ fun _ _ => .eqT _ _) (.pure rfl)), fun b _ =>
    .inr ⟨w, rfl, by simpa using b⟩⟩
theorem den_dec (I : RC P S R ω s C h a (view σ)) (d c) :
    DenS ω t (opnT P s t ET C h a d c) (· = rd (Hω ω .key [d, 5]) (σ.box.2.dec c)) := by
  refine (den_known I).bind fun os ho => .den (x := Hω ω .key [d, 5]) (fun _ => rfl) ?_
  generalize Hω ω .key [d, 5] = k
  cases e : (known a.enc os.flatten).find? _ with
  | some z =>
    obtain ⟨z', z1, z2, z3, z4⟩ := ho _ _ e
    refine .of (.pure rfl) ?_
    simp only [rd, z1, Option.filter_some, z3]; split; exacts [by simp only [Option.elim_some, z2, z4], rfl]
  | none =>
    refine (DenS.needAll (fun y => (den_lock (P := P) (S := S) (ω := ω) (s := s) (C := C) k c y).choose)
      fun y _ => (den_lock k c y).choose_spec.1).bind fun _ g => .of (.pure rfl) ?_
    cases z1 : σ.box.2.dec c; rfl
    rename_i z
    have zc : z.c = c := by have := List.find?_some z1; exact of_decide_eq_true this
    obtain ⟨u, e0, j, f, l, b, -, p', o, x, k1, o1, r1, ek, -⟩ := I.tb.hid z ((List.mem_append.1 (List.mem_of_find?_eq_some z1)).resolve_left
      fun m => List.find?_eq_none.1 e z (List.mem_append_left _ (I.tb.enc ▸ m)) (decide_eq_true zc))
    obtain ⟨p, lp, d⟩ := (den_lock k c (u, j)).choose_spec.2 (g _ (mem_cells f l)) (b.symm.trans zc)
    cases (I.live _ _ lp).1.symm.trans k1
    rw [rd, Option.filter_some, if_neg]; rfl
    intro q; obtain ⟨q1, q2⟩ := of_decide_eq_true q
    rcases d o o1 with d | ⟨w, d1, d2⟩
    · obtain ⟨y, y1, y2⟩ := (Option.any_eq_true ..).1 d
      rw [Sum.getLeft?_eq_some_iff.1 y1] at r1; cases r1
      exact q2 (q1.symm.trans (ek.trans (if_pos (of_decide_eq_true y2))))
    · obtain ⟨_, a1, -, i, li, a2⟩ := I.adr _ _ d1; cases r1.symm.trans a1
      exact a2.elim (fun a2 => d2 i li (a2.symm.trans (ek.symm.trans q1))) fun a2 => q2 (q1.symm.trans (ek.trans a2))
theorem rstep_give (I : RC P S R ω s C h a (view σ)) {v x w} (wh : (C.K s).adr.lookup (.inl v) = some w) :
    RS (.give v x) := by
  simp only [stepT]
  refine (den_known I).bind fun os ho => ?_
  split
  · exact .of (.pure rfl) (give_fail I wh fun _ _ a b => by simp_all)
  rename_i c
  obtain ⟨_ | _, x⟩ := x; swap; simp at c
  replace c := not_not.1 (not_or.1 c).2
  have en : σ.box.2.1 = a.enc := I.tb.enc
  cases e : (known a.enc os.flatten).find? _ with
  | some z =>
    obtain ⟨z', z1, z2, z3, -⟩ := ho _ _ e
    simp only [Option.elim]; split
    · exact rgive I wh (by rw [Tab.res, z1, ← z2]; rfl) ⟨c, fun _ m => by cases z1.symm.trans m; exact z3.trans ‹_›⟩
    · exact .of (.pure rfl) (give_fail I wh fun _ _ _ _ b => absurd (z3.symm.trans (b _ z1)) ‹_›)
  | none =>
    refine (DenS.needAll (fun y => (den_dead (P := P) (S := S) (ω := ω) (s := s) (C := C) (h := h) v x y).choose)
      fun y _ => (den_dead v x y).choose_spec.1).bind fun _ g => .of (.pure rfl) (give_fail I wh fun N r _ _ _ c0 _ c2 => ?_)
    obtain ⟨z, z1, rfl⟩ := Option.map_eq_some_iff.1 r
    have zc : z.c = x := by have := List.find?_some z1; exact of_decide_eq_true this
    obtain ⟨u, e0, k, f, l, b, o, -⟩ := I.tb.hid z ((List.mem_append.1 (List.mem_of_find?_eq_some z1)).resolve_left fun m =>
      List.find?_eq_none.1 e z (List.mem_append_left _ (en ▸ m)) (decide_eq_true zc))
    obtain ⟨e1, pl, d⟩ := (den_dead v x (u, k)).choose_spec.2 (g _ (mem_cells f l)) (b.symm.trans zc)
    cases lp : C.pays.lookup u; cases (I.live0 _ lp).symm.trans pl
    obtain ⟨-, -, e2, d2, f', pl', eo⟩ := I.live _ _ lp
    cases f.symm.trans f'; cases pl.symm.trans pl'
    obtain ⟨N, n1, n2⟩ := Option.map_eq_some_iff.1 ((eo.out k).trans o)
    rw [← n2] at c0 c2 ⊢
    obtain ⟨y, m, y1, y2⟩ := d N n1 c0 (by
      rw [homω.cm, homω.tri]; obtain ⟨b, m, c2⟩ := c2
      rcases List.mem_append.1 m with m | m
      exacts [by rw [List.eq_of_mem_replicate m] at c2; exact absurd c2 List.not_mem_nil, List.mem_flatMap.2 ⟨b, m, c2⟩])
    exact ⟨y, m, Option.some.inj (y1.symm.trans wh), y2⟩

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
  refine .den (x := (SC).valid b ω C.L σ.box) ((Den.each (fun x => (decide (HeldProofs P (Hω ω) (· ∈ a.B.v) (· ∈ a.B.s)
    (anchor P (Hω ω) ((fullChain P (C.L ++ [b])).take x.2.ℓ)) x.2), x.2.eff.tx (Hω ω))) _
      fun x _ => (Den.shw _).bind ((Den.shw _).bind (.pure ?_))).bind (.pure ?_)) ?_
  · rw [ev_anchor, txT, homω.h, ev_w]; rfl
  · simp only [scheme, show σ.box.1 = mb a.B from I.box, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq, decide_eq_decide, and_assoc,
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
      obtain ⟨pk, d, ⟨_, rs, rs'⟩, ou⟩ := v.out (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 i).1)
      cases l : (C.K s).adr.lookup o.1.2.2.1; exact .nil
      simp only [l, ou, Option.getD_some] at g2 ⊢
      obtain ⟨q, g⟩ := ord_out (E := ET) d
      have : (tm P ET (rid ET e r.1.e 0 (.tg q false))).ev ω ∈ leaves b :=
        List.mem_flatMap.2 ⟨Z, z, List.mem_append_left _ (by
          rw [d1, formR, pairs_ev hP eo _ 0, List.map_map]; exact List.mem_map.2 ⟨q, List.mem_range.2 (ord_lt g), rfl⟩)⟩
      rw [rid_out g] at this
      obtain ⟨_, a1, a2, -⟩ := I.adr _ _ l; cases rs.symm.trans a1
      exact .cons ⟨⟨rfl, rfl, rfl, good_new (v.ok.2.2.2.2.1 _ (List.mem_map_of_mem (List.mem_of_getElem? d)))
        (rs'.symm.trans a2) this (g2 _ (.head _)), idx_le l, ol⟩, nl⟩ .nil
  have gd : ∀ y ∈ (lands C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT P ET (C.K s) h x.1 x.2 (p s),
      ((∃ k, Good P S ω (C.L ++ [b]) y.2 k) ∧ y.2.k ≤ (adrs (C.K s) y.2.a).length) ∧ ¬ Old C.t C.landed y.1 := fun y m => by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, -, g⟩ := (f2_get hf).1 m; exact ⟨⟨⟨_, g.1.2.2.2.1⟩, g.1.2.2.2.2.1⟩, g.2⟩
  have J := fun raw => I.grow (raw := raw) (K' := (C.after P.E (.block b) (.joined (lands C a b))).K s) rfl rfl rfl rfl (fun _ _ => Good.app)
    (List.subset_append_left _ _) (hf.imp fun _ _ => And.left) (fun _ => .inl) he
  have pw := (made_nd (P := P) (S := S) (ω := ω) (s := s) (h := h) (K := C.K s) (ps := C.pays) (l := lands C a b) (by
    rw [List.Nodup, List.pairwise_map, lands, List.pairwise_filterMap]
    refine ((List.perm_insertionSort _ _).nodup_iff.2 (nd.filter _)).imp fun c x m y m' => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m'; exact c)).imp_of_mem
    (S := fun y x => Nw S ω (C.K s) x y)
    fun m m' c => ⟨(o _ m' _ (List.mem_append_right _ m)).resolve_left c.symm, (gd _ m).1.2, (gd _ m).1.1.choose_spec.pk⟩
  refine .of (.pure rfl) ?_
  simp only [Done, answer, if_pos hc]
  generalize hl : List.filterMap (fun u => σ.ups.find? _) _ = l
  have le : l.map (fun x => (x.1.u, x.1.f)) = lands C a b := by
    rw [← hl, List.map_filterMap]; exact List.filterMap_congr fun u _ => lands_eq hP I he n6 u
  have lm : ∀ x ∈ l, x ∈ σ.ups ∧ holds b x.2.up.1 := fun x m => by
    obtain ⟨u, -, e⟩ := List.mem_filterMap.1 (hl ▸ m); have := List.find?_some e
    exact ⟨List.mem_of_find?_eq_some e, (Bool.and_eq_true_iff.1 this).2⟩
  refine ⟨congrArg _ le, ?_⟩
  suffices e : St S ω (view σ) _ _ by obtain ⟨raw, e, tk⟩ := e; rw [e]; exact J raw tk
  rw [← le, List.flatMap_map] at u o gd pw ⊢
  refine fold_st (St := St S ω (view σ)) l h.notes σ
    (fun x m ns σ' st c1 c2 => ?_) ⟨_, rfl, I.took⟩ (fun x m y m' => ⟨(o x m y (List.mem_append_left _ m')).resolve_left
      fun e => (gd x m).2 (e ▸ (I.old m').2), (I.old m').1, I.good m'⟩) pw
  have gd := fun y i => And.intro (gd y (List.mem_flatMap.2 ⟨x, m, i⟩)).1 (u y (List.mem_flatMap.2 ⟨x, m, i⟩))
  simp only [land]
  cases mp : C.pays.lookup x.1.u with
  | none => simpa using st
  | some p =>
  obtain ⟨k, -, e0, d, c, pl, eo⟩ := I.live _ _ mp
  have v := ((I.pend _ _ k).2.2 _ c).1.dec d
  obtain ⟨-, e2, an, c', d'⟩ := I.u1 x (lm x m).1
  cases c.symm.trans c'
  have dc : ∀ j < e0.q.text.length, j < e0.q.outs.length → ∃ z, σ.box.2.dec (name U ω 2 x.1.u j) = some z ∧
    Opens S ω (C.K s) σ.adr x.1.u { e0 with dec := d } j z := fun j => I.tb.dec c
  rw [show e0.q = ({ e0 with dec := d } : Entry U T).q from rfl] at dc
  replace d' : x.2 = madeR P S ω (({ e0 with dec := d } : Entry U T).ev ω) x.1 an := d'
  generalize ({ e0 with dec := d } : Entry U T) = e at *
  simp only [mp, madeT, pl, Option.toList_some, List.flatMap_singleton, List.filterMap_eq_flatMap_toList,
    List.pairwise_cons, List.forall_mem_cons, Option.elim] at c1 c2 gd ⊢
  have kp := (I.take (C := { C with L := C.L ++ [b] }) (x := x.2.rest) st gd.1.1.2 gd.1.1.1.choose_spec gd.1.2 he c1.1
    (by rw [d', pkv, ← payee_ev, ← show EV e.q.pks = _ from congrArg (fun q : Req T => EV q.pks) v.q]; exact pk_adr ..)
    (by rw [d', eo.change]; rfl) (by rw [d']; rfl)).2
  obtain ⟨Z, mz, -, -, -, -, -, zm⟩ := of_decide_eq_true (lm x m).2
  rw [show (p s).outs.zip x.2.plc = (p s).outs.zipIdx.map fun o => (o.1, none, name U ω 2 x.1.u o.2) by
    rw [d', madeR, show (e.ev ω).q.outs.length = (p s).outs.length by simp [Entry.ev, Req.map, v.outs.length_eq],
      List.zip_map_right, List.range_eq_range', List.zipIdx_eq_zip_range']; rfl, List.filter_map, List.foldl_map,
    List.append_cons ns _ (List.flatMap _ _)]
  refine fold_st (St := St S ω (view σ)) _ _ _ (fun o i ns σ' st c3 _ => ?_) kp
    (fun z i => List.forall_mem_append.2 ⟨c1.2 z i, List.forall_mem_singleton.2 (c2.1 z i)⟩) c2.2
  have gd := fun y j => gd.2 y (List.mem_flatMap.2 ⟨o, i, j⟩)
  cases l : (C.K s).adr.lookup o.1.2.2.1
  · simpa using st
  obtain ⟨y, a1, a2, -⟩ := I.adr _ _ l
  have rs : σ'.res o.1.2.2.1 = _ := (congrArg (fun W : View U => resA W.adr o.1.2.2.1) st.choose_spec.1).trans a1
  have g := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 i).1
  obtain ⟨_, o1, -, o3⟩ := v.out g
  have lt : o.2 < e.q.text.length := v.tx.symm ▸
    (v.rm _ (List.mem_filter.1 i).1).resolve_right fun c => by simpa [c.1] using (List.mem_filter.1 i).2
  obtain ⟨z, z1, z2, p', _, _, k', g', z3, z4, -⟩ := dc _ lt (List.getElem?_eq_some_iff.1 o1).1
  cases k.symm.trans k'; cases g.symm.trans g'; cases a1.symm.trans z3
  simp only [l, rs, Option.getD_some, Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.bind_some] at gd c3 ⊢
  exact (I.take (C := { C with L := C.L ++ [b] }) (y := (_, ⟨_, _, _⟩)) (x := (y, none, name U ω 2 x.1.u o.2)) st gd.1.2 gd.1.1.choose_spec gd.2 he c3 a2
    ((congrArg (Option.map Ct.N) z1).trans (by rw [← eo.out, o3] at z2; rw [o3]; exact z2.symm))
    ⟨List.mem_flatMap.2 ⟨Z, by simp [mz], by
      rw [zm, d']; exact (List.mem_insertionSort _).2 (List.mem_map_of_mem (List.mem_range.2 lt))⟩,
      fun _ m => by cases z1.symm.trans m; exact z4⟩).2
end PrivacyGame.Recursive
