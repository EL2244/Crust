import Proof.LedgerDefinitions
/-! Named notes on a witnessed chain: supply and double use. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam CompiledCircuits List
variable {c : Cfg} {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (LedgerRules.Safe.Call W4)} {Sg : W4 × W4 → Prop} {ca : Blks} {Z : List (WB W4)} {z : WB W4} {n n' : Note} {a : AP W4}
theorem ch_len : (toChain ca).len = ca.length := by cases ca <;> rfl
theorem ch_bodies : ∀ ca : Blks, Forall₂ (fun b y => b = toBody b.t y) (toChain ca).bodies (bodies (ca.map (·.1)))
  | [] => .nil
  | l :: r => by rw [bc]; exact rel_append (ch_bodies r) (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 fun _ _ => rfl)))
theorem ch_map {α} {f : Body → α} {g} (h : ∀ t, ∀ y ∈ bodies (ca.map (·.1)), f (toBody t y) = g y) : (toChain ca).bodies.map f = (bodies (ca.map (·.1))).map g := by
  have := ch_bodies ca; generalize (toChain ca).bodies = l, bodies _ = m at *
  induction this with
  | nil => rfl
  | cons e _ ih => rw [map_cons, e, h _ _ (.head _), ih fun t y m => h t y (.tail _ m)]; rfl
theorem ch_mints : ∀ ca : Blks, (toChain ca).mints.map (·.2) = (mints ca).map fun m => (ofW (.ofNat m.1), ofW m.2.1, m.2.2.toNat)
  | [] => rfl
  | l :: r => by have := ch_mints r; simp only [toChain, mints, map_append, reverse_cons, flatMap_append, flatMap_singleton, map_map] at this ⊢; rw [this]; rfl
theorem ch_pool : (toChain ca).pool = counter ca := by
  have := congrArg (map (·.2.2)) (ch_mints ca); simp only [map_map, Function.comp_def] at this
  rw [Chain.pool, counter, this, ch_map fun t y _ => ?_]; have := y.vbal.toNat_lt; simp only [toBody, toInt, Int.bmod_def]; split <;> split <;> omega
theorem Wired.cm (w : Wired c o P Hs F) (k p v) : toW (ReadStatement.H c 5 [k, p, ReadStatement.num v]) = cmOf (LedgerRules.ChainCircuits.val o) (toW k) (toW p) (.ofNat v) := (w.h _).trans (by rw [cmOf, w.n]; rfl)
theorem Wired.leaves (w : Wired c o P Hs F) : ((toChain ca).leaves c).map toW ~ leafs o ca := by
  have := congrArg (map fun m => toW (ReadStatement.H c 5 [m.2.1, ReadStatement.H c 39 [m.1], ReadStatement.num m.2.2])) (ch_mints ca); simp only [map_map, Function.comp_def] at this
  rw [Chain.leaves, map_append, map_map, Function.comp_def, this, map_flatMap, flatMap_def, ch_map (g := fun y => y.cmF :: y.pairs.map (·.1)) fun t y _ => by simp [toBody]]
  refine .trans (.append (flatMap_def ▸ Perm.flatMap_left _ fun y _ => (perm_append_singleton ..).symm) (.of_eq (map_congr_left fun m _ => ?_))) leafs_perm.symm
  rw [w.cm, w.h (t := 39) [_], mintCm, mintPsi, w.nat]; simp
variable (c F Sg D ca Z) in
structure Wd : Prop where
  w : Wired c o P Hs F
  x : Cx o P D
  eb : Z.map (·.b) = bodies (ca.map (·.1))
  H : F.Ok Sg D (leavesM (ca.map (mb o))) (viewsM o P (ca.map (mb o))) Z (mkM o P ca)
  L : F.Ledger Z (mkM o P ca)
def Note.pk (o : LedgerRules.Ops W4) (n : Note) := o.H DomainTagNumber.pk [toW n.ak, o.H DomainTagNumber.nk [toW n.nk]]
def Note.key (o : LedgerRules.Ops W4) (n : Note) := o.H DomainTagNumber.mk [toW n.nk, toW n.ak, toW n.rcm, toW n.psi]
variable (c D ca n) in
/-- a named note: its messages and names are listed -/
def Nd : Prop := n.v < 2 ^ 64 ∧ (n.msgs c ++ (range (ca.length / 2 ^ c.lgE + 2)).map (n.nfm c)).map toC ⊆ D
/-- the action spends n, at some value -/
def Is (a : AP W4) (n : Note) : Prop := a.p.sp = true ∧ a.p.x = toW n.nk ∧ a.p.o = toW n.ak ∧ a.p.t = toW n.rcm ∧ a.p.f = toW n.psi
namespace Wd
variable (s : Wd c F D Sg ca Z)
include s
theorem at' {i : ℕ} {b} (h : (toChain ca).bodies[i]? = some b) : ∃ z : WB W4, Z[i]? = some z ∧ b = toBody b.t z.b := by
  have f := ch_bodies ca; rw [← s.eb, forall₂_map_right_iff] at f; obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨_, getElem?_eq_getElem (f.length_eq ▸ l), f.get l (f.length_eq ▸ l)⟩
theorem mem {b} (h : b ∈ (toChain ca).bodies) : ∃ z ∈ Z, b = toBody b.t z.b := have ⟨_, h⟩ := getElem?_of_mem h; (s.at' h).imp fun _ u => ⟨mem_of_getElem? u.1, u.2⟩
theorem of (m : z ∈ Z) : ∃ t, toBody t z.b ∈ (toChain ca).bodies := by
  have f := ch_bodies ca; rw [← s.eb, forall₂_map_right_iff] at f; obtain ⟨i, l, rfl⟩ := getElem_of_mem m
  exact ⟨_, f.get (f.length_eq ▸ l) l ▸ get_mem ..⟩
theorem leaf {y} : y ∈ (toChain ca).leaves c ↔ toW y ∈ leafs o ca := by rw [← s.w.leaves.mem_iff, mem_map_of_injective fun _ _ => toW_inj]
theorem cm (n : Note) : toW (n.cm c) = cmOf (LedgerRules.ChainCircuits.val o) (o.H DomainTagNumber.k [toW n.rcm, n.pk o]) (toW n.psi) (.ofNat n.v) := (s.w.cm ..).trans (by rw [s.w.h (t := 4) [_, _], map_cons, map_cons, s.w.h (t := 3) [_, _], map_cons, map_cons, s.w.h (t := 2) [_]]; rfl)
theorem nf (n : Note) (e) : toW (n.nf c e) = Hs.Nf (LedgerRules.ChainCircuits.val o) (n.key o) (.ofNat e) := by rw [(s.w.nf ..).1, s.w.z, s.w.n, Note.nf, Note.nfm, s.w.h (t := 7) [_, _, _], map_cons, s.w.h (t := 6) [_, _, _, _]]; rfl
/-- action i of a body, in its group -/
theorem cell (m : z ∈ Z) {i g} (h : z.b.pairs[i]? = some g) : i / 4 < z.c ∧ ∃ p, (z.vw (i / 4)).pos[i % 4]? = some p ∧ ⟨g, (z.vw (i / 4)).rho, p⟩ ∈ z.cell o (F.at' z.t) (i / 4) := by
  have b := (s.H.body z m).1; have k := (b.cells (cx s.x _)).2.1; have C := s.w.C z.t; have := (List.getElem?_eq_some_iff.1 h).1; rw [b.count.2.2.1] at this
  have l : i / 4 < z.c := by rw [C] at k; omega
  have q := getElem?_eq_getElem (l := (z.vw (i / 4)).pos) (i := i % 4) (by rw [b.plen l, C]; omega)
  refine ⟨l, _, q, mem_filterMap.2 ⟨((true, g), _), mem_of_getElem? (getElem?_zip_eq_some.2 ⟨?_, q⟩), rfl⟩⟩
  simp only [WB.x, LedgerRules.ChainCircuits.Body.vpub, C, getElem?_map, getElem?_range (Nat.mod_lt i (by decide : 0 < 4)), Option.map_some, Nat.div_add_mod', h]
section
variable (d : Nd c D ca n)
include d
theorem calls : [cmC o (o.H DomainTagNumber.k [toW n.rcm, n.pk o]) (toW n.psi) (.ofNat n.v), (DomainTagNumber.k, [toW n.rcm, n.pk o]), (DomainTagNumber.pk, [toW n.ak, o.H DomainTagNumber.nk [toW n.nk]]), (DomainTagNumber.nk, [toW n.nk]), (DomainTagNumber.mk, [toW n.nk, toW n.ak, toW n.rcm, toW n.psi])] ⊆ D := by
  have := (append_subset.1 (map_append ▸ d.2)).1
  simp only [Note.msgs, toC, map_cons, map_nil, s.w.h (t := 4) [_, _], s.w.h (t := 3) [_, _], s.w.h (t := 2) [_], ← s.w.n] at this; exact this
theorem cmT : Tag o D DomainTagNumber.cm (toW (n.cm c)) := ⟨_, s.calls d (.head _), s.cm n⟩
theorem opens {k h t p v} (u : [cmC o (o.H DomainTagNumber.k [t, o.H DomainTagNumber.pk [h, o.H DomainTagNumber.nk [k]]]) p v, (DomainTagNumber.k, [t, o.H DomainTagNumber.pk [h, o.H DomainTagNumber.nk [k]]]), (DomainTagNumber.pk, [h, o.H DomainTagNumber.nk [k]]), (DomainTagNumber.nk, [k])] ⊆ D)
    (e : cmOf (LedgerRules.ChainCircuits.val o) (o.H DomainTagNumber.k [t, o.H DomainTagNumber.pk [h, o.H DomainTagNumber.nk [k]]]) p v = toW (n.cm c)) : (k = toW n.nk ∧ h = toW n.ak ∧ t = toW n.rcm ∧ p = toW n.psi) ∧ v = .ofNat n.v := by
  have y := s.calls d; simp only [cons_subset] at u y
  obtain ⟨e1, e2, e3⟩ := s.x.cm u.1 y.1 (e.trans (s.cm n)); obtain ⟨e4, e5⟩ := s.x.two u.2.1 y.2.1 e1; obtain ⟨e6, e7⟩ := s.x.two u.2.2.1 y.2.2.1 e5
  exact ⟨⟨(cons.inj (s.x.nc.args u.2.2.2.1 y.2.2.2.1 e7).2).1, e6, e4, e2⟩, e3⟩
theorem inj (d' : Nd c D ca n') (e : toW (n'.cm c) = toW (n.cm c)) : n' = n := by
  obtain ⟨⟨a, b, u, v⟩, y⟩ := s.opens d (fun _ m => s.calls d' (mem_append_left [_] m)) ((s.cm n').symm.trans e)
  have := nat_inj d'.1 d.1 y; have := toW_inj a; have := toW_inj b; have := toW_inj u; have := toW_inj v; cases n; cases n'; simp_all
theorem made (l : n.cm c ∈ (toChain ca).leaves c) : ∃ t u, F.Made Z (mkM o P ca) t u ∧ u.cm o = toW (n.cm c) ∧ u.psi = toW n.psi ∧ u.v = .ofNat n.v := by
  obtain ⟨_, m, u⟩ := mem_flatten.1 (s.leaf.1 l); obtain ⟨i, m⟩ := getElem?_of_mem m; obtain ⟨y, a, e, q, _⟩ := s.H.made s.x m u (s.cmT d)
  exact ⟨i, y, a, e, (s.x.cm q (s.calls d (.head _)) (e.trans (s.cm n))).2⟩
variable (m : z ∈ Z) (k : a ∈ F.aps z)
include m k
/-- an action that shows a name of n at its date spends n -/
theorem hit (e : ofW a.g.1 = n.nf c z.b.x.toNat ∨ ofW a.g.2 = n.nf c (z.b.x.toNat + 1)) : Is a n := by
  obtain ⟨h, an⟩ := s.H.body z m; obtain ⟨i, _, p⟩ := h.ap k; obtain ⟨_, _, l, ex, _⟩ := an i p.lt
  have l : z.b.x.toNat ≤ ca.length / 2 ^ c.lgE := by rw [← ex, ← s.w.E]; exact Nat.div_le_div_right (by simp [viewsM] at l; omega)
  obtain ⟨j, l, e⟩ : ∃ j < ca.length / 2 ^ c.lgE + 2, toW (n.nf c j) = a.g.1 ∨ toW (n.nf c j) = a.g.2 := e.elim (fun e => ⟨_, by omega, .inl (congrArg toW e).symm⟩) fun e => ⟨_, by omega, .inr (congrArg toW e).symm⟩
  have q : (F.N 0).nfC (n.key o) (.ofNat j) ⊆ D := fun _ t => by
    cases mem_singleton.1 ((s.w.nf ..).2 t); have := d.2 (mem_map_of_mem (mem_append_right _ (mem_map_of_mem (mem_range.2 l))))
    simp only [Note.nfm, toC, map_cons, map_nil, s.w.h (t := 6) [_, _, _, _], ← s.w.n, ← s.w.z] at this; exact this
  have y : (DomainTagNumber.mk, [toW n.nk, toW n.ak, toW n.rcm, toW n.psi]) ∈ D := s.calls d (by simp)
  rw [s.nf] at e
  rcases h.word (cx s.x _) k e with ⟨u, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
  · have sp := (mem_filter.1 u).2
    have := (s.x.nc.args (p.pos (by simp [LedgerRules.Safe.posC, sp])) y ((sp_eq s.x.ok.on sp a.rho).2.2.2.symm.trans (nf_eq s.x q q' e').symm)).2
    exact ⟨sp, by simpa using this⟩
  · exact absurd (nf_t s.x q rfl t) (by decide)
  · exact absurd (nf_t s.x q rfl t) (by decide)
  · exact (nf_v s.x ⟨_, y, rfl⟩ q rfl w).elim
theorem spent (u : a.p.sp = true) (e : a.cm o P = toW (n.cm c)) : ofW a.g.1 = n.nf c z.b.x.toNat := by
  obtain ⟨_, _, p⟩ := (s.H.body z m).1.ap k; obtain ⟨q1, q2, q3, q4⟩ := sp_eq (o := o) (cx (F := F) s.x z.t).ok.on u a.rho; have y := p.pos
  simp only [LedgerRules.Safe.posC, u, ite_true, cons_subset, q1, q2, q3] at y
  obtain ⟨⟨e1, e2, e3, e4⟩, -⟩ := s.opens d (k := a.p.x) (h := a.p.o) (t := a.p.t) (p := a.p.f) (v := a.p.v) (by simp only [cons_subset, y, nil_subset, and_self]) (by rw [← q1, ← q2, ← q3]; exact e)
  exact toW_inj ((p.shows (cx s.x _) u).1.trans (by rw [s.nf, AP.mkk, q4, e1, e2, e3, e4]; rfl))
theorem same (u : Is a n) (l : n.cm c ∈ (toChain ca).leaves c) : a.cm o P = toW (n.cm c) := by
  obtain ⟨_, _, y, a1, e, _, _, f, _⟩ := s.H.birth s.x (s.H.body z m).1 (s.H.body z m).2 (mem_filter.2 ⟨k, u.1⟩); obtain ⟨_, y', a2, e', f', _⟩ := s.made d l
  cases s.H.psi s.x a1 a2 (f.trans (u.2.2.2.2.trans f'.symm)); exact e.symm.trans e'
omit k
theorem shows {t i} (h : (toBody t z.b).Shows c i n) : i / 4 < z.c ∧ ∃ a ∈ z.cell o (F.at' z.t) (i / 4), z.b.pairs[i]? = some a.g ∧ (z.vw (i / 4)).pos[i % 4]? = some a.p ∧ Is a n := by
  obtain ⟨_, u, e⟩ := h; obtain ⟨g, v, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans u); obtain ⟨l, p, q, k⟩ := s.cell m v
  exact ⟨l, _, k, v, q, s.hit d m (WB.mem_aps l k) e⟩
end
variable {l : List Note} (d : ∀ n ∈ l, Nd c D ca n)
include d
theorem noSup : ¬ (toChain ca).Sup c l := fun ⟨n, g, e⟩ => by
  have := sum_le_of (subperm_of_subset (l₁ := l.map fun x => (toW (x.cm c), x.v)) (l₂ := ((Z.flatMap F.mks ++ (mkM o P ca).map (·.2)).filter fun n => n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P)).map fun n => (n.cm o, n.v.toNat))
    (pairwise_map.2 (n.imp_of_mem fun a b r e => r (s.inj (d _ b) (d _ a) (congrArg Prod.fst e)))) fun y my => by
      obtain ⟨x, mx, rfl⟩ := mem_map.1 my; obtain ⟨t, u, mu, e1, _, e2⟩ := s.made (d x mx) (g x mx).1
      refine mem_map.2 ⟨u, mem_filter.2 ⟨mem_append.2 (mu.imp (fun ⟨z, a, _, b⟩ => mem_flatMap.2 ⟨z, a, b⟩) mem_map_of_mem), decide_eq_true fun q => ?_⟩, by rw [e1, e2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (d x mx).1]⟩
      obtain ⟨a, ma, e⟩ := mem_map.1 q; obtain ⟨z, mz, ma⟩ := mem_flatMap.1 ma; obtain ⟨ma, sp⟩ := mem_filter.1 ma; obtain ⟨t, b⟩ := s.of mz
      obtain ⟨i, h⟩ := getElem?_of_mem ((s.H.body z mz).1.aps_pairs (cx s.x _) ▸ mem_map_of_mem (f := AP.g) ma)
      exact (g x mx).2 _ b i ⟨_, getElem?_map.trans (congrArg _ h), .inl (s.spent (d x mx) mz ma sp (e.trans e1))⟩)
  have u := s.L.supply; have v := congrArg (fun l => (l.map (·.2.2.toNat)).sum) (mkM_eq (o := o) (P := P) (ch := ca)).1
  simp only [map_map, Function.comp_def, ch_pool, counter, ← s.eb] at this u v e; omega
theorem noDbl : ¬ (toChain ca).Dbl c l := fun ⟨n, m, e⟩ => by
  replace d := d n m
  rcases e with e | ⟨⟨x, i⟩, u, ⟨y, j⟩, v, p, q, r, a, b⟩
  · have u := nodup_iff_count_le_one.1 s.L.oneBirth (toW (n.cm c))
    have v : (mints ca).map (mintCm o) = ((mkM o P ca).map (·.2)).map (·.cm o) := by
      have := congrArg (map fun y => cmOf (LedgerRules.ChainCircuits.val o) y.2.1 y.1 y.2.2) (mkM_eq (o := o) (P := P) (ch := ca)).1; simp only [map_map] at this ⊢; exact this.symm
    rw [← count_map_of_injective _ toW fun _ _ => toW_inj, (s.w.leaves.trans leafs_perm).count_eq, v, ← s.eb, flatMap_map, count_append] at e; rw [map_append, count_append, map_flatMap] at u
    refine absurd (e.trans_le (Nat.add_le_add_right ?_ _)) u.not_gt
    rw [count_flatMap, count_flatMap]; refine sum_le_sum fun z k => ?_; have b := (s.H.body z k).1
    by_cases q : toW (n.cm c) ∈ z.b.leaves
    · exact (nodup_iff_count_le_one.1 ((perm_append_singleton ..).nodup_iff.2 (b.nodup.sublist ((fst_sub _).1.cons_cons _))) _).trans (count_pos_iff.2 (mem_map.2 (b.leaf (cx s.x _) q (s.cmT d))))
    · exact (count_eq_zero.2 q).trans_le (Nat.zero_le _)
  obtain ⟨z, e, f⟩ := s.at' (mem_zipIdx_iff_getElem?.1 u); obtain ⟨z', e', f'⟩ := s.at' (mem_zipIdx_iff_getElem?.1 v); have k := mem_of_getElem? e; have k' := mem_of_getElem? e'
  obtain ⟨l, a, h, g, -, t⟩ := s.shows d k (f ▸ a); obtain ⟨l', a', h', g', -, t'⟩ := s.shows d k' (f' ▸ b)
  replace h : a ∈ F.sps z := mem_filter.2 ⟨WB.mem_aps l h, t.1⟩; replace h' : a' ∈ F.sps z' := mem_filter.2 ⟨WB.mem_aps l' h', t'.1⟩
  cases inj_on_of_nodup_map s.L.oneKey (mem_flatMap.2 ⟨z, k, h⟩) (mem_flatMap.2 ⟨z', k', h'⟩) (by simp only [AP.mkk, Pos.mkk, t.2, t'.2])
  obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.1 e; obtain ⟨j1, rfl⟩ := List.getElem?_eq_some_iff.1 e'; have w := pairwise_iff_getElem.1 (nodup_flatMap.1 s.L.oneKey.of_map).2
  obtain y | rfl | y := Nat.lt_trichotomy i j
  · exact w _ _ _ _ y h h'
  · exact r (congrArg _ (((((nodup_cons.1 (s.H.body _ k).1.nodup).2.sublist (fst_sub _).1).of_map _).getElem?_inj (List.getElem?_eq_some_iff.1 g).1).1 (g.trans g'.symm)))
  · exact w _ _ _ _ y h' h
end Wd
end ReadStatement
