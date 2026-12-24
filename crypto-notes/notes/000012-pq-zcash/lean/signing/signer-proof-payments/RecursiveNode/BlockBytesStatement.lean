import RecursiveNode.HashSignerRegistry
import RecursiveNode.LeafWitness
import RecursiveNode.StampCheck
import RecursiveNode.WitnessStatement
/-! The recursive design's ledger statement, from the bytes of blocks. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {sg lk rr : W → W → Bool} {D : Cs W} {t a : W}
/-- with no S step, each word below the root is true under its tag -/
theorem soundE (hP : P.Ok) (nj : ChainCircuits.NumInj o) {l : List (StStep W)} (nc : NC o.H (zero o) D) (k : valid o P Hs sg 0 1 lk rr l) (q : ∀ s ∈ l, s.calls o 0 1 ⊆ D)
    (f : ∀ y w, .s y w ∉ l.flatMap (·.base)) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : o.H DomainTagNumber.it [t, a] ∈ l.map (·.root o)) :
    (∀ (y : Body W) j, let x := y.vpub o P a j; dvC o x ∈ D → Below o D (x.D (val o)) t → Held o P Hs box (l.flatMap (·.base)) (.v x)) ∧
    (∀ g z, (1050, [g, z]) ∈ D → Below o D (o.H 1050 [g, z]) t → lk g z) ∧ ∀ g z, (1051, [g, z]) ∈ D → Below o D (o.H 1051 [g, z]) t → rr g z := by
  have f' : ∀ y w, .baseStep (.s y w) ∈ l → Signed o P Hs sg 0 1 D 1 y w := fun y w m => (f y w (mem_flatMap.2 ⟨_, m, .head _⟩)).elim
  have c : RecursiveRows.Cx o P Hs box _ D := ⟨hP.on, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; q u i (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), leaf_v k⟩
  have u := Tru.read c s (truth c (by decide) nj (r := 1) (by decide) l (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, (append_subset.1 (q u i)).1⟩) f' k _ e)
  refine ⟨fun y j m b => ?_, fun g z m b => ?_, (sound (by decide) nj hP (K := fun _ => none) (by decide) nc k q f' s e).2⟩
  · have hC := hP.C.2
    obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := (u.down c b).read c m rfl <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DV ∉ _)
    have := (words_inj nj (x := { y.vpub o P a j with anc := x.anc }) (x' := x) (k := 0) (by simp [Body.vpub]; omega) rfl (Prod.mk.inj e).2).1
    refine ⟨x.anc, w, ls, this ▸ p, l, g, ?_⟩
    have r := c.lv p; rw [← this] at r
    simpa only [ChainCircuits.R, unlift, show (y.vpub o P a j).anc = a from rfl, g] using r
  · obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, e, h⟩ | ⟨_, _, e, -⟩ | ⟨_ | _, _, e, -⟩⟩ := (u.down c b).read c m rfl <;> cases (Prod.mk.inj e).1
    cases (Prod.mk.inj e).2; exact h.resolve_right fun ⟨_, _, p, _⟩ => f _ _ p
end
def cellsE (o : Ops W4) (P : Par) (cr : Body W4 → Nat → W4) (p : Pack W4) : List (List Ce) := p.map fun y => (range y.1.As.length).map fun j => let x := y.1.spub o P j
  ⟨(y.1.vpub o P y.2.2 j).D (val o), itemS (val o) x, hc o (gC o x), cr y.1 j⟩
/-- (a, k) is a row of a marked unit of the cell x, and a record stands on its blind -/
def RowB (o : Ops W4) (Fr : EU → Prop) (Rec : W4 → W4 → Prop) (x : SPub W4 U) (a k : W4) : Prop := (∃ i, Fr ⟨x, i⟩ ∧ ∃ y ∈ i.2.2.tail, y.al (val o) = a ∧ y.tk (val o) = k) ∧ Rec (itemS (val o) x) (o.H 202 [a, k])
/-- Rec f u: a record meets R on u under a label of f -/
theorem jk {o : Ops W4} {P r d D x i c us} {Rec : W4 → W4 → Prop} {Fr} (f : Fr (⟨x, i⟩ : EU)) (nj : Safe.NumInj o) (nc : NC o.H (zero o) D) (l : Link o P r d i (hc o (gC o x)) c) (e : c = o.H 1071 us) (k : ∀ u ∈ us, Rec (itemS (val o) x) u)
    (m : [gC o x, gC o i.1, cC o i, (1071, us)] ⊆ D) : EU.Ok o (RowB o Fr Rec) P r d ⟨x, i⟩ := by
  simp only [cons_subset] at m
  have g := (Prod.mk.inj (nc.inj _ m.2.1 _ m.1 l.2.2.1.symm)).2; have u := (Prod.mk.inj (nc.inj _ m.2.2.1 _ m.2.2.2.1 (l.2.2.2.symm.trans e))).2
  simp only [cons.injEq, and_true, true_and] at g
  exact ⟨l.1, l.2.1, ⟨g.1, nj.n g.2.1, g.2.2⟩, fun y p => ⟨⟨i, f, y, p, rfl, rfl⟩, k _ (u ▸ mem_map_of_mem p)⟩⟩
variable {net : UInt64} {chid : W4} {Row : SPub W4 U → W4 → W4 → Prop}
variable {pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
/-- what a back end owes for one stamp; Fr marks the extracted units -/
def OwedE (Row : SPub W4 U → W4 → W4 → Prop) (o : Ops W4) (P : Par) (a r d m dp : Nat) (D : Cs W4) (vs : List (View W4)) (as : List (Anc W4)) (Fr : EU → Prop) (us : List (Step W4)) (p : Pack W4) : Prop :=
  TwoLoose o P d m dp D vs as us ∧ (∀ s ∈ us, s.calls o ⊆ D) ∧ ∀ y ∈ p, ∀ j < y.1.As.length, Held o P (outQuad P true d m) box us (.v (y.1.vpub o P y.2.2 j)) ∧ ∃ u, Fr u ∧ u.x = y.1.spub o P j ∧ u.Ok o Row P r a
def EndB (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a r : Nat) (v0 : Nat → Dial) (hon : Hon W4) (Row : SPub W4 U → W4 → W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (B D : Cs W4) (vs : List (View W4)) (Fr : EU → Prop)
    {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let C := B ++ D.filter (ledgerTag ·.1)
  hon.Ok a F → ∃ X : List UE, (∀ u ∈ X, ∃ q ∈ Q, u.1 = q.1 ∧ u.2.elim (fun y => ∃ x w rows, Got o (upP P (v0 q.1).par) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ y = (.v x, .v [] { w with hist := rows })) Fr) ∧
    ((NC o.H (zero o) C → Fresh ch) → EndE net chid r a Row F Kp (fun c => lanesQuad pk c.1 c.2) X C ch hon)
theorem whole_B {vs as β Fr} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) (hB : Tg B) (rl : r ≤ 12) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ OwedE Row o (Pt t) a r (v0 t).d (v0 t).m dp D vs as Fr (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ k, NodeO o P (({ v0 0 with R := R } : Dial).h P) (famQ net chid pk Kp a k).sch Ln ch s → EndB net chid pk Kp P a r v0 hon Row ch B D vs Fr Q us R k := by
  intro o Pt nc g
  let l := Q.flatMap fun q => q.2.1.flatMap fun y => (range y.1.As.length).map (q, y, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R (y.2.1.1.vpub o (Pt y.1.1) y.2.1.2.2 y.2.2)) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => have ⟨g1, g3, g2, g4, g5⟩ := g q m
      held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 g4 (g3 y p) (g5 y p j (mem_range.1 n)).1)
  refine ⟨R0, fun R i k n ho => ?_⟩
  let F := famQ net chid pk Kp a k
  obtain ⟨X, p, b⟩ := gather (g := fun (u : UE) => (TrueE r a Row F u ∧ ∀ c ∈ ce2 F u, WfQuad c.1 c.2) ∧ ∃ q ∈ Q, u.1 = q.1 ∧ u.2.elim (fun y => ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ y = (.v x, .v [] { w with hist := rows })) Fr)
    (p := fun (y : (Nat × Pack W4 × β) × (Body W4 × _ × W4) × Nat) (X : List UE) => (∃ u, (y.1.1, .inr u) ∈ X ∧ u.x = y.2.1.1.spub o (F.at' y.1.1) y.2.2) ∧ Lifted o (F.at' y.1.1) (B ++ D.filter (ledgerTag ·.1)) (fun z => ∃ v, (y.1.1, .inl v) ∈ X ∧ v.1.item o = z.1) y.2.1.1 y.2.1.2.2 y.2.2)
    (fun _ _ _ s ⟨⟨u, x, y⟩, b, ls, p1, p2, p3, v, p4, p5⟩ => ⟨⟨u, s x, y⟩, b, ls, p1, p2, p3, v, s p4, p5⟩) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => by
      obtain ⟨g1, g3, g2, g4, g5⟩ := g q m
      obtain ⟨u, u1, u2, u3⟩ := (g5 y p j (mem_range.1 n)).2
      obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, m, mem_flatMap.2 ⟨y, p, mem_map_of_mem n⟩⟩) R i
      have z5 := (R_up _ _ _ _ _ (d' := (v0 0).d) (m' := (v0 0).m) (R' := R)).trans z4
      have tr : AllTrue F (fun _ => True) [.inl (q.1, .inr (_, _))] := fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], z5, nofun⟩
      refine ⟨[(q.1, .inl (_, .v [] { w with hist := rows })), (q.1, .inr u)], forall_mem_cons.2 ⟨⟨⟨⟨⟨_, rfl⟩, Option.isSome_of_eq_some z5⟩, rowsWf k tr _ (.head _)⟩, q, m, rfl, _, _, _, z3, rfl⟩,
        forall_mem_singleton.2 ⟨⟨u3, nofun⟩, q, m, rfl, u1⟩⟩, ⟨u, .tail _ (.head _), u2⟩, b, ls, z2, fun c e => mem_append_right _ (mem_filter.2 ⟨?_, ?_⟩), mem_append_right _ (mem_filter.2 ⟨g4 _ z3.1 (.head _), (by decide : decide (ledgerTag DomainTagNumber.it) = true)⟩), _, .head _, rfl⟩
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact g2.1 (mem_flatMap.2 ⟨x, z1 e1, e2⟩)
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact decide_eq_true (tgCl (a := a) k (.inr x) c (mem_flatMap.2 ⟨x, .head _, e2⟩)))
  exact ⟨X, fun u m => (p u m).2, fun f => whole_E k.base.1 (Safe.readsQuad ..) rl (scQuad k) (Tg_app.2 ⟨hB, fun _ m => of_decide_eq_true (mem_filter.1 m).2⟩) (filesQuad k n) (fun x m => (p x m).1.2) n (fun x m => (p x m).1.1)
    (fun z r j y m w u => let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cv z r j p i; b (_, y, w) (mem_flatMap.2 ⟨_, i, mem_flatMap.2 ⟨y, m, mem_map_of_mem (mem_range.2 u)⟩⟩)) f ho⟩
/-- the checker's calls -/
def ownE (o : Ops W4) (P : Par) (cr : Body W4 → Nat → W4) (p : Pack W4) : Cs W4 := let bs := cellsE o P cr p; let ws := wsE o bs
  (DomainTagNumber.it, [(trE o ws).1, anc o p]) :: (trE o ws).2 ++ ws.flatMap (fun l => (RecursiveRows.full o false l).2) ++ bs.flatten.flatMap (fun x => [x.l, x.p]) ++ (p.facts o P).map fun | .s x => gC o x | f => word o f
/-- The ledger statement for the recursive design, on bytes. cr, ev: cc (word j of the memo) and the object. Lw: the extracted witnesses of L. Rec: what is assumed of the merger's circuit. -/
theorem bytes_B (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L Check xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (cr : Body W4 → Nat → W4) (ev : Bytes → Bytes)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop) (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let bs := fun q : Nat × Pack W4 × Bytes => cellsE o (Pt q.1) cr q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j
    (∀ t, 16 < (g t).n) → (∀ q ∈ Q, (∀ y ∈ q.2.1, y.2.2 = anc o q.2.1) ∧ paidE o (g q.1) true (anc o q.2.1) (bs q) (ev q.2.2) (Vf q.1)) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z (ev q.2.2) → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownE o (Pt t) cr q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) [[(trE o (wsE o (bs q))).1]] (ev q.2.2)) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid pk Kp P a r v0 hon (RowB o Fr Rec) ch B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st bs Fr hn c nc z f hl hr e
  refine Classical.or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨R0, y⟩ := whole_B (P := P) (a := a) (v0 := v0) (s := s) (hon := hon) (Ln := Ln) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := RowB o Fr Rec) (Fr := Fr) (fun q => (st q).flatMap (·.base)) (cover h) hB rl nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨c1, c⟩ := c q m
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m _ (Bool.and_eq_true_iff.1 c).2
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := hn q.1; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
    simp only [ownE, cons_append, cons_subset, append_subset] at e6
    obtain ⟨o1, ⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o6⟩ := e6
    obtain ⟨t1, t2, t3⟩ := soundE (k.each q.1).1 (opsQuad_num _ _ _ _) nc d.1 (fun s i _ z => o6 (mem_flatMap.2 ⟨s, i, z⟩)) e4 o1 (by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this)
    have bl : ∀ l ∈ wsE o (bs q), ∀ w ∈ l, Below o D w (trE o (wsE o (bs q))).1 := fun l i w j => (full_op l (fun _ z => o3 (mem_flatMap.2 ⟨l, i, z⟩)) w j).trans
      ((parts_op _ (by rw [flatten_cons, flatten_nil, append_nil]; exact mem_map_of_mem i)).trans .refl o2) (Subset.refl _)
    refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; o6 (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩), fun y p j lt => ?_⟩
    have mb := mem_map_of_mem (f := fun y : Body W4 × _ × W4 => (range y.1.As.length).map fun j => let x := y.1.spub o (Pt q.1) j
      (⟨(y.1.vpub o (Pt q.1) y.2.2 j).D (val o), itemS (val o) x, hc o (gC o x), cr y.1 j⟩ : Ce)) p
    have mc := mem_map_of_mem (f := fun j => let x := y.1.spub o (Pt q.1) j
      (⟨(y.1.vpub o (Pt q.1) y.2.2 j).D (val o), itemS (val o) x, hc o (gC o x), cr y.1 j⟩ : Ce)) (mem_range.2 lt)
    have b1 := fun w i => bl _ (mem_flatMap.2 ⟨_, mb, .head _⟩) w (mem_flatMap.2 ⟨_, mc, i⟩)
    have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mem_flatten.2 ⟨_, mb, mc⟩, i⟩)
    obtain ⟨i, i1, i2, i3⟩ := hl _ _ _ (t2 _ _ (cs _ (.head _)) (b1 _ (.tail _ (.head _))))
    obtain ⟨w, w1, w2, w3⟩ := hr _ _ _ (t3 _ _ (cs _ (.tail _ (.head _))) (bl _ (mem_flatMap.2 ⟨_, mb, .tail _ (mem_map_of_mem mc)⟩) _ (.head _)))
    refine ⟨?_, ⟨_, i⟩, ⟨i1, q, m, y, p, j, lt, rfl⟩, rfl, jk ⟨i1, q, m, y, p, j, lt, rfl⟩ (opsQuad_num _ _ _ _) nc i2 w1 w3 (cons_subset.2 ⟨o5 (mem_map.2 ⟨.s _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, mem_append_right _ (by rw [(k.each q.1).1.on]; exact .head _)⟩⟩, rfl⟩), append_subset.2 ⟨i3, cons_subset.2 ⟨w2, nil_subset _⟩⟩⟩)⟩
    have b2 := b1 _ (.head _); rw [c1 y p] at b2 ⊢
    refine t1 y.1 j (o5 (mem_map.2 ⟨.v _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, ?_⟩⟩, rfl⟩)) b2
    rw [(k.each q.1).1.on, c1 y p]; exact .head _
  exact ⟨R0, fun R i => y R i _ (node_R h.toNode R)⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.soundE
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.jk
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.whole_B
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_B
