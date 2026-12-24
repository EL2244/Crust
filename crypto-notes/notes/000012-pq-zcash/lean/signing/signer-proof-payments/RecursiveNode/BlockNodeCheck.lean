import RecursiveNode.HashSignerRegistry
import RecursiveNode.WordTruth
import RecursiveNode.TextSteps
import RecursiveNode.StampCheckLemmas
import RecursiveNode.WitnessLedger
import RecursiveNode.TiedNodes
/-! On block bytes: ONE node (checkNode; the back end computes the statement from the bytes and the state) > objects > steps > whole_U. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable (o : Ops W4) (P : Par) (D : Cs W4) (Rec : W4 → W4 → (W4 × W4) × W4 → Prop)
/-- what a row owes: a record on (f, u) with its decoded (ask, al), which opens u by two listed calls -/
def Owes (f u : W4) : Prop := ∃ y, Rec f u y ∧ tkC y.1 ∈ D ∧ (202, [y.2, hc o (tkC y.1)]) ∈ D ∧ u = o.H 202 [y.2, hc o (tkC y.1)]
def RowU (f : W4) (a : W4 × W4) : Prop := ∃ u al, Rec f u (a, al)
variable {o P D Rec}
/-- one cell: its l word on the node's v, the word p of its bundle -/
theorem ju {d rr k B j a u} {y : Body W4} (nj : Safe.NumInj o) (nc : NC o.H (zero o) D) (hr : ∀ f u, rr f u = true → Owes o D Rec f u) (m : (buOf o P y a u).v o k ∈ D) (p : Owes o D Rec (labU o P y.toHd) u)
    (l : LeafU o P d rr D (y.spub o P j).A (hc o ((buOf o P y a u).v o k))) : CelU o P d (RowU Rec) (B ++ D.filter (ledgerTag ·.1)) y.toHd j := by
  obtain ⟨au, z, r, bl, c, l1, l2, l3, ⟨_, _, _, l4, l5⟩, u', x, _, _, f1, f2, f3⟩ := l
  have e := (nc.args m l4 l5).2; have f := (nc.args m f1 f2).2; simp only [Bu.v, buOf, length_map, length_range, cons.injEq] at e f
  obtain ⟨rfl, rfl, -⟩ := f; cases nj.n e.2.2.1
  have s : ∀ c ∈ D, ledgerTag c.1 → c ∈ B ++ D.filter (ledgerTag ·.1) := fun c a b => mem_append_right _ (mem_filter.2 ⟨a, decide_eq_true b⟩)
  refine ⟨au, z, r, bl, l1, fun c q => s c (l2 q) ((show Tg (oaC ..) by unfold oaC rkC; tg) c q), l3, fun D' i n q q1 q2 => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := f3 D' (fun c a b => i (s c a b)) n q q1 q2
  refine ⟨t, t1, length_pos_iff.1 (by simp at t2; omega), by simp at t2; omega, fun i v => (t3 i v).2.imp fun _ => .imp_right fun ⟨al, a, b⟩ => ?_⟩
  obtain ⟨y, y1, y2, y3, y4⟩ := b.elim (hr _ _) (· ▸ p)
  exact ⟨y.1, ⟨_, _, y1⟩, s _ y2 (by decide : ledgerTag 201), (cons.inj (cons.inj (nc.args a y3 y4).2).2).1.symm⟩
end
variable {net : UInt64} {chid pk : W4} {Row : W4 → W4 × W4 → Prop} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {s : St W4 (Win W4 × Ch W4)} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
def OwedU (Row : W4 → W4 × W4 → Prop) (o : Ops W4) (P : Par) (a d m dp : Nat) (B D : Cs W4) (vs : List (View W4)) (as : List (Anc W4)) (us : List (Step W4)) (p : Pack W4) : Prop :=
  TwoLoose o P d m dp D vs as us ∧ (∀ s ∈ us, s.calls o ⊆ D) ∧ ∀ y ∈ p, ∀ j < y.1.As.length, Held o P (outQuad P true d m) box us (.v (y.1.vpub o P y.2.2 j)) ∧ CelU o P a Row (B ++ D.filter (ledgerTag ·.1)) y.1.toHd j
/-- V units read off the steps give EndU for all honest holdings and asks -/
def EndC (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a : Nat) (v0 : Nat → Dial) (Row : W4 → W4 × W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Win W4 × Ch W4)) (B D : Cs W4) (vs : List (View W4))
    {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let C := B ++ D.filter (ledgerTag ·.1)
  ChainS o P (({ v0 0 with R := R } : Dial).h P) F.sch (ch.map (Fam.mb o)) s ∧ ∃ X, (∀ u ∈ X, ∃ q ∈ Q, ∃ x w rows, Got o (upP P (v0 q.1).par) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
    ∀ (hon : Hon W4) ks, hon.Ok a F → (NC o.H (zero o) C → Fresh ch) → EndU net chid a Row C F X ch hon ks Kp fun c => lanesQuad pk c.1 c.2
theorem whole_C {vs as β} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) (hB : Tg B) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ OwedU Row o (Pt t) a (v0 t).d (v0 t).m dp B D vs as (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ k, NodeO o P (({ v0 0 with R := R } : Dial).h P) (famQ net chid pk Kp a k).sch Ln ch s → EndC net chid pk Kp P a v0 Row ch s B D vs Q us R k := by
  intro o Pt nc g
  let l := Q.flatMap fun q => q.2.1.flatMap fun y => (range y.1.As.length).map (q, y, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R (y.2.1.1.vpub o (Pt y.1.1) y.2.1.2.2 y.2.2)) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => have ⟨g1, g3, g2, g4, g5⟩ := g q m
      held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 g4 (g3 y p) (g5 y p j (mem_range.1 n)).1)
  refine ⟨R0, fun R i k n => ⟨n.split.1, ?_⟩⟩
  let F := famQ net chid pk Kp a k
  obtain ⟨X, p, b⟩ := gather (g := fun (u : Nat × Fact W4 × ChainCircuits.Wit W4) => (((∃ v, u.2.1 = .v v) ∧ (ChainCircuits.R o (F.at' u.1) (upH _ (F.h u.1)) box u.2.1 u.2.2).isSome) ∧ ∀ c ∈ cu2 F u, WfQuad c.1 c.2) ∧
      ∃ q ∈ Q, ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows }))
    (p := fun (y : (Nat × Pack W4 × β) × (Body W4 × _ × W4) × Nat) X => Lifted o (F.at' y.1.1) (B ++ D.filter (ledgerTag ·.1)) (fun z => ∃ v, (y.1.1, v) ∈ X ∧ v.1.item o = z.1) y.2.1.1 y.2.1.2.2 y.2.2)
    (fun _ _ _ s ⟨b, ls, p1, p2, p3, v, p4, p5⟩ => ⟨b, ls, p1, p2, p3, v, s p4, p5⟩) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => by
      obtain ⟨g1, g3, g2, g4, g5⟩ := g q m
      obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, m, mem_flatMap.2 ⟨y, p, mem_map_of_mem n⟩⟩) R i
      have z5 := (R_up _ _ _ _ _ (d' := (v0 0).d) (m' := (v0 0).m) (R' := R)).trans z4
      have tr : AllTrue F (fun _ => True) [.inl (q.1, .inr (_, _))] := fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], z5, nofun⟩
      refine ⟨[(q.1, _, .v [] { w with hist := rows })], forall_mem_singleton.2 ⟨⟨⟨⟨_, rfl⟩, Option.isSome_of_eq_some z5⟩, rowsWf k tr _ (.head _)⟩, q, m, _, _, _, z3, rfl⟩,
        b, ls, z2, fun c e => mem_append_right _ (mem_filter.2 ⟨?_, ?_⟩), mem_append_right _ (mem_filter.2 ⟨g4 _ z3.1 (.head _), (by decide : decide (ledgerTag DomainTagNumber.it) = true)⟩), _, .head _, rfl⟩
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact g2.1 (mem_flatMap.2 ⟨x, z1 e1, e2⟩)
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact decide_eq_true (tgCl (a := a) k (.inr x) c (mem_flatMap.2 ⟨x, .head _, e2⟩)))
  exact ⟨X, fun u m => (p u m).2, fun _ _ ho f => whole_U k.base.1 (Safe.readsQuad ..) (scQuad k) (Tg_app.2 ⟨hB, fun _ m => of_decide_eq_true (mem_filter.1 m).2⟩) (filesQuad k n) (fun x m => (p x m).1.2) n (fun x m => (p x m).1.1)
    (fun z r j y m w u => let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cv z r j p i; ⟨((g _ i).2.2.2.2 y m w u).2, b (_, y, w) (mem_flatMap.2 ⟨_, i, mem_flatMap.2 ⟨y, m, mem_map_of_mem (mem_range.2 u)⟩⟩)⟩) f ho⟩
section
variable (o : Ops W4) (P : Par) (cid : W4) (cut : Nat → Bytes → List W4 × Bytes) (g : Rgy) (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool)
/-- cut n e = the n words u and the object in the evidence e: ANY function -/
def stmU (z : Pack W4 × Bytes) : List Bu := busOf o P z.1 (cut z.1.length z.2).1
def nodeU (z : Pack W4 × Bytes) : Bool := z.1.all (·.2.2 == anc o z.1) && paidU o cid g true (anc o z.1) (stmU o P cut z) (cut z.1.length z.2).2 Vf
def ckU (as : List (Nat × W4)) (x : Bytes) (_ : List W4) (e : Bytes) : Bool := (((blkC P).parse x).bind fun y => y.1.mapM fun w => (res as w.txs w.off).map (·, w.ev)).any (·.all fun z => z.2 != e || nodeU o P cid cut g Vf z)
/-- the checker's calls -/
def ownU (z : Pack W4 × Bytes) : Cs W4 := let bs := stmU o P cut z; let ws := wsU o cid bs
  (DomainTagNumber.it, [(trE o ws).1, anc o z.1]) :: (trE o ws).2 ++ ws.flatMap (fun l => (RecursiveRows.full o false l).2) ++ bs.flatMap (fun b => b.v o cid :: (1051, [b.f, b.u]) :: b.cs.map fun x => (1050, [x.2, hc o (b.v o cid)])) ++ (z.1.facts o P).map (word o)
end
inductive AcceptedU (o : Ops W4) (P : Par) (Hs : Hist) (sch : Sched) (L : Nat → Lim) (Lb : LaneB W4) (cid : Nat → W4) (cut) (g : Nat → Rgy) (Vf : Nat → Nat → Nat → Leaf.Dg → Bytes → Bool) :
    List (((W4 × W4) × W4) × Bytes × Bytes) → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → Prop
  | nil : AcceptedU o P Hs sch L Lb cid cut g Vf [] [] (genesis o P Hs, Lb.init)
  | cons {xs ch s x b s'} : AcceptedU o P Hs sch L Lb cid cut g Vf xs ch s → checkNode (P.re (sch s.1.n).1) o (Hs.re (sch s.1.n).2) (L s.1.n) Lb
      (ckU o (P.re (sch s.1.n).1) (cid s.1.n) cut (g s.1.n) (Vf s.1.n) s.1.ancs x.2.2) s x.1 x.2.1 x.2.2 = .ok (s', b) → AcceptedU o P Hs sch L Lb cid cut g Vf (x :: xs) (b :: ch) s'
theorem ckU_iff {P o Hs L Ln Ck s x y cid cut g Vf st e} (h : checkBytes P o Hs L Ln Ck s x = .ok y) : ckU o P cid cut g Vf s.1.ancs x st e = true ↔ ∀ z ∈ y.2.1.zip (evs P x), z.2 = e → nodeU o P cid cut g Vf z = true := by
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  next ws _ a _ l c z _ _ d _ =>
  cases h
  have m : (l.map (·.1)).zip (evs P x) = l := by simp [evs, a, mapM_res c, ChainCircuits.wire, zip_map', Function.comp_def]
  simp only [ckU, a, Option.bind_some, c, Option.any_some, m, all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, ← Decidable.imp_iff_not_or]
theorem all_evs {P o Hs L Ln Ck s x y} (h : checkBytes P o Hs L Ln Ck s x = .ok y) : checkBytes P o Hs L Ln (fun _ _ => true) s x = .ok y ∧ ∀ z ∈ y.2.1.zip (evs P x), Ck (z.1.stmt o P L) z.2 = true := by
  unfold checkBytes at h ⊢
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  next ws _ a _ l c z _ _ d e =>
  cases h
  exact ⟨by simp [z], fun u m => all_eq_true.1 e u (by simpa [evs, a, mapM_res c, ChainCircuits.wire, zip_map', Function.comp_def] using m)⟩
theorem AcceptedU.split {o P Hs L Lb cid cut g Vf xs ch s} {F : Fam o P Hs} (h : AcceptedU o P Hs F.sch L Lb cid cut g Vf xs ch s) :
    AcceptedO o P Hs F.sch L lane_ (fun _ _ _ => true) (xs.map (·.2.2)) ch s.1 ∧ LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ ∀ q ∈ stamps F.at' (xs.map (·.2.2)) ch, nodeU o (F.at' q.1) (cid q.1) cut (g q.1) (Vf q.1) q.2 = true := by
  induction h with
  | nil => exact ⟨.nil, .nil, nofun⟩
  | @cons _ ch s _ _ _ _ a ih =>
    obtain ⟨a, c⟩ := checkNode_inv _ _ _ _ _ a
    have n : s.1.n = ch.length := by simpa using ih.1.toNode.split.1.n F.sch_ok
    obtain ⟨a, u⟩ := all_evs a
    have u := fun z m => (ckU_iff a).1 (u z m) z m rfl
    refine ⟨.cons ih.1 a, .cons ih.2.1 (n ▸ c), forall_mem_append.2 ⟨forall_mem_map.2 ?_, ih.2.2⟩⟩
    rw [n] at u; exact u
/-- On bytes, objects at the node's digest. ob: the objects behind each stamp, of the fixed kinds; Rec: what the files of re and rl owe (rr) -/
theorem node_U0 (k : DialOk P v0) (hB : Tg B) (ha : a ≤ 6) {cv re L Lb xs sg lk cid cut s} {rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (Rec : W4 → W4 → (W4 × W4) × W4 → Prop)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q)) (h : AcceptedU (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb cid cut g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let ev := fun q : Nat × Pack W4 × Bytes => (cut q.2.1.length q.2.2).2
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) → (∀ t f u, rr t f u → Owes o D Rec f u) →
    (∀ q ∈ Q, let z := digest o (g q.1) true (anc o q.2.1) [[(trE o (wsU o (cid q.1) (stmU o (Pt q.1) cut q.2))).1]] (ev q); Vf q.1 (g q.1).top ((g q.1).rk + 2) z (ev q) → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk (rr t) a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ s ∈ st q, s.hu) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownU o (Pt t) (cid t) cut q.2 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) [[(trE o (wsU o (cid q.1) (stmU o (Pt q.1) cut q.2))).1]] (ev q)) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndC net chid pk Kp P a v0 (RowU Rec) ch s.1 B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st ev hn nc z f hr e
  obtain ⟨h, ln, c⟩ := h.split
  refine ⟨ln, Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R0, y⟩ := whole_C (P := P) (a := a) (v0 := v0) (s := s.1) (Ln := lane_) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := RowU Rec) (fun q => (st q).flatMap (·.base)) (cover h) hB nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨c1, c⟩ := Bool.and_eq_true_iff.1 (c q m); replace c1 := fun y p => eq_of_beq (all_eq_true.1 c1 y p)
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m (Bool.and_eq_true_iff.1 c).2
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := hn q.1; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, (ti q).lost (tk _) (hn _) z⟩
    simp only [ownU, cons_append, cons_subset, append_subset] at e6
    obtain ⟨o1, ⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o6⟩ := e6
    obtain ⟨t1, t2, t3⟩ := soundU (opsQuad_num _ _ _ _) (k.each q.1).1 ha nc d.1 (fun s i => ⟨fun _ z => o6 (mem_flatMap.2 ⟨s, i, z⟩), e4 s i⟩) o1 (by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this)
    have bl := fun l (i : l ∈ wsU o (cid q.1) (stmU o (Pt q.1) cut q.2)) w j => (full_op l (fun _ z => o3 (mem_flatMap.2 ⟨l, i, z⟩)) w j).trans
      ((parts_op _ (by rw [flatten_cons, flatten_nil, append_nil]; exact mem_map_of_mem i)).trans .refl o2) (Subset.refl _)
    refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; o6 (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩), fun y p j lt => ?_⟩
    obtain ⟨i, w⟩ := getElem?_of_mem p
    have mb : buOf o (Pt q.1) y.1 y.2.2 _ ∈ stmU o (Pt q.1) cut q.2 := mem_map.2 ⟨(y, i), mem_zipIdx_iff_getElem?.2 w, rfl⟩
    have mc : _ ∈ (buOf o (Pt q.1) y.1 y.2.2 ((cut q.2.1.length q.2.2).1.getD i (zero o))).cs := mem_map_of_mem (mem_range.2 lt)
    have b1 := fun w i => bl _ (mem_flatMap.2 ⟨_, mb, .head _⟩) w (mem_flatMap.2 ⟨_, mc, i⟩)
    have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mb, i⟩)
    refine ⟨?_, ju (opsQuad_num _ _ _ _) nc (hr q.1) (cs _ (.head _)) (hr _ _ _ (t3 _ _ (cs _ (.tail _ (.head _))) (bl _ (mem_flatMap.2 ⟨_, mb, .tail _ (.head _)⟩) _ (.head _))))
      (t2 _ _ (cs _ (.tail _ (.tail _ (mem_map.2 ⟨_, mc, rfl⟩)))) (b1 _ (.tail _ (.head _))))⟩
    have b2 := b1 _ (.head _); rw [c1 y p] at b2 ⊢
    refine t1 y.1 j (o5 (mem_map.2 ⟨.v _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, ?_⟩⟩, rfl⟩)) b2
    rw [(k.each q.1).1.on, c1 y p]; exact .head _
  exact ⟨R0, fun R i => y R i _ (node_R h.toNode R)⟩
/-- the riding form on bytes: either the header is lost, or every cell has its V and CelU -/
theorem ride_U {I : Inst} {P Hs sg lk rr d k g D B ev Ver Vf a u} {y : Body W4} {Rec} {l : List O2} (hP : P.Ok) (nj : Safe.NumInj I.o) (hd : d ≤ 6) (n : 16 < g.n) : let o := I.o; let b := buOf o P y a u; let st := l.flatMap (·.2.2)
    rideU o k g a ev Ver Vf b → NC o.H (zero o) D → (∀ f u, rr f u = true ∨ Ver f u = true → Owes o D Rec f u) →
    (∀ i k z, Vf i k z ev → (∀ x ∈ l, GoodFrame I P Hs sg lk rr d 1 g.ka x) ∧ Links (l.map (·.1)) ∧ ∃ y ∈ l.map (·.1), z = Leaf.d4 y.2 169) → (∀ s ∈ st, s.hu) →
    b.v o k :: (DomainTagNumber.it, [(RecursiveRows.full o false (b.lv o k)).1, a]) :: (RecursiveRows.full o false (b.lv o k)).2 ++ (range y.As.length).flatMap (fun j => [dvC o (y.vpub o P a j), (1050, [(y.spub o P j).A, hc o (b.v o k)])]) ++ st.flatMap (·.calls o d 1) ⊆ D →
    LostHeader g.ka (g.n, hdr o (StampCellCheck.as g 11) true a [b.lv o k] ev) l ∨ ∀ j < y.As.length, Held o P Hs box (st.flatMap (·.base)) (.v (y.vpub o P a j)) ∧ CelU o P d (RowU Rec) (B ++ D.filter (ledgerTag ·.1)) y.toHd j := by
  intro o b st c nc hr e f s
  simp only [rideU, Bool.and_eq_true] at c; simp only [cons_append, cons_subset, append_subset] at s
  obtain ⟨e1, e2, z, u, e3⟩ := e _ _ _ c.2; obtain ⟨o0, o1, ⟨o2, o4⟩, o5⟩ := s
  refine (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by omega)]; exact (digest_eq (g := StampCellCheck.as g 11)).symm.trans e3)).imp_right fun w j lt => ?_
  obtain ⟨t1, t2, -⟩ := soundU I.num hP hd nc w.1 (fun s i => ⟨fun _ z => o5 (mem_flatMap.2 ⟨s, i, z⟩), f s i⟩) o1 (by have := w.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, I.real.de] at this)
  have b1 := fun w i => full_op _ o2 w (mem_flatMap.2 ⟨_, (mem_map_of_mem (mem_range.2 lt) : _ ∈ b.cs), i⟩); have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mem_range.2 lt, i⟩)
  exact ⟨t1 y j (cs _ (.head _)) (b1 _ (.head _)), ju nj nc (fun _ _ x => hr _ _ (.inl x)) o0 (hr _ _ (.inr c.1.2)) (t2 _ _ (cs _ (.tail _ (.head _))) (b1 _ (.tail _ (.head _))))⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ride_U
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ju
