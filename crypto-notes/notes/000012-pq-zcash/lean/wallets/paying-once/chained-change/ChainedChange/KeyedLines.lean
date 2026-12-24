import ChainedChange.PoolRootMeaning
/-! Keyed lines on witnessed chains, for any history, authority and schedule: labels stand for forests; the moves on a key form one walk; what a move shows; a press is not mined beside a spender of its leads; the numbers of the lines. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (ι : Bool) (cf : List W → Bool) (R : Kr W) (od : Bool)
abbrev Kp (W : Type) := SReq W × Kx W
abbrev rsOf (x : Kx W) : List W := (x.p2 o no R).2
def hlC (au : W) (h : Hl W) : List (Call W) := (tset, h.sh :: h.rs) :: (padC o (o.H DomainTagNumber.r [h.ev.tau, h.ev.g o au]) h.xs (h.D o) ++ rcmC o (tk, h.cs) h.n.psi ++ evC o h.ev au)
def cgC (rs : List W) (c : Cg W) : List (Call W) := (tset, c.sh :: c.js.map (·.w o rs)) :: (padC o c.rho c.xs (c.D o rs) ++ c.js.flatMap (jC o rs))
def kC (au : W) (q : SReq W) (x : Kx W) : List (Call W) := x.leads.flatMap (hlC o au) ++ x.chgs.flatMap (cgC o (rsOf o R x)) ++ x.ms.flatMap (moC o) ++
  x.orgs.map (fun g => (tl, zero o :: R.o0 g.1)) ++ (x.pre ++ x.opens).map (fun y => (tj, [y.1, y.2])) ++ sdC o q x.sds
structure KRun (D : List (Call W)) (au : W) (k0 : W → W) (p : Kp W) : Prop where
  run : DRun o ι D au p.1
  ok : pass no (krule o no ι cf R od au k0 p.1 p.2) = true
  calls : kC o R au p.1 p.2 ⊆ D
structure Kl (D : List (Call W)) (au : W) (k0 : W → W) (q : SReq W) (x : Kx W) : Prop where
  whole : whole q = true
  head : ∀ h ∈ x.leads, hlC o au h ⊆ D ∧ h.n ∈ q.acts true ∧ h.n.psi = padL o no (o.H DomainTagNumber.r [h.ev.tau, h.ev.g o au]) h.xs (h.D o) ∧ cf h.cs = true ∧ h.n.rcm = rcmOf o (tk, h.cs) h.n.psi
  org : ∀ g ∈ x.orgs, (tl, zero o :: R.o0 g.1) ∈ D ∧ R.kx (R.o0 g.1) = g.1 ∧ (od = true → (k0 g.1, g.2) ∈ reqD o ι au q)
  outs : sdC o q x.sds ⊆ D ∧ ∀ m ∈ q.acts false, (∃ c ∈ x.chgs, c.n = m) ∨ other o no cf x.sds m = true
  chg : ∀ c ∈ x.chgs, cgC o (rsOf o R x) c ⊆ D ∧ c.n.psi = padL o no c.rho c.xs (c.D o (rsOf o R x))
  nd : (x.leads.map (·.n)).Nodup ∧ (x.orgs.map (·.1)).Nodup ∧ (x.ms.map (R.kx ·.1.2)).Nodup
  pool : (x.p0 o R).1 = true ∧ (x.p1 o no R).1 = true ∧ (x.p2 o no R).1 = true ∧ ∀ y ∈ x.pre ++ x.opens, (tj, [y.1, y.2]) ∈ D
  idx : x.idx.Nodup ∧ ∀ i ∈ x.idx, i < (rsOf o R x).length
  mo : ∀ m ∈ x.ms, MoOk o D R.dt m ∧ R.kx m.2.1.2 = R.kx m.1.2 ∧ R.nm m.2.1.2 = R.nm m.1.2 + m.2.2.up.toNat ∧
    (m.2.2.look = true ∨ m.2.2.all = true → x.lines ++ x.ext ⊆ m.items) ∧ (∀ y ∈ m.items, R.dt y = x.date) ∧
    ((∃ w ∈ m.2.2.past, R.kx w = R.kx m.1.2 ∧ R.nm w + R.r0 ≤ R.nm m.1.2) ∨ m.2.2.base = zero o) ∧ (∀ y ∈ m.2.2.add, R.kx y ≠ R.kx m.1.2) ∧ (R.kx m.1.2 ≠ zero o → m.2.2.up = !m.2.2.look) ∧
    (m.2.2.up = true → x.lines ++ x.ext ≠ []) ∧ (R.isL m.2.1.2 = true → m.2.1.2 ∈ x.lines)
  ext : R.pay q.hd x.ext = true ∧ (R.strict = true → ∃ m ∈ x.ms, m.2.2.look = true ∧ R.kx m.1.2 = zero o)
  some : x.leads ≠ [] ∨ ∃ b, (k0 R.root, b) ∈ reqD o ι au q
  paid : (x.paid o q).length = x.lines.length ∧ ∀ y ∈ (x.paid o q).zip x.lines, R.fit y.1 y.2 = true
variable {o ι cf R od} {P : Par} {Hs : Hist} {Sg : W × W → Prop} {D : List (Call W)} {au : W} {k0 : W → W} {p : Kp W}
theorem fsub {α} {l : List α} {f : α → List (Call W)} (h : l.flatMap f ⊆ D) {a} (m : a ∈ l) : f a ⊆ D := fun _ y => h (mem_flatMap.2 ⟨a, m, y⟩)
theorem KRun.kl (r : KRun o ι cf R od D au k0 p) : Kl o ι cf R od D au k0 p.1 p.2 := by
  have k := r.ok; have s := r.calls
  simp only [pass, krule, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Bool.and_true, beq_iff_eq, all_eq_true, decide_eq_true_eq, contains_iff_mem,
    Bool.or_eq_true, any_eq_true, Bool.false_and, bne_iff_ne] at k
  simp only [kC, append_subset] at s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a20, a21, a22, a23, a24, a25, a26, a19⟩ := k
  have ln : ∀ m ∈ p.2.ms, (!m.2.2.look) = true → m.2.1.2 ∈ p.2.lines := fun m h e => mem_map_of_mem (mem_filter.2 ⟨h, e⟩)
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := s
  refine ⟨a1, fun h m => ⟨fsub s1 m, a2 h m, a4 h m, a5 h m⟩, fun g m => ⟨s4 (mem_map_of_mem m), a8.2 g m, fun e => ?_⟩, ⟨s6, a6⟩, fun c m => ⟨fsub s2 m, a7 c m⟩,
    ⟨a8.1.1, a8.1.2, a18⟩, ⟨a10.1, a9, a10.2, fun y m => s5 (mem_map_of_mem m)⟩, a11,
    fun m h => ⟨⟨fsub s3 h, a13 m h, a17 m h, _, a14 m h⟩, a12 m h, a15 m h, fun e y my => ?_, (a14 m h).2, a23 m h, a24 m h, fun n => by simp [a25 m h, n],
      fun u e => by have e := append_eq_nil_iff.1 e; have := ln m h (by simpa [a25 m h, e] using u); simp [e] at this, fun u => ln m h (a26 m h ▸ u)⟩,
    ⟨a21, fun n => a20.resolve_left (by simp [n])⟩, a22.imp (by simp) fun ⟨y, m, e⟩ => ⟨y.2, e ▸ m⟩, a19⟩
  · obtain ⟨⟨_, _⟩, m, rfl, rfl⟩ := a3.resolve_left (by simp [e]) g m; exact m
  · simp only [Mo.items, a16 m h, e, ite_true, mem_cons, mem_append, mem_filter, bne_iff_ne] at my ⊢; grind
/-- One press: if the labels of the leads stand for forests, so do those of the changes, and their leaves lie within the stepped pool -/
theorem Kl.loc {q x} (c : Cx o P D) (k : Kl o ι cf R od D au k0 q x) (h : ∀ h ∈ x.leads, ∃ ls, Lab o D (h.D o) ls) : (∀ g ∈ x.chgs, ∃ ls, Lab o D (g.D o (rsOf o R x)) ls) ∧
    ∃ mid, Steps (x.leads.flatMap (fun h => occ o D (h.D o)) ++ x.orgs.map fun g => (zero o, R.o0 g.1)) x.ms mid ∧
      x.chgs.flatMap (fun g => occ o D (g.D o (rsOf o R x))) <+~ mid ∧ ((∀ i < (rsOf o R x).length, i ∈ x.idx) → mid <+~ x.chgs.flatMap fun g => occ o D (g.D o (rsOf o R x))) := by
  have p : RepS o D (x.pool o R) (x.leads.flatMap (fun h => occ o D (h.D o)) ++ x.orgs.map fun g => (zero o, R.o0 g.1)) := by
    refine (RepS.flat fun a m => ?_).app (by rw [map_eq_flatMap, map_eq_flatMap]; exact .flat fun g m => .one (.leaf (k.org g m).1))
    obtain ⟨ls, l⟩ := h a m; exact (l.occ c).1 ▸ (l.occ c).2 _ _ ((k.head a m).1 (.head _)) rfl
  obtain ⟨b0, b1, b2, b3⟩ := k.pool
  obtain ⟨mid, s, t⟩ := (p.opens c _ b0 fun y m => b3 y (mem_append_left _ m)).steps c _ b1 fun m h => (k.mo m h).1.1
  obtain ⟨f, e, j⟩ := RepS.join (rs := rsOf o R x) (t.opens c _ b2 fun y m => b3 y (mem_append_right _ m))
  have l : ∀ g ∈ x.chgs, Lab o D (g.D o (rsOf o R x)) (g.js.flatMap fun a => a.idx.flatMap f) := fun g m => by
    have u := (k.chg g m).1; simp only [cgC, cons_subset, append_subset] at u
    refine ⟨_, _, u.1, rfl, ?_⟩; rw [map_eq_flatMap]
    exact .flat fun a ma => .one (j a (fun i mi => k.idx.2 i (mem_flatMap.2 ⟨g, m, mem_flatMap.2 ⟨a, ma, mi⟩⟩)) (fsub u.2.2 ma))
  refine ⟨fun g m => ⟨_, l g m⟩, mid, s, ?_⟩
  rw [flatMap_congr fun g m => ((l g m).occ c).1, e]
  exact ⟨by simpa only [Kx.idx, flatMap_assoc] using subperm_flatMap f (subperm_of_subset k.idx.1 fun i m => mem_range.2 (k.idx.2 i m)),
    fun a => by simpa only [Kx.idx, flatMap_assoc] using subperm_flatMap f (subperm_of_subset nodup_range fun i m => a i (mem_range.1 m))⟩
variable (o P ι cf R od) in
/-- onl: the headers of the line. Each signature of au is from a logged press of the line or from a press off the line. -/
structure KLog (D : List (Call W)) (Sg : W × W → Prop) (au : W) (k0 : W → W) (onl : Hd W → Bool) (L : List (Kp W)) : Prop where
  run : ∀ p ∈ L, KRun o ι cf R od D au k0 p ∧ onl p.1.hd = true
  sig : ∀ m, Sg (au, m) → (∃ p ∈ L, p.1.msg o P = m) ∨ ∃ q, OffRun o ι cf D au q ∧ onl q.hd = false ∧ q.msg o P = m
namespace Fam
variable {F : Fam o P Hs} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {onl : Hd W → Bool} {L : List (Kp W)} {z : WB W}
variable (o P) in
abbrev KOn (L : List (Kp W)) (p : Kp W) (z : WB W) : Prop := p ∈ L ∧ p.1.hd.m o P = z.b.m o P
variable (o P) in
/-- one founding of key x -/
def OneX (L : List (Kp W)) (x : W) (Z : List (WB W)) : Prop := Z.Pairwise fun y z => ∀ p p', KOn o P L p y → KOn o P L p' z → x ∈ p.2.orgs.map (·.1) → x ∈ p'.2.orgs.map (·.1) → False
variable (F R D) in
/-- the abstract view, for a choice ps of one press a bundle -/
noncomputable def ks (ps : WB W → Kp W) : KS (WB W) (Note W) W W (Lg W) (Mx W) := ⟨(·.t), fun z => (ps z).2.leads.map fun h => (h.n, h.D o),
  fun z => (ps z).2.chgs.map fun g => (g.n, g.D o (rsOf o R (ps z).2)), fun z => (ps z).2.orgs.map (·.1), fun z => (ps z).2.ms, occ o D, (R.kx ·.2),
  fun x => (zero o, R.o0 x), fun n z => n ∈ (F.mv z).ins, fun z => ∀ i < (rsOf o R (ps z).2).length, i ∈ (ps z).2.idx⟩
variable (c : Cx o P D) (H : F.Ok Sg D lv vs Z M)
include c H
/-- with the dummy, one founding on x, from the premise that logged origin presses on x have one date -/
theorem Ok.oneX (i : ∀ t, IsD ι (F.N t)) (r : ∀ p ∈ L, KRun o ι cf R true D au k0 p) {x}
    (B : ∀ p ∈ L, ∀ p' ∈ L, ∀ b b', (x, b) ∈ p.2.orgs → (x, b') ∈ p'.2.orgs → b = b') : OneX o P L x Z :=
  (nodup_flatMap.1 (H.donce c i).1).2.imp_of_mem fun {y z} my mz g p p' a a' u u' => by
    obtain ⟨⟨_, b⟩, l, e⟩ := mem_map.1 u; obtain ⟨⟨_, b'⟩, l', e'⟩ := mem_map.1 u'; cases e; cases e'
    cases B p a.1 p' a'.1 _ _ l l'
    exact g ((H.body y my).1.dfiled (cx c _) (i _) (r p a.1).run a.2 (((r p a.1).kl.org _ l).2.2 rfl))
      ((H.body z mz).1.dfiled (cx c _) (i _) (r p' a'.1).run a'.2 (((r p' a'.1).kl.org _ l').2.2 rfl))
/-- A press is not mined beside another bundle that spends one of its leads, in either order. -/
theorem Ok.deadX (r : KRun o ι cf R od D au k0 p) {h} (m : h ∈ p.2.leads) : Z.Pairwise fun y z =>
    ¬ (h.n ∈ (F.mv y).ins ∧ p.1.hd.m o P = z.b.m o P) ∧ ¬ (p.1.hd.m o P = y.b.m o P ∧ h.n ∈ (F.mv z).ins) :=
  have f : ∀ {z}, z ∈ Z → p.1.hd.m o P = z.b.m o P → h.n ∈ (F.mv z).ins := fun mz e => (r.run.sees (cx c _) (H.body _ mz).1 r.kl.whole e).1 ▸ (r.kl.head h m).2.1
  (H.ins_once c).imp_of_mem fun my mz g => ⟨fun a => g _ a.1 (f mz a.2), fun a => g _ (f my a.1) a.2⟩
variable (G : KLog o ι cf R od P D Sg au k0 onl L)
include G
/-- the bundles with headers in onl and a cell on au are those with the txid of a logged press -/
theorem Ok.khas (m : z ∈ Z) : (z.ln au onl = true ↔ ∃ p, KOn o P L p z) ∧ (z.on au = true → z.ln au onl = true ∨ ∃ q, OffRun o ι cf D au q ∧ q.hd = z.b.toHd) := by
  have a : z.on au = true → (∃ p, KOn o P L p z) ∧ onl z.b.toHd = true ∨ ∃ q, OffRun o ι cf D au q ∧ q.hd = z.b.toHd ∧ onl z.b.toHd = false := fun on => by
    obtain ⟨q, ⟨p, mp, rfl⟩ | ⟨u, v⟩, e⟩ := (H.body z m).1.has (ι := ι) (Q := fun q => (∃ p ∈ L, p.1 = q) ∨ OffRun o ι cf D au q ∧ onl q.hd = false) (cx c _)
      (fun m s => (G.sig m s).elim (fun ⟨p, a, b⟩ => ⟨_, .inl ⟨p, a, rfl⟩, (G.run p a).1.run, b⟩) fun ⟨q, a, b, e⟩ => ⟨q, .inr ⟨a, b⟩, a.1, e⟩) on
    · exact .inl ⟨⟨p, mp, congrArg _ e⟩, e ▸ (G.run p mp).2⟩
    · exact .inr ⟨q, u, e, e ▸ v⟩
  simp only [WB.ln, Bool.and_eq_true]
  refine ⟨⟨fun g => ((a g.1).resolve_right fun ⟨_, _, _, e⟩ => by simp [e] at g).1, fun ⟨p, op⟩ => ?_⟩, fun on => (a on).imp (⟨on, ·.2⟩) fun ⟨q, u, e, _⟩ => ⟨q, u, e⟩⟩
  obtain ⟨r, n⟩ := G.run p op.1; obtain ⟨_, d, _⟩ := r.run.dev (cx (F := F) c z.t)
  exact ⟨(r.run.sees (cx c _) (H.body z m).1 r.kl.whole op.2).2.2, (cx c _).dev_hd (H.body z m).1 d op.2 ▸ n⟩
/-- a lead is an input of z and a change of a lower bundle of the line, under its label; z: any body witnessed at an anchor of the chain -/
theorem Ok.kpX (hz : F.B Sg D z) (an : Anch o P Hs lv vs z) (r : KRun o ι cf R od D au k0 p) (e : p.1.hd.m o P = z.b.m o P) {h} (m : h ∈ p.2.leads) :
    h.n ∈ (F.mv z).ins ∧ ∃ y ∈ Z.filter (·.ln au onl), y.t < z.t ∧ ∀ p', KOn o P L p' y → h.n ∈ p'.1.acts false ∧ ∃ g ∈ p'.2.chgs, g.n = h.n ∧ g.D o (rsOf o R p'.2) = h.D o := by
  obtain ⟨s, a, ps, rc⟩ := r.kl.head h m; simp only [hlC, cons_subset, append_subset] at s
  have mi : h.n ∈ (F.mv z).ins := (r.run.sees (cx c _) hz r.kl.whole e).1 ▸ a
  obtain ⟨nz, y, my, lt, on, g⟩ := H.kp0 (ι := ι) c hz an mi s.2.1.1 s.2.2 ps
  refine ⟨mi, y, mem_filter.2 ⟨my, ((H.khas c G my).2 on).resolve_right fun ⟨q, u, e'⟩ => not_offLine c u (g q · · (congrArg _ e')) nz s.2.1.2 rc⟩, lt, fun p' op => ?_⟩
  have r' := (G.run p' op.1).1; have k := r'.kl; have mo := g _ r'.run k.whole op.2
  obtain ⟨u, mu, eu⟩ := (k.outs.2 _ mo).resolve_right (c.other k.outs.1 mo nz s.2.1.2 rc)
  exact ⟨mo, u, mu, eu, c.padL (append_subset.1 (cons_subset.1 (k.chg u mu).1).2).1 s.2.1.1 ((k.chg u mu).2.symm.trans (eu ▸ ps))⟩
/-- With no founding premise, a mined bundle of the line files the origin of the root key or spends a change of a lower one. -/
theorem Ok.findX (i : ∀ t, IsD ι (F.N t)) (m : z ∈ Z.filter (·.ln au onl)) : k0 R.root ∈ F.dks z ∨
    ∃ y ∈ Z.filter (·.ln au onl), y.t < z.t ∧ ∀ p', KOn o P L p' y → ∃ g ∈ p'.2.chgs, g.n ∈ (F.mv z).ins := by
  obtain ⟨m, l⟩ := mem_filter.1 m; obtain ⟨p, op⟩ := (H.khas c G m).1.1 l; have r := (G.run p op.1).1
  rcases r.kl.some with n | ⟨b, e⟩
  · obtain ⟨h, mh⟩ := exists_mem_of_ne_nil _ n
    obtain ⟨u, y, my, lt, g⟩ := H.kpX c G (H.body z m).1 (H.body z m).2 r op.2 mh
    exact .inr ⟨y, my, lt, fun p' a => let ⟨_, v, a, e, _⟩ := g p' a; ⟨v, a, e ▸ u⟩⟩
  · exact .inl (mem_map.2 ⟨_, (H.body z m).1.dfiled (cx c _) (i _) r.run op.2 e, rfl⟩)
/-- The label of every lead of a mined press stands for a forest. -/
theorem Ok.trueX (t : Nat) : ∀ z ∈ Z, z.t = t → ∀ p, KOn o P L p z → ∀ h ∈ p.2.leads, ∃ ls, Lab o D (h.D o) ls := by
  induction t using Nat.strongRecOn with | _ t ih =>
  rintro z m rfl p op h mh
  obtain ⟨_, y, my, lt, g⟩ := H.kpX c G (H.body z m).1 (H.body z m).2 (G.run p op.1).1 op.2 mh
  obtain ⟨my, l⟩ := mem_filter.1 my
  obtain ⟨p', op'⟩ := (H.khas c G my).1.1 l
  obtain ⟨_, u, mu, _, e⟩ := g p' op'
  exact e ▸ ((G.run p' op'.1).1.kl.loc c (ih _ lt y my rfl p' op')).1 u mu
variable {ps : WB W → Kp W} (ch : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z) z) {x : W} (one : OneX o P L x Z)
include ch one
/-- KS.Laws.path and KS.Laws.walk hold of the chain, for ANY choice of one logged press a bundle -/
theorem Ok.lineX : (ks R D F ps).Laws x (Z.filter (·.ln au onl)) where
  sorted := H.sorted.filter _
  once := (H.ins_once c).filter _
  one := (Pairwise.filter _ one).imp_of_mem fun a b g => g _ _ (ch _ a) (ch _ b)
  nd z m := have k := (G.run _ (ch z m).1).1.kl
    ⟨by simpa only [ks, map_map, Function.comp_def] using k.nd.1, k.nd.2.1, forall_mem_map.2 fun g m => (k.org g m).2.1, fun m h => (k.mo m h).2.1⟩
  head z m := forall_mem_map.2 fun h mh => have b := H.body z (mem_filter.1 m).1
    let ⟨u, y, my, lt, g⟩ := H.kpX c G b.1 b.2 (G.run _ (ch z m).1).1 (ch z m).2 mh
    let ⟨_, v, a, e, f⟩ := g _ (ch y my); ⟨u, y, my, lt, mem_map.2 ⟨v, a, Prod.ext e f⟩⟩
  loc z m := by
    simpa only [ks, KS.pool, flatMap_map, map_map, Function.comp_def] using ((G.run _ (ch z m).1).1.kl.loc c (H.trueX c G _ z (mem_filter.1 m).1 rfl _ (ch z m))).2
omit one in
theorem Ok.mo {m : Mo W} (h : m ∈ (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x)) : ∃ z ∈ Z.filter (·.ln au onl), m ∈ (ps z).2.ms ∧ MoOk o D R.dt m ∧
    R.nm m.2.1.2 = R.nm m.1.2 + m.2.2.up.toNat ∧ (m.2.2.look = true ∨ m.2.2.all = true → (ps z).2.lines ++ (ps z).2.ext ⊆ m.items) ∧
    (∀ y ∈ m.items, R.dt y = (ps z).2.date) ∧ ((∃ w ∈ m.2.2.past, R.kx w = x ∧ R.nm w + R.r0 ≤ R.nm m.1.2) ∨ m.2.2.base = zero o) ∧ (∀ y ∈ m.2.2.add, R.kx y ≠ x) ∧ (x ≠ zero o → m.2.2.up = !m.2.2.look) ∧
    (m.2.2.up = true → (ps z).2.lines ++ (ps z).2.ext ≠ []) ∧ (R.isL m.2.1.2 = true → m.2.1.2 ∈ (ps z).2.lines) :=
  let ⟨z, mz, h⟩ := mem_flatMap.1 h; have k := (G.run _ (ch z mz).1).1.kl.mo m (mem_filter.1 h).1
  have e : R.kx m.1.2 = x := beq_iff_eq.1 (mem_filter.1 h).2; ⟨z, mz, (mem_filter.1 h).1, k.1, e ▸ k.2.2⟩
/-- A mined move on x showed the newest items of the list appended by the mined moves on x before it, down to the first item. -/
theorem Ok.shownX {A m B} (e : (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x) = A ++ m :: B) :
    m.2.2.past <+: A.reverse.flatMap Mo.items ++ [R.o0 x] ∧ (A.reverse.flatMap Mo.items ++ [R.o0 x]).Pairwise (fun a b => R.dt b ≤ R.dt a) ∧
      (m.2.2.base = zero o → A.reverse.flatMap Mo.items ++ [R.o0 x] <+: m.2.2.past) := by
  obtain ⟨_, w, _⟩ := (H.lineX c G ch one).walk
  have k : ∀ n ∈ A ++ m :: B, MoOk o D R.dt n := fun n h => let ⟨_, _, _, g, _⟩ := H.mo c G ch (e ▸ h); g
  rw [e] at w
  refine w.log c A (I := []) k rfl (cons_subset.2 ⟨?_, nil_subset _⟩) (by simp)
  cases A <;> (have := (k _ (.head _)).1 (.head _); rwa [← w.1] at this)
/-- If the number rose fewer than r0 times since the earlier move, the later showed all items from the earlier on -/
theorem Ok.onceW {A m B m' C} (e : (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x) = (A ++ m :: B) ++ m' :: C)
    (n : R.nm m'.1.2 < R.nm m.2.1.2 + R.r0 ∨ m'.2.2.base = zero o) : (m :: B).reverse.flatMap Mo.items <+: m'.2.2.past := by
  obtain ⟨u, _, v⟩ := H.shownX c G ch one e
  have k := fun y (h : y ∈ (A ++ m :: B) ++ m' :: C) => H.mo c G ch (e ▸ h)
  obtain ⟨_, _, _, _, _, _, _, r, _⟩ := k m' (by simp)
  have p : (m :: B).reverse.flatMap Mo.items <+: (A ++ m :: B).reverse.flatMap Mo.items ++ [R.o0 x] := ⟨A.reverse.flatMap Mo.items ++ [R.o0 x], by simp⟩
  by_cases z : m'.2.2.base = zero o; exact p.trans (v z)
  refine (prefix_or_prefix_of_prefix p u).resolve_right fun g => ?_
  obtain ⟨w, mw, kw, lw⟩ := r.resolve_right z
  obtain ⟨y, my, h⟩ := mem_flatMap.1 (g.subset mw); rw [mem_reverse] at my
  obtain ⟨_, wk, _⟩ := (H.lineX c G ch one).walk; rw [e, append_assoc, cons_append] at wk
  have := wk.mono (μ := (R.nm ·.2)) (fun n h => let ⟨_, _, _, _, g, _⟩ := k n (by simp only [mem_append, mem_cons] at h ⊢; grind); g ▸ Nat.le_add_right ..) y (mem_append_left (m' :: C) my)
  obtain ⟨_, _, _, _, _, _, _, _, a, _⟩ := k y (mem_append_left _ (mem_append_right _ my))
  cases (mem_cons.1 h).resolve_right (a w · kw); have := n.resolve_right z; omega
/-- no invented line: an item on x that a mined page shows as a line is the first item or a line of a mined press -/
theorem Ok.trueL {A m B} (e : (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x) = A ++ m :: B) {y} (my : y ∈ m.2.2.past) (k : R.kx y = x) (l : R.isL y = true) :
    y = R.o0 x ∨ ∃ z ∈ Z.filter (·.ln au onl), y ∈ (ps z).2.lines := by
  refine (mem_append.1 ((H.shownX c G ch one e).1.subset my)).symm.imp mem_singleton.1 fun h => ?_
  obtain ⟨n, mn, h⟩ := mem_flatMap.1 h
  obtain ⟨z, mz, _, _, _, _, _, _, a, _, _, g⟩ := H.mo c G ch (m := n) (e ▸ mem_append_left _ (mem_reverse.1 mn))
  cases (mem_cons.1 h).resolve_right (a y · k); exact ⟨z, mz, g l⟩
/-- The mined moves on x that raise (Ok.mo: the lines, if x is not 0) have numbers n0, n0 + 1, ..; a bundle holds at most one move on x (holders lie in rising blocks: Laws.path). -/
theorem Ok.chanX : let l := ((Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x)).filter (·.2.2.up)
    l.map (R.nm ·.1.2) = range' (R.nm (R.o0 x)) l.length ∧ ∀ z ∈ Z.filter (·.ln au onl), ((ks R D F ps).mx x z).length ≤ 1 := by
  obtain ⟨_, w, _⟩ := (H.lineX c G ch one).walk
  refine ⟨w.count (μ := (R.nm ·.2)) fun m h => let ⟨_, _, _, _, g, _⟩ := H.mo c G ch h; g, fun z m => ?_⟩
  have := nodup_iff_count_le_one.1 (G.run _ (ch z m).1).1.kl.nd.2.2 x
  rwa [count_eq_countP, countP_map, countP_eq_length_filter] at this
end Fam
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.Ok.oneX
#print axioms LedgerRules.Safe.Fam.Ok.deadX
#print axioms LedgerRules.Safe.Fam.Ok.findX
#print axioms LedgerRules.Safe.Fam.Ok.lineX
#print axioms LedgerRules.Safe.KS.Laws.walk
#print axioms LedgerRules.Safe.Fam.Ok.chanX
#print axioms LedgerRules.Safe.Fam.Ok.onceW
#print axioms LedgerRules.Safe.Fam.Ok.trueL
