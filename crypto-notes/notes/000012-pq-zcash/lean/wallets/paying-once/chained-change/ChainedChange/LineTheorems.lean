import ChainedChange.DatedDummy
import ChainedChange.LineDeviceRule
import ChainedChange.LineInduction
import LedgerRules.SafeNode
/-! What a whole press sees, and where an input with evidence comes from, on witnessed chains, for any history, authority and schedule. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (ι : Bool) (cf : List W → Bool) (od : Bool)
abbrev no : Nat → Bool := fun _ => false
def padC (rho : W) (xs : List W) (D : W) : List (Call W) := [(DomainTagNumber.pad, [rho, o.H tk (xs ++ [D])]), (tk, xs ++ [D])]
def rcmC (s : Nat × List W) (psi : W) : List (Call W) := [(DomainTagNumber.rcm, [o.H s.1 s.2, psi]), s]
def evC (e : LineRules.Ev W) (au : W) : List (Call W) := [(DomainTagNumber.r, [e.tau, e.g o au]), (DomainTagNumber.cm, [o.H DomainTagNumber.k [e.r, e.pk o au], e.psi, e.x]), (DomainTagNumber.k, [e.r, e.pk o au]),
  (DomainTagNumber.pk, [o.H DomainTagNumber.ow [au, e.be], e.n]), (DomainTagNumber.ow, [au, e.be])]
def sdC (q : SReq W) (sds : List (Nat × List W)) : List (Call W) := (q.acts false).flatMap fun m => sds.flatMap (rcmC o · m.psi)
/-- a press off the line: whole range, no output of the line's change form -/
def OffRun (D : List (Call W)) (au : W) (q : SReq W) : Prop := DRun o ι D au q ∧ ∃ sds, offLine o no cf q sds = true ∧ sdC o q sds ⊆ D
/-- a cell of z is on au -/
def WB.on (z : WB W) (au : W) : Bool := (range z.c).any fun k => (z.sw k).au == au
variable {o ι cf od} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W} {au : W}
theorem DRun.notes {q} (r : DRun o ι D au q) {s n} (m : n ∈ q.acts s) : noteC o n ⊆ D := by
  obtain ⟨P', Hs', N', Au', chk, sd, _, ok, i, _, k, rfl, t⟩ := r
  obtain ⟨a, m0, rfl⟩ := mem_map.1 m; obtain ⟨m1, v⟩ := mem_filter.1 m0; obtain ⟨y, my, ma⟩ := mem_flatMap.1 m1
  obtain ⟨j, ej⟩ := getElem?_of_mem ma
  have er : a.vr = none := by simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at v; exact v.1
  refine fun _ m => k ?_
  simp only [devC, cellC, t, Option.getD_none, mem_append, mem_flatMap]
  exact .inl (.inr ⟨y, my, .inl (.inr ⟨(a, j), mem_zipIdx_iff_getElem?.2 ej, by simp only [actC, er]; exact .tail _ m⟩)⟩)
variable (c : Cx o P D)
include c
theorem Cx.padL {r xs d r' xs' d'} (a : padC o r xs d ⊆ D) (b : padC o r' xs' d' ⊆ D) (e : padL o no r xs d = padL o no r' xs' d') : d = d' :=
  (cons.inj (append_inj' (c.nc.args (a (.tail _ (.head _))) (b (.tail _ (.head _))) (c.two (a (.head _)) (b (.head _)) e).2).2 rfl).2).1
theorem Cx.other {q : SReq W} {sds n cs} (x : sdC o q sds ⊆ D) (m : n ∈ q.acts false) (k : n.pk ≠ zero o) (a : rcmC o (tk, cs) n.psi ⊆ D)
    (e : cf cs = true ∧ n.rcm = rcmOf o (tk, cs) n.psi) : ¬ other o no cf sds n = true := fun h => by
  simp only [LineRules.other, Bool.or_eq_true, beq_iff_eq, k, false_or, any_eq_true, Bool.and_eq_true, Bool.false_or] at h
  obtain ⟨s, ms, l, h⟩ := h
  have b : rcmC o s n.psi ⊆ D := fun _ y => x (mem_flatMap.2 ⟨n, m, mem_flatMap.2 ⟨s, ms, y⟩⟩)
  obtain ⟨u, v⟩ := c.nc.args (b (.tail _ (.head _))) (a (.tail _ (.head _))) (c.two (b (.head _)) (a (.head _)) (h.symm.trans e.2)).1
  simp [u, v, e.1] at l
variable (h : BOk Au N Sg D z)
include h
/-- a whole press sees every input and output of each form of its txid, and those forms have a cell on au -/
theorem DRun.sees {q} (r : DRun o ι D au q) (w : whole q = true) (e : q.hd.m o P = z.b.m o P) :
    q.acts true = (z.mv o P).ins ∧ (q.acts false).map (svn o) = (z.mv o P).outs ∧ z.on au = true := by
  obtain ⟨ks, d, _⟩ := r.dev c
  have hd := c.dev_hd h d e; have s := c.shown h d hd
  obtain ⟨lo, hi⟩ : q.lo = 0 ∧ q.hi = q.hd.As.length := by simpa [whole] using w
  have n : q.cells.length = z.c := by simp only [SReq.hi, lo, hd, Nat.zero_add] at hi; exact hi
  have g : rng q = range z.c := by rw [rng, lo, n, range_eq_range']
  refine ⟨by rw [s.ins, g, mv_ins], by rw [s.outs, g, c.mv_outs h], ?_⟩
  have e0 := getElem?_eq_getElem (show 0 < q.cells.length from n ▸ (c.cells h).1)
  obtain ⟨lt, _, _, _, l⟩ := c.press_cell h d hd e0
  have rc := (d.cell _ _ e0).2.1
  have os := (c.rk (rc (.head _)) ((h.v _ lt).2.2.1 (by simp [callsV])) l).2
  obtain ⟨b1, b2, _⟩ := h.bind c lt
  have m := mem_map_of_mem (f := fun p : Po W => p.o) (getElem_mem (show 0 < (z.vw (q.lo + 0)).pos.length from h.plen lt ▸ c.ok.C.1))
  obtain ⟨b, mb, eb⟩ := mem_map.1 (os ▸ m); obtain ⟨b', mb', eb'⟩ := mem_map.1 (b1 ▸ m)
  exact any_eq_true.2 ⟨_, mem_range.2 lt, beq_iff_eq.2 (c.two (b2 b' mb') (rc (mem_cons_of_mem _ (mem_map.2 ⟨_, mb, rfl⟩))) (eb'.trans eb.symm)).1⟩
theorem DRun.out {q} (r : DRun o ι D au q) (w : whole q = true) (e : q.hd.m o P = z.b.m o P) {n : Note W} {v} (k : noteC o n ⊆ D) (m : (n.cm o, v) ∈ (z.mv o P).outs) :
    n ∈ q.acts false := by
  obtain ⟨x, mx, ex⟩ := mem_map.1 ((r.sees c h w e).2.1 ▸ m)
  exact c.note (r.notes mx) k (congrArg Prod.fst ex) ▸ mx
/-- a rho with evidence lies in a body with a cell on au -/
theorem BOk.evid {k} (hk : k < z.c) {e : LineRules.Ev W} (a : evC o e au ⊆ D) (q : (z.vw k).rho = o.H DomainTagNumber.r [e.tau, e.g o au]) : z.on au = true := by
  simp only [evC, cons_subset] at a
  obtain ⟨t, g, m, f, r⟩ := h.rho c hk
  cases (c.two m a.1 (f.symm.trans q)).2
  obtain ⟨x, mx, ex⟩ := root_cm c h r ⟨_, a.2.1, rfl⟩
  obtain ⟨mx, s⟩ := mem_filter.1 mx
  obtain ⟨j, _, y⟩ := h.ap mx
  have u := y.pos
  have e1 := (cons.inj (c.nc.args (u (.head _)) a.2.1 ex).2).1
  obtain ⟨q2, q3, _⟩ := sp_eq (o := o) c.ok.on s x.rho
  simp only [posC, s, ite_true, cons_subset] at u
  have e2 := (c.two u.2.2.2.1 a.2.2.1 (q3 ▸ e1)).2
  have e3 := (c.two u.2.2.1 a.2.2.2.1 (q2 ▸ e2)).1
  obtain ⟨b, mb, eb⟩ := h.handle c y
  exact any_eq_true.2 ⟨j, mem_range.2 y.lt, beq_iff_eq.2 (c.two ((h.bind c y.lt).2.1 b mb) a.2.2.2.2.1 (eb.trans e3)).1⟩
theorem BOk.has {Q : SReq W → Prop} (lg : ∀ m, Sg (au, m) → ∃ q, Q q ∧ DRun o ι D au q ∧ q.msg o P = m) (on : z.on au = true) : ∃ q, Q q ∧ q.hd = z.b.toHd := by
  obtain ⟨k, mk, e⟩ := any_eq_true.1 on
  have hk := mem_range.1 mk
  obtain ⟨q, mq, r, f⟩ := lg _ (beq_iff_eq.1 e ▸ (h.s k hk).2.2)
  obtain ⟨ks, d, _⟩ := r.dev c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tau⟩ := r
  exact ⟨q, mq, (c.press_range h d hk tau f).1⟩
omit c h in
def WB.ln (z : WB W) (au : W) (onl : Hd W → Bool) : Bool := z.on au && onl z.b.toHd
end LedgerRules.Safe
namespace LedgerRules.Safe.Fam
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {ι od : Bool} {cf : List W → Bool} {onl : Hd W → Bool} {au : W}
variable (c : Cx o P D) (H : F.Ok Sg D lv vs Z M)
include c H
/-- an input with evidence is an output of a mined bundle y in a lower block with a cell on au; every whole run on y lists it -/
theorem Ok.kp0 (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {n} (mi : n ∈ (F.mv z).ins) {ev : LineRules.Ev W} {xs d} (s1 : padC o (o.H DomainTagNumber.r [ev.tau, ev.g o au]) xs d ⊆ D)
    (s2 : evC o ev au ⊆ D) (ps : n.psi = padL o no (o.H DomainTagNumber.r [ev.tau, ev.g o au]) xs d) : n.pk ≠ zero o ∧ ∃ y ∈ Z, y.t < z.t ∧ y.on au = true ∧
      ∀ q, DRun o ι D au q → whole q = true → q.hd.m o P = y.b.m o P → n ∈ q.acts false := by
  obtain ⟨a, ma, rfl⟩ := mem_map.1 mi
  have tp : Tag o D DomainTagNumber.pad a.p.f := ⟨_, s1 (.head _), ps⟩
  obtain ⟨m1, sp⟩ := mem_filter.1 ma; obtain ⟨_, _, pa⟩ := h.ap m1
  obtain ⟨_, lt, x, ⟨y, my, rfl, mx⟩ | mx, e1, _, _, e2, _⟩ := H.birth c h an ma
  swap; · cases c.tag tp (e2 ▸ (H.mint _ mx).2.2.2)
  have hy := (H.body y my).1
  rcases mem_append.1 mx with mx | mx
  swap; · cases mem_singleton.1 mx; cases c.tag tp ((show y.A o _ = _ from e2) ▸ hy.AT (cx c _) (by have := (hy.cells (cx c _)).1; omega))
  obtain ⟨a0, m0, rfl⟩ := mem_map.1 mx
  obtain ⟨m2, s0⟩ := mem_filter.1 m0; obtain ⟨k, _, p0⟩ := hy.ap m2
  obtain ⟨f0, f1, f2, f3⟩ := p0.out (cx c _) s0
  exact ⟨c.nz ⟨_, pa.pos (by simp [posC, sp]), (sp_eq (cx c _).ok.on sp a.rho).1⟩, y, my, lt,
    hy.evid (cx c _) p0.lt s2 (c.two f2 (s1 (.head _)) (f3.symm.trans (f1.trans (e2.trans ps)))).1, fun q u w e =>
    u.out (cx c _) hy w e ((cx c _).ap_note pa.pos sp) (mem_map.2 ⟨a0, m0, Prod.ext (f0.trans (e1.trans (note_cm sp).symm)) rfl⟩)⟩
omit H in
theorem not_offLine {q n cs} (u : OffRun o ι cf D au q) (g : DRun o ι D au q → whole q = true → n ∈ q.acts false) (nz : n.pk ≠ zero o) (s : rcmC o (tk, cs) n.psi ⊆ D)
    (rc : cf cs = true ∧ n.rcm = rcmOf o (tk, cs) n.psi) : False := by
  obtain ⟨u, sds, v, x⟩ := u; simp only [offLine, Bool.and_eq_true, all_eq_true] at v
  exact c.other x (g u v.1) nz s rc (v.2 _ (g u v.1))
theorem Ok.ins_once : Z.Pairwise fun y z => ∀ n, n ∈ (F.mv y).ins → n ∈ (F.mv z).ins → False := (H.roots c).imp fun r n a b => by
  have f : ∀ {z}, n ∈ (F.mv z).ins → n.cm o ∈ F.sig.roots z := fun m => by
    obtain ⟨x, ma, rfl⟩ := mem_map.1 m; exact mem_append_left _ (mem_map.2 ⟨x, ma, (note_cm (mem_filter.1 ma).2).symm⟩)
  exact r _ (f b) (f a)
end LedgerRules.Safe.Fam
