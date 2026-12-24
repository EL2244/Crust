import SharedAccounts.PayerFloor
import SharedAccounts.HostsExample
/-! found with no honest host, on the floor's rows: tau = H(tau', X), no height; X = 0 (off) or one path of dH steps climbed twice. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d tl : Nat} {m : Mask W} {KL : W → W × W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W} {iss : W → List (Card W)}
variable (F D tl) in
def FlrJ (z : WB W) : Prop := ∀ j < z.c, (z.vw j).clr (val o) (z.x o (F.at' z.t) j) = true → ∃ t X, (tl, [t, X]) ∈ D ∧ (z.vw j).tr = o.H tl [t, X] ∧
  (X = zero o ∨ ∃ y p, p.length = P.dH ∧ floorOk o P X (z.vw j).rt y p = true ∧ climbC o DomainTagNumber.nd y p ++ climbC o DomainTagNumber.nd y (leftOf o p) ⊆ D)
variable (o P tl) in
/-- check 127: one cell opens, its rho opens to X, the page's X' climbs under X -/
def devJ (As : List W) (j : Nat) (l : Lk W) (t X gr X' y : W) (s : List (Bool × W)) : Bool :=
  As[j]? == some (l.cell (val o) P) && l.rho == o.H DomainTagNumber.r [o.H tl [t, X], gr] && (P.off (.slot 127) || floorOk o P X' X y s)
theorem floor_join {bad Lg Lf} (w : World F D r d m KL lv vs Z M iss bad Lg Lf) {sd x en j0 vf mk0 e pt pk X' j l t X gr y0 s} (mi : x ∈ iss sd) (h : shw o P Hs d sd x en j0 vf mk0 e pt = some (pk, X'))
    (sc : shwC F d sd x vf mk0 e pt ⊆ D) (mz : z ∈ Z) (fl : FlrJ F D tl z) (dv : devJ o (F.at' z.t) tl z.b.As j l t X gr X' y0 s = true)
    (dc : (tl, [t, X]) :: (DomainTagNumber.r, [o.H tl [t, X], gr]) :: (linkC o (F.at' z.t) l ++ (climbC o DomainTagNumber.nd y0 s ++ climbC o DomainTagNumber.nd y0 (leftOf o s))) ⊆ D) :
    ∃ J en, join o P KL r d sd J = some (x, en) ∧ ∃ y, End F D d m KL Z iss bad Lf (J.fill o P KL sd) y ∧ y.t < z.t := by
  have c := w.c; have c' := cx (F := F) c z.t
  simp only [shw, c.ok.on, Option.ite_none_right_eq_some, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨_, sg⟩, v⟩, pl⟩, -, rfl⟩ := h
  simp only [shwC, cons_subset, append_subset] at sc
  obtain ⟨s1, ⟨_, s3⟩, s4⟩ := sc
  have nz : Hs.Nf (val o) mk0 e ≠ zero o := let ⟨_, _, t⟩ := nf_tag (F.N 0) s3; c.nz t
  simp only [devJ, c'.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at dv
  obtain ⟨⟨ea, er⟩, d1⟩ := dv
  simp only [cons_subset] at dc
  obtain ⟨a1, a2, a3⟩ := dc
  have hz := (w.H.body z mz).1
  obtain ⟨i, lt, cl, ei⟩ := hz.clears c' (List.getElem?_eq_some_iff.1 ea).1
  obtain ⟨vi, _, cs, _⟩ := hz.v i lt
  have et := (c.two (cs (by simp [callsV])) a2 ((vi.rho cl).symm.trans (ei.trans ((hz.opens c' ea (append_subset.1 a3).1).symm.trans er)))).1
  obtain ⟨t', X2, b1, b2, b3⟩ := fl i lt cl
  obtain rfl := (c.two b1 a1 (b2.symm.trans et)).2
  have sl : s.length ≤ P.dH := by simp only [floorOk, Bool.and_eq_true, decide_eq_true_eq] at d1; exact d1.1.1
  obtain ⟨q1, l1, c1, rfl, _⟩ := c.lift (g := P.dH - s.length) nz pl s4 (by omega) (by omega) (climb_val (o := o) .. ▸ d1) (append_subset.1 a3).2
  obtain ⟨y1, p1, p2, ho, hc⟩ := b3.resolve_left (c.nc.climb_nz _ _ nz c1)
  obtain ⟨q2, l2, c2, e3, _⟩ := c.lift (g := 0) nz l1 c1 (by omega) (by omega) ho hc
  obtain ⟨n, nl, _, _, rt, _⟩ := (w.H.body z mz).2 i lt
  obtain ⟨J, en, jj, _, y, _, yn, ye⟩ := ready w mi sg v s1 s3 c2 l2 (e3.trans rt)
  exact ⟨J, en, jj, y, ye, by omega⟩
end LedgerRules.Safe
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
def blocks (c : List (Blk Nat)) : List Nat := (leaves o P0 c).map (AppendTrees.root (nd o DomainTagNumber.nd) 0 P0.dI)
structure TauScene where
  s : Sc
  l : Lk Nat
  (X gr : Nat)
  k : U
  bs : List Nat
def TauScene.L (t : TauScene) := ups (nd o DomainTagNumber.nd) 0 1 ((blocks ([] :: [] :: (s2.map (·.ch.tail)).getD [])).take t.k.toNat)
def TauScene.sp (t : TauScene) := AppendTrees.path (nd o DomainTagNumber.nd) 0 (P0.dH - 1) t.L 0
def TauScene.vp (t : TauScene) := AppendTrees.path (nd o DomainTagNumber.nd) 0 P0.dH t.bs (t.k.toNat - 1)
def TauScene.vy (t : TauScene) := t.bs.getD (t.k.toNat - 1) 0
/-- deposit, F, three empty blocks, a payment whose tau holds the root of k blocks. a: 1 withhold F; k: the floor signed (0 = none); the device sees the chain with F -/
def sj (a : Nat) (k : U) : Option TauScene := do
  let s ← s2
  let cF := [] :: [] :: s.ch.tail; let c := if a = 1 then [] :: [] :: [] :: [] :: s.ch.drop 3 else cF; let kF := pakV o (avkF o P0 2 s.w.t s.w.lv s.w.vf) s.w.vf
  let p0 ← plan [] hot (pay kk [] [((kF 0).pk o P0, 10), ((kF 1).pk o P0, 11), ((hot 1).pk o P0, 60), ((hot 2).pk o P0, 9)] (-100) 10 ((hot 0).pk o P0) 2)
  let X := AppendTrees.root (nd o DomainTagNumber.nd) 0 P0.dH ((blocks cF).take k.toNat)
  let d ← draft o P0 (fun _ => true) (hot ·.2) (P0.x c.length) (pay kk [(1, ← p0.dr.outs[2]?)] [(s.pk, 50)] 0 10 ((hot 0).pk o P0) 0) 77
  let tr := o.H 251 [5, X]; let rho := o.H DomainTagNumber.r [tr, d.gr]
  let p ← Draft.close o P0 Au .ofNat { d with tr, rho, acts := d.acts.map (·.map fun y => if y.1.sp then y else ({ y.1 with nt.psi := o.H DomainTagNumber.pad [rho, y.2.2.1] }, y.2)) } (range d.acts.length)
  let r ← prv c hot p (Au.sign o 1 1)
  pure ⟨{ s with ch := [r.1] :: c, X := s.X ++ r.2, y := ← r.1.head?, n := ← p.dr.outs[0]? }, p.prev, X, d.gr, k, blocks c⟩
def TauScene.dj (t : TauScene) : List (Call Nat) := (251, [5, t.X]) :: (DomainTagNumber.r, [o.H 251 [5, t.X], t.gr]) :: (linkC o P0 t.l ++ (climbC o DomainTagNumber.nd (t.L.headD 0) t.sp ++ climbC o DomainTagNumber.nd (t.L.headD 0) (leftOf o t.sp)))
def TauScene.EJ (t : TauScene) : List (Call Nat) := t.dj ++ (climbC o DomainTagNumber.nd t.vy t.vp ++ climbC o DomainTagNumber.nd t.vy (leftOf o t.vp))
def TauScene.rj (t : TauScene) (z : WB Nat) : Bool := (z.vw 0).tr == o.H 251 [5, t.X] && (t.X == zero o || t.vp.length == P0.dH && floorOk o P0 t.X (z.vw 0).rt t.vy t.vp)
def TauScene.dv (t : TauScene) (P : Par) (As : List Nat) : Bool := devJ o P 251 As 0 t.l 5 t.X t.gr t.s.X0 (t.L.headD 0) t.sp
def tbj : BT Nat := eval% ((sj 0 3).map fun t => BT.of kk (t.s.D ++ t.EJ)).getD .nil
theorem sj_ok : (sj 0 3).any (fun t => t.s.pre2 && tbj.ok kk (t.s.D ++ t.EJ) && ((shw o P0 HS 2 11 t.s.x t.s.en 77 t.s.vf t.s.mk0 t.s.e t.s.pt).any (·.2 == t.s.X0) && t.s.x ∈ t.s.iss 11 && t.X != t.s.X0) &&
    t.s.Z.any fun z => z.c == 1 && t.rj z && t.dv P0 z.b.As) = true := by decide +kernel
/-- off the chain with F: a signed floor fails the rows; X = 0 passes them and only check 127 refuses -/
theorem del_join : (sj 1 3).any (fun t => t.s.valid && t.dv P0 t.s.y.1.As && t.s.Z.all fun z => !t.rj z) = true ∧
    (sj 1 0).any (fun t => t.s.valid && !t.dv P0 t.s.y.1.As && t.dv (SetupScenes.dev 127) t.s.y.1.As && t.s.Z.any t.rj) = true := by decide +kernel
attribute [local irreducible] mix End
theorem inst_join : ∃ t : TauScene, ∃ z ∈ t.s.Z, ∃ R y, End FF (t.s.D ++ t.EJ) 2 xm KL t.s.Z t.s.iss (· ∈ t.s.bad) t.s.Lf R y ∧ y.t < z.t := by
  obtain ⟨t, e, h⟩ := (Option.any_eq_true _ _).mp sj_ok
  simp only [TauScene.rj, Bool.and_eq_true, Bool.or_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨p, nc⟩, ⟨⟨⟨pk, X⟩, sh, rfl⟩, mi⟩, _⟩, z, mz, ⟨zc, r1, r2⟩, dv⟩ := h
  have bD : t.s.B ⊆ t.s.D ++ t.EJ := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨_, b5⟩, _⟩, _⟩ := bD
  have dc : t.dj ⊆ t.s.D ++ t.EJ := fun _ a => mem_append_right _ (mem_append_left _ a)
  obtain ⟨_, _, _, y, u⟩ := floor_join (world p nc) mi sh b5 mz (fun j hj _ => by
    obtain rfl : j = 0 := by omega
    exact ⟨5, t.X, dc (.head _), r1, r2.imp_right fun q => ⟨_, _, q.1, q.2, fun _ a => mem_append_right _ (mem_append_right _ a)⟩⟩) dv dc
  exact ⟨t, z, mz, _, y, u⟩
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.floor_join
#print axioms LedgerRules.Safe.SetupScenes.inst_join
#print axioms LedgerRules.Safe.SetupScenes.del_join
