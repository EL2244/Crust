import SeedRecovery.PageSizeInstance
import SeedRecovery.LateStart
/-! The hypotheses of funds_pin and funds_pin_late at the sizes of PageSizeInstance: an extra leaf every 8 blocks, and flags that set the prefix 56, 1,024 or 16,384 blocks below the expiry.
    Ledger II starts at height st, on branch 1. Below st the branch is 2, with no extra leaf and no pin rule. A third account mines three bundles that bind no anchor. -/
namespace LedgerRules.Safe.PageSizes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Lean
set_option maxRecDepth 100000
variable {W : Type} [DecidableEq W] (w : Wd W)
abbrev Pn (W : Type) := W × W × U × W × W
structure SP (W : Type) where
  ch : List (Blk W) := []
  X : Tb W := []
  prs : List (SReq W × Evd W (Pn W) (Cl W)) := []
  oth : List (W × W) := []   -- signatures of other accounts
  st : Nat := 0
def PB (st t : Nat) : Par := { PN with branch := if t < st then 2 else 1 }
theorem okB (st t) : (upP PN (PB st t)).Ok := { okN with }
abbrev HB (st t : Nat) := hQuad (upP PN (PB st t)) false false 13 8 2
theorem upB (st t) : upH HN (HB st t) = HB st t := by simp only [upH, hQuad]; congr 1
def SB (st t : Nat) : Sound w.o (upP PN (PB st t)) (upH HN (HB st t)) :=
  let S := hQuad_sound (two := false) (cv := false) w.o (okB st t) nofun 13 8 2 w.k.ord w.k.num (split_plain w.o _)
  ⟨S.cut, S.nfC, S.chkC, S.fileC, S.exp, S.nf_tag, S.nf_inj, by rw [upB]; exact S.once⟩
def FP (st : Nat) : Fam w.o PN HN := ⟨PB st, HB st, fun _ => box, fun t => .plain (SB w st t) rfl, fun _ => rfl, okB st⟩
def kP : Kit W := { w.k with P := PN, ok := okN, two := false, hl := nofun, slot := fun N => .plain N rfl }
def backN (f : W) : Option Nat := [(w.n 1, 56), (w.n 2, 1024), (w.n 3, 16384)].lookup f
def ixN (h : Nat) : W := w.o.H 45 [w.n h]
def lnN (h : Nat) : W := w.o.H 47 [w.n h]
def bk1 (b : Blk W) : Bk W := ⟨b.flatten.map (·.1, zero w.o), [], b.leaves.length⟩
variable (s : SP W)
def SP.cm : List (Blk W × List (Mt W)) := s.ch.map (·, [])
def bkP := s.ch.reverse.map (bk1 w)
def exP (h : Nat) : List W := if s.st ≤ h then exX w.o (FP w s.st).at' 8 (ixN w) (lnN w) (bkP w s) h else []
def lvP := leavesM (mbX w.o (exP w s) s.cm)
def goP (a : Ak W (Cl W)) : Option (Plan W × SP W) := do
  let o := w.o; let ar := archS o PN HN (FP w s.st).sch (mbX o (exP w s) s.cm); let an ← ar.ancs[a.h]?; let R := rtOf o PN (lvP w s) a.h
  let (p, ev) ← plan w a R; let p := p.withMemo p.q.hd.memo (pinW o (zero o) (w.n 1) (an.word o PN))
  let r ← ChainCircuits.prove o PN HN ar (fun j => (kj w a.sd j).nk) p [] 10000 s.ch.length
  pure (p, { s with ch := [r.1] :: s.ch, X := ← steps (kP w) s.X r.2, prs := (p.q, ⟨R, ev.z, (zero o, w.n 1, .ofNat (PN.x a.h), an.hr, an.sp), ev.ys⟩) :: s.prs })
/-- a bundle of account 3, on the branch in force, whose transparent digest is lane: a deposit, or a spend of the note i; gives its fee note -/
def strP (salt : Nat) (lane : W) (i : Option (Nat × Note W)) : Option ((Nat × Note W) × SP W) := do
  let o := w.o; let t := s.ch.length
  let a : Ak W (Cl W) := { sd := 3, salt, h := t, sl := i.elim (void w) (fun i => .sp i.1 i.2) :: replicate 3 (void w), y := none, coin := if i.isSome then 0 else salt }
  let (p, _) ← plan w a (zero o)
  let p : Plan W := { p with q.hd := { p.q.hd with lane, branch := (PB s.st t).branch } }
  let r ← ChainCircuits.prove o PN HN (archS o PN HN (FP w s.st).sch (mbX o (exP w s) s.cm)) (fun j => (kj w 3 j).nk) p [] 10000 t
  pure (← chg w a p, { s with ch := [r.1] :: s.ch, X := ← steps (kP w) s.X r.2, oth := (p.q.tau.getD (au w 3), p.q.msg o PN) :: s.oth })
/-- the call that gives an unpinned transparent digest, in the prototype's domain for it -/
def laneC : Call W := (217, [w.n 5])
def clP (t h : Nat) : Option (Cl W) := do
  let o := w.o; let bs := bkP w s; let B ← bs[t]?; let b := (← B.bs[0]?).1; let c := (b.pairs, pathOf o DomainTagNumber.wt 0 (b.cellW o PN) 0)
  let e := t / 8 * 8 + 7; let l ← (lvP w s)[e]?
  pure ⟨c, c, (b.wtxIn o PN (zero o)).take 4, .ofNat B.bs.length, 0, .ofNat B.nl, blkPath o (B.ws o PN) [] 0, ixN w e, lnN w e, ((bs.drop (e - 7)).take 8).map (·.head o PN), t % 8,
    pathOf o DomainTagNumber.nd PN.dI l (l.length - 1) ++ pathOf o DomainTagNumber.nd PN.dH (((lvP w s).take h).map (root o DomainTagNumber.nd PN.dI)) e⟩
def SP.idle (n : Nat) : SP W := { s with ch := replicate n [] ++ s.ch }
omit s in
/-- account 3 deposits at height 4 under the digest old, spends at 19 with no transparent part and deposits at 20; account 1 deposits at 18 and pays at 34 and 50 -/
def storyP (st : Nat) (old : W) : Option (SP W) := do
  let o := w.o; let X := XN w
  let a : Ak W (Cl W) := { sd := 1, salt := 11, h := 8, sl := replicate 4 (void w), y := none, coin := 11 }
  let (f, s) ← strP w (SP.idle { st } 4) 21 old none
  let (p, s) ← goP w (s.idle 13) a
  let i ← chg w a p; let a : Ak W (Cl W) := payN w 12 24 (.sp i.1 i.2) (fatN w) 300000
  let (_, s) ← strP w s 22 (zero o) f
  let (_, s) ← strP w s 23 (o.H (laneC w).1 (laneC w).2) none
  let (p, s) ← goP w (s.idle 13) a
  let s := s.idle 15; let n ← outN w p; let c ← chg w a p; let f := Ver.Pay.face o X (vr w 1) n.psi (fatN w : Pay W (Cl W))
  pure (← goP w s (payN w 13 40 (.sp c.1 c.2) (.thin f.1 f.2.1 f.2.2.1 ⟨n.psi, X.ht o f.2.2.2, n.v, i.1, i.2.rcm, i.2.psi, 0, ← clP w s 34 40⟩ [w.n 2000, w.n 2001]) 40000)).2
abbrev BP := bsP w.o PN (XN w).off 8
variable (B : Bs W (Pn W) (Cl W))
def lP := s.prs.map (fun p => (p.1.tau.getD (au w 1), p.1.msg w.o PN)) ++ s.oth
def lsP (p : SReq W × Evd W (Pn W) (Cl W)) := (XN w).check w.o PN HN B (au w 1) (vr w 1) p.1 p.2
def dP := (clearX (FP w s.st) (exP w s) s.cm ++ ixC w.o (FP w s.st).at' 8 (ixN w) (lnN w) (bkP w s)) ++ (s.X.flatMap (witC (NN w).sc) ++
  (s.prs.flatMap (fun p => devC (NN w).sc (au w 1) p.1 ++ chkC w.o PN (XN w) (bcP w.o PN) (NN w).nfC (au w 1) (vr w 1) p.1 p.2) ++ (shwC w.o PN (XN w) (au w 2) (vr w 2) jN ++ [laneC w])))
def mP := (blocks s.cm).zipIdx.flatMap fun B => B.1.zipIdx.flatMap fun b => (s.prs.filter fun p => p.1.hd == b.1.toHd).map (·, B.2, b.2, b.1)
omit s B in
def runP (st : Nat) : List (MB W) → Option (St W (HN.S W))
  | [] => some (genesis w.o PN HN)
  | b :: r => (runP st r).bind fun s => (applyS w.o PN HN (FP w st).sch s b).toOption
omit s B in
theorem runP_ok {st} : ∀ {ch s}, runP w st ch = some s → ChainS w.o PN HN (FP w st).sch ch s
  | [], _, e => by cases e; exact .nil
  | b :: r, s, e => by
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 e
    refine .cons (runP_ok a) ?_
    cases q : applyS w.o PN HN (FP w st).sch s0 b <;> rw [q] at e <;> cases e; rfl
omit s B in
theorem R_at (st t f x) : R w.o ((FP w st).at' t) (upH HN ((FP w st).h t)) ((FP w st).Au t) f x = R (kP w).o (kP w).P HN box f x := by
  have u : ∀ ls a, unlift w.o ((FP w st).at' t) a ls = unlift (kP w).o (kP w).P a ls := fun ls => by induction ls with
    | nil => exact fun _ => rfl
    | cons l r ih => intro a; simp only [unlift, ih]; rfl
  have c : @Hist.chk (HB st t) = @Hist.chk HN := by
    funext _ _ _ A hr e ps rs
    have q : ∀ rs lv pv k, runsQuad A (upP PN (PB st t)) false 13 hr lv pv k rs = runsQuad A PN false 13 hr lv pv k rs := fun rs => by
      induction rs with
      | nil => intros; rfl
      | cons r rs ih => intros; simp only [runsQuad, ih]; rfl
    simp only [hQuad, chkQuad, innerQuad, q]; rfl
  rw [show upH HN ((FP w st).h t) = { HN with build := (HB st t).build } by simp only [FP, upH, c]; rfl]
  cases f <;> cases x <;> first | (simp only [R, u]; rfl) | rfl
def shapeP := (mP s).map fun y => (y.2.1, ((lsP w B y.1).getD []).map fun a => (a.fat, a.nt.v.toNat))
/-- by mined bundle: height, branch, and whether its digest is 0, the value of laneC, and the value of any listed call -/
def lanes := (blocks s.cm).zipIdx.flatMap fun l => l.1.map fun b =>
  (l.2, b.branch.toNat, b.lane == zero w.o, b.lane == w.o.H (laneC w).1 (laneC w).2, (dP w s).any fun c => b.lane == w.o.H c.1 c.2)
def goodP (lb : U → Bool) (t : BT W) : Bool := t.ok w.k (dP w s) && (runP w s.st (mbX w.o (exP w s) s.cm)).isSome && decide (OneUse s.ch) && (bkP w s).all (fun B => B.bs.length < 2 ^ 64 && B.nl < 2 ^ 64) &&
  s.X.all (trueLog (kP w) HN (lP w s)) && s.ch.all (·.flatten.all fun y => (y.1.facts w.o PN y.2.2).all ((s.X.map (·.1)).contains ·)) &&
  (blocks s.cm).zipIdx.all (fun B => B.1.all fun b => !lb b.branch || b.lane == zero w.o || b.lane == w.o.H (laneC w).1 (laneC w).2 || s.prs.any fun p => let e := p.2.b; let h := b.till.toNat - 56
    backN w e.2.1 == some 56 && 56 ≤ b.till.toNat && h ≤ B.2 && p.2.X == rtOf w.o PN (lvP w s) h && b.lane == pinW w.o e.1 e.2.1 (ancOf (val w.o) PN e.2.2.1 p.2.X e.2.2.2.1 e.2.2.2.2)) &&
  s.oth.all (·.1 != au w 1) && s.prs.all (fun p => (sign w.o PN box (fun _ _ => true) (w.n 1) p.1).isSome && (p.1.tau.getD (au w 1) != au w 1 || p.1.tau.isNone) &&
    (lsP w B p).any (·.all fun a => (XN w).shw w.o PN (au w 2) (vr w 2) jN == some (lfp w.o (XN w) a))) &&
  shapeP w s B == [(18, []), (34, [(true, 300000)]), (50, [(false, 40000)])]
def GivesP : Prop := let D := dP w s; let Sg := (· ∈ lP w s)
  Safe.SeedWalletLaws.H1 w.o PN HN (XN w) B D (bcP w.o PN) (NN w).nfC Sg (au w 1) (vr w 1) ∧ (∃ ins, Funds w.o PN HN (XN w) B D (bcP w.o PN) (NN w).nfC Sg (blocks s.cm) ins) ∧
  (∀ y ∈ mP s, ∀ a ∈ (lsP w B y.1).getD [], .cr (lcr w.o (XN w) a jN y.2.1) ∈ (XN w).Rec w.o PN HN (au w 2) (vr w 2) ((blocks s.cm).take (y.2.1 + 1))) ∧
  shapeP w s B = [(18, []), (34, [(true, 300000)]), (50, [(false, 40000)])]
/-- the premises of funds_pin_late on the run -/
structure PremP (lb : U → Bool) (D : List (Call W)) : Prop where
  nc : NC w.o.H (zero w.o) D
  node : NodeLate (FP w s.st) D 8 (ixN w) (lnN w) (bkP w s) (exP w s) s.cm
  wit : ∀ l r, l :: r <:+ s.cm → ∀ y ∈ l.1.flatten, ∀ g ∈ y.1.facts w.o ((FP w s.st).at' r.length) y.2.2,
    ∃ x, True1 w.o ((FP w s.st).at' r.length) (upH HN ((FP w s.st).h r.length)) ((FP w s.st).Au r.length) (· ∈ lP w s) (g, x) ∧ witC ((FP w s.st).N r.length).sc (g, x) ⊆ D
  pin : ∀ z : WB W, (∃ i, At (blocks s.cm) z.t i z.b) → lb z.b.branch = true → Pin w.o PN D (backN w) (lvP w s) z
variable {w s B}
theorem givesP {lb t} (g : goodP w s B lb t = true)
    (fd : PremP w s lb (dP w s ++ ([] : List Unit).flatMap fun _ => []) → ∃ ins, Funds w.o PN HN (XN w) B (dP w s ++ ([] : List Unit).flatMap fun _ => []) (bcP w.o PN) (NN w).nfC (· ∈ lP w s) (blocks s.cm) ins) :
    GivesP w s B := by
  simp only [goodP, Bool.and_eq_true, all_eq_true, any_eq_true, decide_eq_true_eq, contains_iff_mem, Option.isSome_iff_exists, Bool.or_eq_true, bne_iff_ne, Option.any_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, _, rn⟩, one⟩, sz⟩, tl⟩, fa⟩, pn⟩, g0⟩, g⟩, run⟩ := g
  obtain ⟨k1, k⟩ := append_subset.1 (Subset.refl (dP w s)); obtain ⟨k2, k⟩ := append_subset.1 k; obtain ⟨k4, k⟩ := append_subset.1 k; obtain ⟨k5, k6⟩ := append_subset.1 k
  have pr : ∀ p ∈ s.prs, Press w.o PN HN (XN w) B (dP w s) (bcP w.o PN) (NN w).nfC (au w 1) (vr w 1) p.1 p.2 ((lsP w B p).getD []) ∧
      ∀ a ∈ (lsP w B p).getD [], (XN w).shw w.o PN (au w 2) (vr w 2) jN = some (lfp w.o (XN w) a) := fun p m => by
    obtain ⟨⟨⟨_, sg⟩, _⟩, ls, e, b⟩ := g p m; obtain ⟨u, v⟩ := append_subset.1 (fsub' k4 m)
    rw [e]; exact ⟨⟨⟨PN, HN, NN w, box, _, _, _, okN, sg, u, rfl⟩, e, v⟩, b⟩
  have G : Safe.SeedWalletLaws.H1 w.o PN HN (XN w) B (dP w s) (bcP w.o PN) (NN w).nfC (· ∈ lP w s) (au w 1) (vr w 1) := fun m l =>
    let ⟨p, mp, e⟩ := mem_map.1 ((mem_append.1 l).resolve_right fun z => g0 _ z rfl); ⟨_, _, _, (pr p mp).1, (g p mp).1.2.resolve_left (· (congrArg Prod.fst e)), congrArg Prod.snd e⟩
  have mt : mints s.cm = [] := by simp [mints, SP.cm]
  rw [show dP w s ++ ([] : List Unit).flatMap (fun _ => []) = dP w s from append_nil _] at fd
  obtain ⟨ins, f⟩ := fd ⟨BT.nc g1, ⟨fun _ _ m => (mem_ite_nil_right.1 m).2, ⟨_, runP_ok w rn⟩, by simp [bkP, blocks, SP.cm, bk1, Function.comp_def],
      fun B k => ⟨(sz B k).1, by obtain ⟨_, _, rfl⟩ := mem_map.1 k; exact (by decide : 0 < 2 ^ 64), (sz B k).2⟩, ⟨by simpa [SP.cm, Function.comp_def] using one, by simp [mt]⟩, by simp [mt], k1⟩,
    fun l r u y my f mf => by
      obtain ⟨x, mx, rfl⟩ := mem_map.1 (u.subset (.head _)); obtain ⟨⟨_, z⟩, mz, rfl⟩ := mem_map.1 (fa x mx y my f mf)
      have tw := trueLog_ok (kP w) HN (tl _ mz)
      exact ⟨z, ⟨(R_at w ..).symm ▸ tw.1, tw.2⟩, fsub' k2 mz⟩,
    fun z ⟨i, l, a, b⟩ live => by
      rcases pn (l, z.t) (mem_zipIdx_iff_getElem?.2 a) _ (mem_of_getElem? b) with ((u | u) | u) | ⟨p, m, ⟨⟨⟨u0, u1⟩, u2⟩, u3⟩, u4⟩
      · rw [u] at live; cases live
      · exact .inl u
      · exact .inr (.inl ⟨217, by decide, _, k6 (.head _), u⟩)
      have v : pinC w.o PN p.2.b p.2.X ⊆ dP w s := (append_subset.1 (pr p m).1.calls).1
      rw [u3] at u4 v
      exact .inr (.inr ⟨p.2.b, _, u0, u1, u2, u4, v⟩)⟩
  refine ⟨G, ⟨ins, f⟩, fun y m a ma => ?_, run⟩
  simp only [mP, mem_flatMap, mem_map, mem_filter, beq_iff_eq] at m
  obtain ⟨l, a1, b, a2, p, ⟨d, hd⟩, rfl⟩ := m
  exact (f.line ⟨(pr _ d).1, ⟨_, mem_zipIdx_iff_getElem?.1 a1, mem_zipIdx_iff_getElem?.1 a2⟩, congrArg _ hd⟩ ma (.inr G) ((pr _ d).2 a ma) k5).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ => noFailN w x
/-- from genesis, by funds_pin -/
theorem gives0 {t} (z : s.st = 0) (g : goodP w s (BP w) (fun _ => true) t = true) : GivesP w s (BP w) := givesP g fun ⟨nc, n, wt, pn⟩ => by
  have e : exP w s = exX w.o (FP w s.st).at' 8 (ixN w) (lnN w) (bkP w s) := funext fun h => if_pos (z ▸ Nat.zero_le h)
  rw [lvP, e] at pn; rw [e] at n
  exact ((funds_pin okN w.k.num (lawN w) ⟨n.node, n.bs, by decide, n.size, n.fresh, n.mint, n.calls⟩ wt fun z a => pn z a rfl).of_nc nc).imp fun _ => And.right
/-- from height st, by funds_pin_late -/
theorem givesLate {lb t} (g : goodP w s ((BP w).live lb) lb t = true) : GivesP w s ((BP w).live lb) := givesP g fun ⟨nc, n, wt, pn⟩ =>
  ((funds_pin_late okN w.k.num (lawN w) n wt pn).of_nc nc).imp fun _ => And.right
deriving instance ToExpr for SP
@[irreducible] def sP : SP Nat := eval% (storyP wN 0 (wN.o.H (laneC wN).1 (laneC wN).2)).getD {}
/-- beside the three pinned bundles, one has the digest 0 and two the value of a call in another domain -/
theorem pin_page_run : GivesP wN sP (BP wN) ∧
    lanes wN sP = [(4, 1, false, true, true), (18, 1, false, false, true), (19, 1, true, false, false), (20, 1, false, true, true), (34, 1, false, false, true), (50, 1, false, false, true)] :=
  ⟨gives0 (t := eval% BT.of wN.k (dP wN sP)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
#guard (storyP wB 0 (wB.o.H (laneC wB).1 (laneC wB).2)).any fun s => goodP wB s (BP wB) (fun _ => true) (BT.of wB.k (dP wB s))
#print axioms pin_page_run
end LedgerRules.Safe.PageSizes
