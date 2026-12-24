import SeedRecovery.ScenePremises
import SeedRecovery.VersionBalance
/-! A kit with versions 0, 1 (another par), 2 (Decaps errs); branch 2 below height 12, then branch 1 (no floor rows); the extra leaf on or off. -/
namespace LedgerRules.Safe.SeedKitScenes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo LedgerRules.Safe.Ex List Fam Lean
def XV (v : Nat) : Ver Nat := { XD (if v = 2 then [40] else []) with par := if v = 1 then 79 else 77, off := fun _ => false }
theorem lawV {Q : Par} (h : Q.MAX = 1000) (v) : Law o Q (XV v) :=
  ⟨fun _ => rfl, fun a k => by simp [XV, XD, Nat.xor_assoc], fun _ _ => rfl, fun _ _ _ => rfl, by simp only [XV, XD]; split <;> rfl, by rw [h]; decide⟩
theorem noFail {v s m} (h : v ≠ 2) : ¬ Fails (XV v) s m := fun f => f (by simp [XV, XD, h, Nat.xor_assoc])
def br (t : Nat) : U := if t < 12 then 2 else 1
def PB (t : Nat) : Par := { P with branch := br t }
theorem okB (t) : (upP P (PB t)).Ok := { kD.ok with }
def FA : Fam o P HD := ⟨PB, fun _ => HD, fun _ => box, fun t => .plain (hGap_sound o false (okB t) 2 kD.ord kD.num nofun) rfl, fun _ => rfl, okB⟩
abbrev nfA := (FA.N 0).nfC
structure Ak (γ : Type) where
  (v sd salt h till : Nat)
  cells : List (List Sl × Option (Pay Nat γ))
  coin : Nat := 0
  em : SReq Nat → List Nat → List Nat := fun _ m => m
def zOf (salt : Nat) := mix DomainTagNumber.co [salt, 99]
def plan {γ} (a : Ak γ) (R : Nat) (b : U) : Option (Plan Nat × Evd Nat Eβ γ) := do
  let X := { XV a.v with off := fun _ => true, par := (XV a.v).par }; let sl := a.cells.flatMap (·.1); let pub : Int := if a.coin = 0 then 0 else -100
  let hd : Hd Nat := ⟨.ofNat sl.length, [], ofInt pub, b, .ofNat a.till, a.coin, 0, []⟩
  let ins := sl.filterMap fun | .sp _ n => some n | _ => none
  let gr ← if a.coin = 0 then ins.head?.map (·.cm o) else some (hd.u o)
  let tr := if a.h = 0 then a.salt else mix 144 [a.salt, R]; let rho := mix DomainTagNumber.r [tr, gr]; let co (i : Nat) := mix DomainTagNumber.co [a.salt, i]
  let acts : List (Act Nat × Nat × HX Nat) := sl.zipIdx.map fun y => match y.1 with
    | .sp j n => (⟨true, n, co (3 * y.2), none⟩, (key kD a.sd j).bl, 0, j, a.coin == 0 && n.cm o == gr)
    | .out f => (⟨false, f (mix DomainTagNumber.pad [rho, co (3 * y.2 + 1)]), co (3 * y.2), none⟩, co (3 * y.2 + 2), co (3 * y.2 + 1), 0, false)
  let w := sumV ins - sumV ((acts.filter (!·.1.sp)).map (·.1.nt)) - pub
  let z := zOf a.salt; let f := X.feeN o P (au a.sd) (vr a.sd) z 0 0
  let p ← Draft.close o P box (fun x => .ofNat x) ⟨hd, acts.map some, a.salt, au a.sd, tr, gr, rho, f.pk, ofInt w, 1, 0 - 1, some f.rcm⟩ (range sl.length)
  let ev : Evd Nat Eβ γ := ⟨R, z, a.cells.map fun _ => (a.salt, gr), a.cells.map (·.2)⟩
  let es ← (p.q.cells.zip ev.ys).zipIdx.mapM (X.cellE o P HD (⟨fun (_ : Eβ) _ _ => true, fun _ _ _ _ => none⟩ : Bs Nat Eβ γ) (au a.sd) (vr a.sd) p.q R)
  pure (p.withMemo (a.em p.q (X.put o (X.rcd o (X.chg o (vr a.sd)) (← p.q.hd.As.getLast?) [putV o (ofInt w), z]) (es.map (·.1)))), ev)
section
variable {γ : Type}
def adV (v sd j : Nat) : Str Nat := (XV v).adr o P (au sd) (vr sd) j
def fatV (v sd j i : Nat) : Pay Nat γ := .fat (adV v sd j) i [1000]
def payV (v sd salt h till : Nat) (i : Sl) (y : Pay Nat γ) (w : U) : Ak γ := let X := XV v
  { v, sd, salt, h, till, cells := [([i, .out fun psi => let f := Ver.Pay.face o X (vr sd) psi y; X.note o f.1 (X.fp o f.1 f.2.1) f.2.2.1 psi w (X.ht o f.2.2.2)], some y)] }
def shV (v sd salt h till : Nat) : Ak γ := { v, sd, salt, h, till, cells := [([void, void], none)], coin := salt }
def chgV (a : Ak γ) (p : Plan Nat) : Sl := .sp ((XV a.v).jF o ((XV a.v).chg o (vr a.sd)) (zOf a.salt)) (atFee ((p.q.chg o P).getD ⟨0, 0, 0, 0⟩) 1)
/-- thin from 1 to (2, 1) on the opening n, own input i spent at epoch 0 -/
def thinV (v : Nat) (n : Note Nat) (i : Sl) (g : γ) : Pay Nat γ := match i with
  | .sp a m => let f := Ver.Pay.face o (XV v) (vr 1) n.psi (fatV v 2 1 1 : Pay Nat γ); .thin f.1 f.2.1 f.2.2.1 ⟨n.psi, (XV v).ht o [1000], n.v, a, m.rcm, m.psi, 0, g⟩ [2000]
  | _ => fatV 0 0 0 0
end
structure Pv where
  (v sd : Nat)
  q : SReq Nat
  ev : Evd Nat Eβ (Cl Nat)
  deriving ToExpr
structure Sn where
  leaf : Bool := true
  ch : List (Blk Nat) := []
  X : Tb Nat := []
  fl : List (FRow Nat Bool) := []
  prs : List Pv := []
  sig : List (Nat × Nat) := []
  deriving ToExpr
namespace Sn
variable (s : Sn)
def cm : List (Blk Nat × List (Mt Nat)) := s.ch.map (·, [])
def bk : List (Bk Nat) := s.ch.reverse.map Ex.bk
def ex (h : Nat) : List Nat := if s.leaf then exX o FA.at' 2 ixD lnD s.bk h else []
def mb := mbX o s.ex s.cm
def lv := leavesM s.mb
def zb := mkZB FA (fun _ => lk s.X) s.cm
def bods := blocks s.cm
def log : List (Nat × Nat) := s.prs.map (fun p => (p.q.tau.getD (au p.sd), p.q.msg o P)) ++ s.sig
def idle (n : Nat) : Sn := { s with ch := replicate n [] ++ s.ch }
def go (as : List (Ak (Cl Nat))) : Option (List (Plan Nat) × Sn) := do
  let ar := archS o P HD FA.sch s.mb; let rs := ar.views.map (·.root)
  let (ps, b, s) ← as.foldlM (fun y a => do
    let (p, ev) ← plan a (rtOf o P s.lv a.h) (br s.ch.length); let r ← ChainCircuits.prove o P HD ar (nks kD a.sd) p [] 1 s.ch.length; let t := y.2.2
    let t := if a.sd = 3 then { t with sig := (p.au, p.q.msg o P) :: t.sig } else { t with prs := ⟨a.v, a.sd, p.q, ev⟩ :: t.prs }
    pure (y.1 ++ [p], y.2.1 ++ [r.1], { t with X := ← steps kD t.X r.2, fl := ⟨a.salt, rs.getD (a.h - 1) 0, true, pathOf o DomainTagNumber.nd P.dH rs (a.h - 1)⟩ :: t.fl })) ([], ([] : Blk Nat), s)
  pure (ps, Sn.idle { s with ch := b :: s.ch } 1)
def cl (t h : Nat) : Option (Cl Nat) := (Sc.cl { ch := s.ch } t 0 0 0 h).map fun c => let e := t / 2 * 2 + 1; let l := s.lv.getD e []
  { c with q := pathOf o DomainTagNumber.nd P.dI l (l.length - 1) ++ pathOf o DomainTagNumber.nd P.dH ((s.lv.take h).map (root o DomainTagNumber.nd P.dI)) e }
end Sn
def runA : List (MB Nat) → Option (St Nat (HD.S Nat))
  | [] => some (genesis o P HD)
  | b :: r => (runA r).bind fun s => (applyS o P HD FA.sch s b).toOption
theorem runA_ok : ∀ {ch s}, runA ch = some s → ChainS o P HD FA.sch ch s
  | [], _, e => by cases e; exact .nil
  | b :: r, s, e => by
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 e
    refine .cons (runA_ok a) ?_
    cases q : applyS o P HD FA.sch s0 b <;> rw [q] at e <;> cases e; rfl
def Sn.node (s : Sn) : Bool := (runA s.mb).isSome && decide (OneUse s.ch) && s.bk.all (fun B => B.bs.length < 2 ^ 64 && B.ms.length < 2 ^ 64 && B.nl < 2 ^ 64) &&
  s.X.all (trueLog kD HD s.log) && s.ch.all (·.flatten.all fun y => (y.1.facts o P y.2.2).all ((s.X.map (·.1)).contains ·)) &&
  s.prs.all (fun p => (sign o P box (fun _ _ => true) p.sd p.q).isSome) &&
  s.log.all fun y => [1, 2].all fun sd => y.1 != au sd || s.prs.any fun p => p.sd == sd && p.q.tau == none && p.q.msg o P == y.2
def Sn.D (s : Sn) (x : List (Call Nat)) : List (Call Nat) := (clearX FA s.ex s.cm ++ ixC o FA.at' 2 ixD lnD s.bk) ++ (s.X.flatMap (witC ND.sc) ++ (s.prs.flatMap (fun p => devC ND.sc (au p.sd) p.q) ++ x))
theorem fsub {α β} {l : List α} {g : α → List β} {D} (h : l.flatMap g ⊆ D) {a} (m : a ∈ l) : g a ⊆ D := fun _ y => h (mem_flatMap.2 ⟨a, m, y⟩)
theorem R_br (t f w) : R o (upP P (FA.p t)) (upH HD (FA.h t)) (FA.Au t) f w = R kD.o kD.P HD box f w := by
  have u : ∀ ls a, unlift o (upP P (FA.p t)) a ls = unlift kD.o kD.P a ls := fun ls => by induction ls with
    | nil => exact fun _ => rfl
    | cons l r ih => intro a; simp only [unlift, ih]; rfl
  cases f <;> cases w <;> first | (simp only [R, u]; rfl) | rfl
structure Good (s : Sn) (x : List (Call Nat)) : Prop where
  cx : Cx o P (s.D x)
  sub : x ⊆ s.D x
  ix : IXW (s.D x) FA (· ∈ s.log) s.lv (viewsM o P s.mb) s.zb (mkM o P s.cm) 2 ixD lnD s.bk s.ex
  ch : chOf s.zb = s.bods
  run : ∀ p ∈ s.prs, DRun o (s.D x) (au p.sd) p.q
  sig : ∀ sd ∈ [1, 2], ∀ m, (au sd, m) ∈ s.log → ∃ p ∈ s.prs, p.sd = sd ∧ p.q.tau = none ∧ p.q.msg o P = m
theorem good {s : Sn} {x} {t : BT Nat} (n : (t.ok kD (s.D x) && s.node) = true) : Good s x := by
  simp only [Sn.node, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, contains_iff_mem, Option.isSome_iff_exists, Bool.or_eq_true, bne_iff_ne, any_eq_true, beq_iff_eq] at n
  obtain ⟨t, ⟨⟨⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := n
  have cx : Cx o P (s.D x) := ⟨BT.nc t, kD.num, kD.ok⟩
  obtain ⟨k1, k⟩ := append_subset.1 (Subset.refl (s.D x)); obtain ⟨k2, k⟩ := append_subset.1 k; obtain ⟨k3, k4⟩ := append_subset.1 k
  have m : mints s.cm = [] := by simp [mints, Sn.cm]
  refine ⟨cx, k4, linkW (fun _ _ m => (mem_ite_nil_right.1 m).2) cx (runA_ok a) k1 (by simp [Sn.bk, blocks, Sn.cm, Ex.bk, Function.comp_def]) (fun B k => and_assoc.1 (c B k))
    ⟨by simpa [Sn.cm, Function.comp_def] using b, by simp [m]⟩ (by simp [m]) fun l r u y my f mf => ?_, mkZB_eq.2.1,
    fun p mp => let ⟨_, q⟩ := f p mp; ⟨P, HD, ND, box, _, _, _, kD.ok, q, fsub k3 mp, rfl⟩, fun sd ms y l => let ⟨p, mp, h⟩ := (g _ l sd ms).resolve_left (· rfl); ⟨p, mp, and_assoc.1 h⟩⟩
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (u.subset (.head _)); obtain ⟨v, mv, ev⟩ := mem_map.1 (e z mz y my f mf)
  cases q : s.X.find? (·.1 == f) with
  | none => simpa [ev] using find?_eq_none.1 q v mv
  | some w =>
    have ew : w.1 = f := by simpa using find?_some q
    have mw := mem_of_find?_eq_some q; have tw := trueLog_ok _ _ (d w mw)
    exact ⟨w.2, by simp only [lk, q]; rfl, ew ▸ (R_br _ _ _).symm ▸ tw.1, ew ▸ fsub k2 mw, ew ▸ tw.2⟩
theorem Good.facts {s x} (g : Good s x) : Facts o P HD (s.D x) (· ∈ s.log) nfA s.bods (insOfZ FA s.zb) := g.ch ▸ Safe.SeedWalletLaws.facts g.cx g.ix.ok g.ix.lay
def mined {α} (bods : List (List (Body Nat))) (prs : List α) (q : α → SReq Nat) : List (α × Nat × Nat × Body Nat) :=
  bods.zipIdx.flatMap fun B => B.1.zipIdx.flatMap fun b => (prs.filter fun p => (q p).hd == b.1.toHd).map (·, B.2, b.2, b.1)
theorem mined_ok {α bods prs q} {y : α × Nat × Nat × Body Nat} (m : y ∈ mined bods prs q) : y.1 ∈ prs ∧ At bods y.2.1 y.2.2.1 y.2.2.2 ∧ (q y.1).hd = y.2.2.2.toHd := by
  simp only [mined, mem_flatMap, mem_map, mem_filter, beq_iff_eq] at m
  obtain ⟨l, a, b, c, p, ⟨d, e⟩, rfl⟩ := m; exact ⟨d, ⟨_, mem_zipIdx_iff_getElem?.1 a, mem_zipIdx_iff_getElem?.1 c⟩, e⟩
/-- 4: deposit (version a); 6 fat, 8 thin (version b); 10: fat both ways (version a); 12: a stranger's deposit on branch 1 -/
def story (a b : Nat) : Option Sn := do
  let k := shV a 1 11 4 7
  let ([p], s) ← (Sn.idle {} 4).go [k] | none
  let i1 := chgV k p; let k := payV b 1 12 6 9 i1 (fatV b 2 1 1) 10
  let ([p], s) ← s.go [k] | none
  let n := outN p; let k := payV b 1 13 8 12 (chgV k p) (thinV b n i1 (← s.cl 6 8)) 7
  let ([p], s) ← s.go [k] | none
  let (_, s) ← s.go [payV a 1 14 10 13 (chgV k p) (fatV a 2 2 0) 20, payV a 2 15 10 13 (.sp 1 n) (fatV a 1 1 0) 5]
  pure (← s.go [shV 0 3 10 0 14]).2
def BA : Bs Nat Eβ (Cl Nat) := (bsF o P (fun _ => false) 2).live (· == 2)
def Pv.ls (p : Pv) := (XV p.v).check o P HD BA (au p.sd) (vr p.sd) p.q p.ev
def Sn.rec' (s : Sn) (vs : List Nat) (sd : Nat) := RecM o P HD (vs.map XV) (au sd) (vr sd) s.bods
def Sn.xc (s : Sn) (vs : List Nat) : List (Call Nat) := s.fl.flatMap (flrC o) ++ (s.prs.flatMap (fun p => chkC o P (XV p.v) (bcF o) nfA (au p.sd) (vr p.sd) p.q p.ev) ++
  (vs.flatMap (fun v => adrs.flatMap fun a => shwC o P (XV v) (au a.1) (vr a.1) a.2) ++ [1, 2].flatMap fun sd => (Ver.crs (s.rec' vs sd)).flatMap fun x =>
    vs.flatMap (fun v => crC o (XV v) (au sd) (vr sd) x) ++ s.bods.flatten.flatMap fun b => nfA ((pakV o (au sd) (vr sd) x.j).mkk o P x.nt) b.x))
def Sn.rows (s : Sn) (z : WB Nat) : Bool := (range z.c).all fun k => s.fl.any fun r => r.p.length == P.dH && P.ok (flr (val o) (z.x o P k) (z.vw k) r)
def Sn.ok (s : Sn) (vs : List Nat) (t : BT Nat) : Bool := (t.ok kD (s.D (s.xc vs)) && s.node) && s.zb.flatten.all (fun z => z.b.branch != 2 || s.rows z) &&
  s.prs.all fun p => vs.contains p.v && p.ls.isSome
structure All (s : Sn) (vs : List Nat) (D : List (Call Nat)) : Prop where
  flr : ∀ z ∈ s.zb.flatten, (z.b.branch == 2) = true → Flr o (FA.at' z.t) D 0 z
  base : Base o BA D (bcF o) s.bods (rtOf o P s.lv)
  press : ∀ p ∈ s.prs, p.v ∈ vs ∧ Press o P HD (XV p.v) BA D (bcF o) nfA (au p.sd) (vr p.sd) p.q p.ev (p.ls.getD [])
  h1 : ∀ sd ∈ [1, 2], H1M o P HD (vs.map XV) BA D (bcF o) nfA (· ∈ s.log) (au sd) (vr sd)
  shw : ∀ v ∈ vs, ∀ a ∈ adrs, shwC o P (XV v) (au a.1) (vr a.1) a.2 ⊆ D
  kept : ∀ sd ∈ [1, 2], ∀ x, .cr x ∈ s.rec' vs sd → (∀ v ∈ vs, crC o (XV v) (au sd) (vr sd) x ⊆ D) ∧
    ∀ t i b, At s.bods t i b → nfA ((pakV o (au sd) (vr sd) x.j).mkk o P x.nt) b.x ⊆ D
theorem all {s : Sn} {vs t} (h : s.ok vs t = true) : Good s (s.xc vs) ∧ All s vs (s.D (s.xc vs)) := by
  obtain ⟨h, c⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  simp only [Sn.rows, all_eq_true, Bool.and_eq_true, Bool.or_eq_true, any_eq_true, contains_iff_mem, Option.isSome_iff_exists, bne_iff_ne, beq_iff_eq, mem_range] at b c
  have g := good a; obtain ⟨k1, k⟩ := append_subset.1 g.sub; obtain ⟨k2, k⟩ := append_subset.1 k; obtain ⟨k3, k4⟩ := append_subset.1 k
  have f : ∀ z ∈ s.zb.flatten, (z.b.branch == 2) = true → Flr o (FA.at' z.t) (s.D (s.xc vs)) 0 z := fun z m e k l =>
    let ⟨r, u, v, w⟩ := (b z m).resolve_left (· (beq_iff_eq.1 e)) k l; ⟨r, v, w, fsub k1 u⟩
  have p : ∀ p ∈ s.prs, p.v ∈ vs ∧ Press o P HD (XV p.v) BA (s.D (s.xc vs)) (bcF o) nfA (au p.sd) (vr p.sd) p.q p.ev (p.ls.getD []) := fun p m =>
    let ⟨u, _, e⟩ := c p m; ⟨u, g.run p m, by rw [e]; exact e, fsub k2 m⟩
  refine ⟨g, f, g.ch ▸ g.ix.baseF g.cx (fun _ => rfl) f, p, fun sd ms m l => ?_, fun v mv a ma => fsub (fsub k3 mv) ma, fun sd ms x mx => ?_⟩
  · obtain ⟨y, my, rfl, u, v⟩ := g.sig sd ms m l; exact ⟨_, mem_map_of_mem (p y my).1, _, _, _, (p y my).2, u, v⟩
  · obtain ⟨u, v⟩ := append_subset.1 (fsub (fsub k4 ms) (mem_crs.2 mx))
    exact ⟨fun _ m => fsub u m, fun _ _ _ ⟨l, a, e⟩ => fsub v (mem_flatten.2 ⟨l, mem_of_getElem? a, mem_of_getElem? e⟩)⟩
end LedgerRules.Safe.SeedKitScenes
