import CellSpec.CellRelation
/-! Sealed-cell steps P, Au, Au0 on 64-bit words, with J, for any hash H, map T, mask function and Vf. -/
namespace SealedCell
open TowerField Leaf
abbrev Mask := Cell.Mask
abbrev Qy := String × List K
structure Env where
  H : String → List K → Dg
  /-- Com's linear map, any function -/
  T : Mask → Dg
  /-- mask of nf from (nk', rcm', bl', lam): calls under witnessed keys, any function -/
  nfm : Dg → Dg → Dg → Dg → Mask
  Vf : Dg → Dg → (Nat → K) → Prop
  (alg depth : Nat)
variable (E : Env)
def ev (q : Qy) : Dg := E.H q.1 q.2
def comQ (d : String) (m : Dg) (s : Mask) : Qy := (d, (Cell.xorD m (E.T s)).l ++ s.l)
/-- input of the outer Com_d(KH_d(m); s); com2Q lists both, outer first -/
def com2 (d : String) (m : List K) (s : Mask) : Qy := comQ E d (ev E (d, m)) s
def com2Q (d : String) (m : List K) (s : Mask) : List Qy := [com2 E d m s, (d, m)]
def cmM (v : K) (rho rcm pk : Dg) : List K := rho.l ++ rcm.l ++ pk.l ++ [0, v]
/-- St: the six header words with the first two moved behind the fact -/
def aggM (hd : List K) (e : Dg) : List K := hd.drop 2 ++ e.l ++ hd.take 2
def leafQ (c : Dg) (mode amt w2 w3 : K) : Qy := ("leaf", c.l ++ [mode, amt, w2, w3])
def pairQ (d : String) (b : Bool) (x s : Dg) : Qy := (d, if b then s.l ++ x.l else x.l ++ s.l)
/-- climb from x under key d l at level l -/
def climb (d : Nat → String) (x : Dg) (p : Cell.Path2) : Nat → Dg
  | 0 => x
  | l+1 => ev E (pairQ (d l) (p l).1 (climb d x p l) (p l).2)
def climbQ (d : Nat → String) (x : Dg) (p : Cell.Path2) (n : Nat) : List Qy := (List.range n).map fun l => pairQ (d l) (p l).1 (climb E d x p l) (p l).2
def cvQ (w : K) (s : Mask) : Qy := comQ E "lk" ⟨w, 0, 0, 0⟩ s
def fgQ (g1 g2 : Dg) : Qy := ("fg", g1.l ++ g2.l)
def tdQ (a b : Dg) : Qy := ("td", a.l ++ b.l)
def snQ (l r : Dg) : Qy := ("st", l.l ++ r.l)
def auQ (y : Dg) : Qy := ("st", [5] ++ y.l)

/-- an opening of a note down to its policy digest -/
structure Note where
  (pol nk bl rho rcm : Dg)
  (v amt w2 w3 : K)
  mode : Bool
  (snk sbl srcm : Mask)
namespace Note
variable (N : Note)
def owM := N.nk.l ++ N.pol.l
def pkM := (ev E (com2 E "ow" N.owM N.snk)).l ++ N.bl.l
def cmIn := cmM N.v N.rho N.rcm (ev E (com2 E "pk" (N.pkM E) N.sbl))
def lamQ := leafQ (ev E (com2 E "cm" (N.cmIn E) N.srcm)) (n64 N.mode.toNat) N.amt N.w2 N.w3
def lam := ev E (N.lamQ E)
def nfQ := comQ E "nf" (N.lam E) (E.nfm N.nk N.rcm N.bl (N.lam E))
def nf := ev E (N.nfQ E)
def val : Nat := if N.mode then N.amt.toNat else N.v.toNat - N.amt.toNat
def Q : List Qy := [N.nfQ E, N.lamQ E] ++ com2Q E "cm" (N.cmIn E) N.srcm ++ com2Q E "pk" (N.pkM E) N.sbl ++ com2Q E "ow" N.owM N.snk
end Note
structure Act where
  n : Note
  path : Cell.Path2
  v' : K
  (rcm' pk' : Dg)
  s' : Mask
def nt : Nat → String := fun _ => "nt"
/-- S1, S2, O, B. B is read mod 2^64: the ranges on u are not used. -/
structure Step (rt nf cm : Dg) (A : Act) (u u' : K) : Prop where
  S1 : A.n.nf E = nf ∧ A.n.v.toNat < 2 ^ 51 ∧ A.n.amt.toNat < 2 ^ 51 ∧ if A.n.mode then A.n.v = 0 else A.n.amt.toNat ≤ A.n.v.toNat
  S2 : A.n.val = 0 ∨ climb E nt (A.n.lam E) A.path E.depth = rt
  O : cm = ev E (com2 E "cm" (cmM A.v' nf A.rcm' A.pk') A.s') ∧ A.v'.toNat < 2 ^ 51
  B : (u'.toNat + A.v'.toNat) % 2 ^ 64 = (u.toNat + A.n.val) % 2 ^ 64
def Act.Q (A : Act) (nf : Dg) : List Qy := A.n.Q E ++ com2Q E "cm" (cmM A.v' nf A.rcm' A.pk') A.s' ++ (if A.n.val = 0 then [] else climbQ E nt (A.n.lam E) A.path E.depth)
structure Stmt where
  (first last : Bool)
  out : K
  (rt nf0 nf1 cm0 cm1 rk lkIn lkOut : Dg)
def Stmt.Q (x : Stmt) : Qy := ("st", [n64 (2 + 2 ^ 8 * x.first.toNat + 2 ^ 9 * x.last.toNat), x.out] ++ x.rt.l ++ x.nf0.l ++ x.nf1.l ++ x.cm0.l ++ x.cm1.l ++ x.rk.l ++ x.lkIn.l ++ x.lkOut.l)
structure PWit where
  (a0 a1 : Act)
  (u0 u1 u2 g1 g2 : K)
  (s1 s2 sIn sOut srk : Mask)
structure PRel (x : Stmt) (w : PWit) : Prop where
  start : if x.first then w.u0 = 0x4000000000000000 - x.out ∧ x.lkIn = ev E (fgQ (ev E (cvQ E w.g1 w.s1)) (ev E (cvQ E w.g2 w.s2))) ∧
      w.g1.toNat ≤ w.a0.v'.toNat ∧ w.g2.toNat ≤ w.a0.v'.toNat else x.lkIn = ev E (cvQ E w.u0 w.sIn)
  act0 : Step E x.rt x.nf0 x.cm0 w.a0 w.u0 w.u1
  act1 : Step E x.rt x.nf1 x.cm1 w.a1 w.u1 w.u2
  rk : x.rk = ev E (com2 E "rk" (w.a0.n.pol.l ++ w.a1.n.pol.l) w.srk)
  fin : if x.last then w.u2 = 0x4000000000000000 else x.lkOut = ev E (cvQ E w.u2 w.sOut)
/-- every hash input the step evaluates on this witness -/
def PQ (x : Stmt) (w : PWit) : List Qy := [x.Q] ++ w.a0.Q E x.nf0 ++ w.a1.Q E x.nf1 ++ com2Q E "rk" (w.a0.n.pol.l ++ w.a1.n.pol.l) w.srk ++
  (if x.first then [fgQ (ev E (cvQ E w.g1 w.s1)) (ev E (cvQ E w.g2 w.s2)), cvQ E w.g1 w.s1, cvQ E w.g2 w.s2] else [cvQ E w.u0 w.sIn]) ++ (if x.last then [] else [cvQ E w.u2 w.sOut])

/-! Authority -/
structure Ok where
  (need last : Nat)
  ak : D Dg
def Ok.empty : Ok := ⟨0, 0, ⟨Z, Z, Z, Z⟩⟩
def Ok.rng (s : Ok) : Prop := s.need < 256 ∧ s.last < 256
def okQ (msg : Dg) (s : Ok) : Qy := ("st", [n64 (8 + 2 ^ 8 * s.need + 2 ^ 16 * s.last)] ++ msg.l ++ s.ak.a.l ++ s.ak.b.l ++ s.ak.c.l ++ s.ak.d.l)
def partQ (cov : Nat) (M R : Dg) : Qy := ("st", [n64 (4 + 2 ^ 32 * cov)] ++ M.l ++ R.l)
def scQ (m : Fin 3 → Dg) : Qy := ("sc", (m 0).l ++ (m 1).l ++ (m 2).l)
def rQ (rk : Nat → Dg) : Qy := ("R", (List.range 32).flatMap fun i => (rk i).l)
def msgQ (m : Dg) (mask : Nat) : Qy := ("msg", m.l ++ [n64 mask])
def polM (t : K) (kr : Dg) : List K := [n64 E.alg, t] ++ kr.l
def plQ (kd uw : Dg) : Qy := ("pl", kd.l ++ uw.l)
def pn (l : Nat) : String := ["pn0", "pn1", "pn2", "pn3"].getD l ""
def idxOf (p : Cell.Path2) : Nat → Nat
  | 0 => 0
  | l+1 => idxOf p l + 2 ^ l * (p l).1.toNat
structure Sg where
  (act nw : Bool)
  t : K
  (kr kd uw : Dg)
  path : Cell.Path2
  sig : Nat → K
  spol : Mask
def Sg.pol (g : Sg) : Dg := ev E (com2 E "pol" (polM E g.t g.kr) g.spol)
/-- Signer(act, nw) with its row -/
def SgRel (msg : Dg) (g : Sg) (s s' : Ok) : Prop := if g.act then
    g.t.toNat < 16 ∧ climb E pn (ev E (plQ g.kd g.uw)) g.path 4 = g.kr ∧ E.Vf g.kd msg g.sig ∧
    if g.nw then s.need = 0 ∧ 1 ≤ g.t.toNat ∧ s' = ⟨g.t.toNat - 1, idxOf g.path 4 + 1, ⟨g.pol E, s.ak.a, s.ak.b, s.ak.c⟩⟩
    else g.pol E = s.ak.a ∧ 1 ≤ s.need ∧ s.last ≤ idxOf g.path 4 ∧ s' = ⟨s.need - 1, idxOf g.path 4 + 1, s.ak⟩
  else s' = s
def Sg.Q (g : Sg) : List Qy := if g.act then com2Q E "pol" (polM E g.t g.kr) g.spol ++ [plQ g.kd g.uw] ++ climbQ E pn (ev E (plQ g.kd g.uw)) g.path 4 else []
structure AWit where
  (p o msg : Dg)
  m : Fin 3 → Dg
  k : Fin 3
  rk : Nat → Dg
  (onp ono cl keep : Bool)
  (cov mask : Nat)
  (s s' : Ok)
  g : Sg
  /-- opening of rk i -/
  op : Nat → Dg × Dg × Mask
namespace AWit
variable (w : AWit)
def R := ev E (rQ w.rk)
def M := ev E (scQ w.m)
def cov' := if w.cl then w.cov ||| w.mask else w.cov
def outP := partQ w.cov' (w.M E) (w.R E)
def out := snQ (ev E (w.outP E)) (if w.keep then ev E (okQ w.msg w.s') else Z)
def opM (i : Nat) := (w.op i).1.l ++ (w.op i).2.1.l
def Q : List Qy := [w.out E, w.outP E, rQ w.rk, scQ w.m] ++ (if w.keep then [okQ w.msg w.s'] else []) ++ (if w.onp || w.ono then [snQ w.p w.o] else []) ++
  (if w.onp then [partQ w.cov (w.M E) (w.R E)] else []) ++ (if w.ono then [okQ w.msg w.s] else []) ++ w.g.Q E ++
  (if w.cl then msgQ (w.m w.k) w.mask :: ((List.range 32).filter w.mask.testBit).flatMap fun i => com2Q E "rk" (w.opM i) (w.op i).2.2 else [])
end AWit
/-- Au on the child's root kid; the export is ev (w.out) -/
structure AuRel (kid : Dg) (w : AWit) : Prop where
  kid : (w.onp || w.ono) → kid = ev E (snQ w.p w.o)
  part : if w.onp then w.p = ev E (partQ w.cov (w.M E) (w.R E)) ∧ w.cov < 2 ^ 32 else w.cov = 0
  ok : if w.ono then w.o = ev E (okQ w.msg w.s) ∧ w.s.rng else w.s = .empty
  sg : SgRel E w.msg w.g w.s w.s'
  close : w.cl → w.s'.need = 0 ∧ w.mask < 2 ^ 32 ∧ w.msg = ev E (msgQ (w.m w.k) w.mask) ∧ w.mask &&& w.cov = 0 ∧
    ∀ i, w.mask.testBit i → w.rk i = ev E (com2 E "rk" (w.opM i) (w.op i).2.2) ∧
      ((w.op i).1 ≠ Z ∧ (w.op i).1 ∈ w.s'.ak.l) ∧ (w.op i).2.1 ≠ Z ∧ (w.op i).2.1 ∈ w.s'.ak.l
/-- any number of Signers (four in the instance) -/
def SgRun (msg : Dg) : List (Sg × Ok) → Ok → Ok → Prop
  | [], s, s' => s' = s
  | g :: l, s, s' => SgRel E msg g.1 s g.2 ∧ SgRun msg l g.2 s'
def au0Out (msg : Dg) (s : Ok) : Qy := snQ Z (ev E (okQ msg s))
def au0Q (msg : Dg) (l : List (Sg × Ok)) (s : Ok) : List Qy := [au0Out E msg s, okQ msg s] ++ l.flatMap fun g => g.1.Q E
structure JWit where
  (o1 o2 M R : Dg)
  (c1 c2 : Nat)
def JWit.out (w : JWit) := snQ (ev E (partQ (w.c1 ||| w.c2) w.M w.R)) Z
def JWit.in1 (w : JWit) := snQ (ev E (partQ w.c1 w.M w.R)) w.o1
def JWit.in2 (w : JWit) := snQ (ev E (partQ w.c2 w.M w.R)) w.o2
def JRel (k1 k2 : Dg) (w : JWit) : Prop := k1 = ev E (w.in1 E) ∧ k2 = ev E (w.in2 E) ∧ w.c1 < 2 ^ 32 ∧ w.c2 < 2 ^ 32 ∧ w.c1 &&& w.c2 = 0
def JWit.Q (w : JWit) : List Qy := [w.out E, partQ (w.c1 ||| w.c2) w.M w.R, w.in1 E, partQ w.c1 w.M w.R, w.in2 E, partQ w.c2 w.M w.R]
/-- the instantiated hashes: keyed BLAKE3, the Hankel map, k and its XOF -/
def real (P : Cell.Par) (Vf : Dg → Dg → (Nat → K) → Prop) : Env :=
  ⟨Cell.H P, fun s => ⟨Cell.hank P 0 s.l, Cell.hank P 1 s.l, Cell.hank P 2 s.l, Cell.hank P 3 s.l⟩,
   fun nk rcm bl lam => Cell.xof96 (Cell.xorD (Cell.xorD (Cell.prf nk lam 0) (Cell.prf rcm lam 1)) (Cell.prf bl lam 2)) lam, Vf, P.alg, P.depth⟩
theorem real_com (P V d m s) : ev (real P V) (comQ (real P V) d m s) = Cell.Com P d m s := rfl
end SealedCell
