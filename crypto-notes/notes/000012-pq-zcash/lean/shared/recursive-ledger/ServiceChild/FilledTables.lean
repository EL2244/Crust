import LedgerRules.CachedFileTies
import LedgerRules.PayHiddenChildCheck
import ServiceChild.ClosedServiceTest
import ServiceChild.ChildRowsPass
import RecursiveNode.ChildHeaderFrame
import RecursiveNode.Keys
import BlakeMatrices.Block
/-! A test on filled tables of six circuits: the caches hs, up, hv, bd (1 to 4), pay (5) and val (10), each under its id in the registry. -/
namespace CompiledCircuits.FilledTables
open TowerField LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List
set_option autoImplicit false
abbrev Ad := Prog × Lay
def pc (p : Ad) : List Nat := p.1.port.map (·.2)
structure Adv where
  b : Nat → ByteArray
  (f g op fi gh he : Nat → Ad)
  hm : Nat → HiddenVerifierText.Map
  ds : Nat → List Dv
  es : Nat → List Dw
/-- id, assignment, the child's rows port by port -/
abbrev It := Nat × (Nat → TowerField.K) × List (Rows W4)
section
variable (o : LedgerRules.Ops W4) (P : Par) (E : Nat → W4) (v : Vars W4 U Bool)
def evL : W4 → Path W4 Bool → List (Safe.Call W4) | _, [] => [] | x, s :: p => st x s :: evL (CachedHistory.hc o (st x s)) p
def fullL (g : Nat → W4) : Nat → Nat → List (Safe.Call W4) | 0, _ => [] | k + 1, i => ca (CachedHistory.full o g k (2 * i)) (CachedHistory.full o g k (2 * i + 1)) :: (fullL g k (2 * i) ++ fullL g k (2 * i + 1))
def pageL (g : Nat → W4) : List (Safe.Call W4) := fullL o g 3 0 ++ (range 5).map fun l => ca (CachedHistory.pad o (CachedHistory.full o g 3 0) l) (emp o (3 + l))
def stL (k : W4) (p : Nat) (s : U × W4) (n : Nat) : List (Safe.Call W4) := (range n).map fun j => let w := (stA (val o) v k p s (j + 1)).1; CachedHistory.dg o (stA (val o) v k p s j).2 (finOf (val o) P true k w) w
def lnL (n : Nat) : Nat → List (Safe.Call W4)
  | 0 => stL o P v (v.w 20) 32 (v.n 20, CachedHistory.cw (val o) E 9) n
  | i + 1 => let y := lnA (val o) E v n i; let p := 20 + (n + 12) * (i + 1); lnL n i ++ stL o P v (if v.b p then y.1.2 else v.w p) (p + 12) (if v.b p then y.2.1 else v.n p, if v.b p then y.2.2 else CachedHistory.cw (val o) E 9) n
def upL : List (Safe.Call W4) := let a := fun i => v.w (20 + 12 * i); let z := slO (val o) v
  cr (v.w 1) (v.w 2) (v.w 3) :: cr (v.w 4) (v.w 5) (v.w 6) :: (((range 8).flatMap fun i => let p := 20 + 12 * i; let s := fun a b => CachedHistory.Un.c o ⟨a, b, v.w (p + 1), v.b (p + 2)⟩
    s (v.n p) (v.n (p + 1)) :: s (v.n p) (if v.b (p + 1) then v.n (p + 3) else v.n (p + 1)) :: s (v.n (p + 2)) (v.n (p + 3)) :: evL o (CachedHistory.hc o (s (v.n (p + 2)) (v.n (p + 3)))) (pth v (p + 4) 8)) ++
  (fullL o a 3 0 ++ (fullL o z 3 0 ++ (evL o (CachedHistory.full o a 3 0) (pth v 10 5) ++ (evL o (CachedHistory.full o z 3 0) (pth v 10 5) ++ [cr (if v.b 1 then v.w 2 else v.w 4) (v.w 2) ((val o).climb 1026 (CachedHistory.full o z 3 0) (pth v 10 5))])))))
def bdL (n : Nat) : List (Safe.Call W4) := cr (v.w 4) (v.w 5) (v.w 6) :: (lnL o P E v n 7 ++ (((range 8).flatMap fun i => let y := lnA (val o) E v n i; let s : CachedHistory.Un W4 := ⟨y.2.1, y.1.1, y.2.2, true⟩
  s.c o :: CachedHistory.Un.c o ⟨y.2.1, y.1.1, y.1.2, false⟩ :: evL o (CachedHistory.hc o (s.c o)) (pth v (22 + (n + 12) * i) 8)) ++ (pageL o (bdF (val o) E v n) ++ [cr (v.w 4) (v.w 5) (CachedHistory.pad o (CachedHistory.full o (bdF (val o) E v n) 3 0) 5)])))
def hsL (sv : Bool) (n : Nat) : List (Safe.Call W4) := LedgerRules.ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) :: (liftC o (lfL P o v (v.w 4) n) ++ (((range 8).map fun j => (port o (v.n 1) sv (prow v j)).c o) ++
  (pageL o (hsF (val o) v sv) ++ [cr (v.w 4) (hsA (val o) P v) (CachedHistory.pad o (CachedHistory.full o (hsF (val o) v sv) 3 0) 5)])))
def valL : List (Safe.Call W4) := cr (v.w 4) (v.w 5) (v.w 6) :: (1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) :: (liftC o (lfL P o v (v.w 5) 1) ++ (range 8).flatMap fun j =>
  let s : CachedHistory.Un W4 := ⟨v.n (10 + 12 * j + 3), v.n (10 + 12 * j + 4), v.w (10 + 12 * j), false⟩; s.c o :: evL o (CachedHistory.hc o (s.c o)) (pth v (10 + 12 * j + 4) 8))
def opnL (t : Nat) : Safe.Call W4 := (t, (if t = 1041 then [v.w 1, v.w 2, (val o).n (v.n 1)] else [v.w 1]) ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)])
def oL (i : VPub W4 U Bool × VWit W4 U Bool) : Safe.Call W4 := (1041, i.1.D (val o) :: i.1.anc :: (val o).n i.2.e :: (wordsQuad (val o) i.2.hr (i.2.hist.take 8)).tail)
end

def wt (p : Ad) (w : Nat → TowerField.K) : Vars W4 UInt64 Bool := let g := fun i => ev w (p.2.var i)
  ⟨fun i => decW ⟨g (6 * i), g (6 * i + 1), g (6 * i + 2), g (6 * i + 3)⟩, fun i => ⟨g (6 * i + 4)⟩, fun i => g (6 * i + 5) = 1⟩
def kxQuad (o : Ops W4) : Ops W4 := { o with H := fun t xs => if t = 1044 then decW (cmpC realC 40 27 (encW (xs.getD 0 .z)) (encW (xs.getD 1 .z)) ⟨(encW (xs.getD 2 .z)).a, 0, 0, 0⟩) else o.H t xs }
def bkB (z : Nat → TowerField.K) : Bool := let d := fun o => (⟨z o, z (o + 1), z (o + 2), z (o + 3)⟩ : Leaf.Dg)
  (!(z 167).getLsbD 56 || let y := realC (z 166) (z 167 &&& 0xff000000ff) (d 176) (d 168) (d 172); y.1.l == (d 184).l && (!(z 167).getLsbD 63 || (d 180).l == y.2.l)) &&
  (range 12).all (fun u => !(z 167).getLsbD (57 + u / 2) || z (180 + u % 4) == z (Block.inW u)) &&
  (z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool (Block.cin z)).setWidth 64 ∧ (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + (Block.cin z).toNat ≥ 2 ^ 64) ∧ (z 191).toNat < 4 ∧ z 192 = z 188 &&& z 189)
def satB (b : ByteArray) (w : Nat → TowerField.K) : Bool := (w 168 == 1#64 && (range 3904).all fun i => bkB fun j => w (256 * i + j)) && decide ((glueC b).Sat w)
def ncB (H : Nat → List W4 → W4) (z : W4) (D : List (Safe.Call W4)) : Bool := let l := D.map fun c => (c, H c.1 c.2); l.all fun a => a.2 != z && l.all fun b => a.2 != b.2 || a.1 == b.1
section
variable (o : Ops W4) (lo : U) (out : W4)
/-- a run of the service child; the value sits in the row's key word -/
def srvB : Rows W4 → W4 → W4 → Bool
  | [], _, _ => false
  | r :: l, c, k => let A := val o; let g := r.ka A 13; let y := CachedHistory.hc o (CachedHistory.dg o k g (r.n A 1))
    (c == linkQuad A (r.w A 0) (r.n A 1) (r.n A 0) (r.q A 14) (r.n A 2) && o.lt (r.gap A 0) g && o.lt g (r.gap A 1) &&
      (range 14).all fun j => if r.pass A 13 j then r.q A (j + 1) == r.q A j else o.H (tagQuad j) (r.q A j) == r.pick A j) && (lo == r.n A 0 && out == y || srvB l (r.w A 0) y)
def srvC : Rows W4 → W4 → List (Safe.Call W4)
  | [], _ => [] | r :: l, k => let y := CachedHistory.dg o k (r.ka (val o) 13) (r.n (val o) 1); y :: (rowCQuad o 13 r ++ srvC l (CachedHistory.hc o y))
end
variable (c : CompiledCircuits.Cfg) (a : Adv)
def oQ : Ops W4 := opsQuadK c.nt c.chid c.chid QuadByteHash.p12
def eE (k : Nat) : W4 := let o := opsB c.nt c.chid; if k = 9 then o.H 1043 [zero o] else Nat.repeat (fun x => o.H 1026 [x, x]) k (zero o)
def kn (i : Nat) : List Nat := if i = 2 then [139, 139] else if i = 4 ∨ i = 10 then [139] else []
def fr (i : Nat) : FrameRows.Cfg := ⟨if i < 5 then 139 else 175, (kn i).map fun _ => [1, 2, 3, 4], true, i = 10, .ofNat 64 i, .ofNat 64 (min 1 (i / 5)), .ofNat 64 (min 1 (i / 5)), kA, kT, trap c.nt c.chid 0, trap c.nt c.chid 4⟩
def glR (i : Nat) : Rel Ck := if i = 2 then upR (eE c) else if i = 4 then bdR (eE c) 116 else if i = 10 then valR c.P else if i = 3 then hsR c.P (eE c) true 98 else hsR c.P (eE c) false 65
def tagC (i : Nat) : Nat := if i = 10 then 1041 else if i = 3 then 1042 else 1040
def bes (i : Nat) : List Nat := (range 8).map fun j => (pc (a.op i)).getD (4 * (j + 1) + 1) 0
def gxB (R : Rel Ck) (i : Nat) (bs r : List Nat) : Bool := R.checkX c.cvx (a.b i) 3904 bs (a.ds i) (a.es i) (a.g i).1 (a.g i).2 && pc (a.g i) = (pc (a.f i)).take 8 ++ ((pc (a.f i)).drop 14).take 4 ++ r
def opB (R : Rel Ck) (t i : Nat) : Bool := let q := a.op i; let r := (pc (a.fi i)).take 4
  gxB c a R i (bes a i) r && ((opnR t).checkC c.cvx (a.b i) 3904 (pc q) q.1 q.2 && ((pc q).length = 36 ∧ (pc q).take 4 = r))
def qB (R : Rel Ck) (i : Nat) : Bool := c.checkQ R (a.b i) 3904 1000000 (a.fi i).1 (a.fi i).2 (a.gh i) (a.hm i) (a.he i)
def frB (i : Nat) : Bool := checkK (fr c i) (kn i) (a.b i) 3904 (a.f i).1 (a.f i).2
/-- the checks on the six byte strings -/
def dumps : List (Unit → Bool) := [fun _ => qB c a (hR false) 1, fun _ => qB c a c.cut.R 5 && (pc (a.fi 5)).take 4 = (pc (a.f 5)).take 4,
  fun _ => c.checkSv (hR true) (a.b 3) 3904 1000000 (a.fi 3).1 (a.fi 3).2 (a.gh 3) (a.hm 3) (a.he 3), fun _ => (oR c.P 13 c.K).checkCL c.cv [] (a.b 10) 3904 1000000 false (a.fi 10).1 (a.fi 10).2 [],
  fun _ => opB c a (hsR c.P (eE c) false 65) 1040 1, fun _ => opB c a (hsR c.P (eE c) true 98) 1042 3, fun _ => opB c a (valR c.P) 1041 10, fun _ => gxB c a (upR (eE c)) 2 [] [], fun _ => gxB c a (bdR (eE c) 116) 4 [] [],
  fun _ => [1, 2, 3, 4, 5, 10].all (frB c a), fun _ => eE c 9 == ChildRows.KA0 && c.two == 0]
def vin (i : Nat) (w : Nat → TowerField.K) := (cutQuad c.P false true 13 8 c.K).inp (wt (a.fi i) w)
/-- history root and ports -/
def hp (x : It) : W4 × Rows W4 := if x.1 = 5 then let i := vin c a 5 x.2.1; (i.2.hr, i.2.hist.take 8) else let u := wt (a.fi x.1) x.2.1; (u.w 0, (range 8).map (frow u))
def botL (x : It) (sv : Bool) (t n : Nat) : List (Safe.Call W4) := let o := kxQuad (oQ c); let v := wt (a.g x.1) x.2.1
  (t, (hR sv).port (val o) (wt (a.fi x.1) x.2.1)) :: opnL o (wt (a.op x.1) x.2.1) t :: (t, v.w 1 :: pws (val o) v) :: hsL o c.P v sv n
def cal (x : It) : List (Safe.Call W4) := let u := oQ c; let o := kxQuad u; let v := wt (a.g x.1) x.2.1; let i := vin c a x.1 x.2.1
  match x.1 with
  | 1 => botL c a x false 1040 65 ++ rowsC o 13 x.2.2.flatten | 2 => upL o v | 3 => botL c a x true 1042 98 ++ x.2.2.flatMap (srvC o · ChildRows.KA0) | 4 => bdL o c.P (eE c) v 116
  | 5 => rowsC u 13 x.2.2.flatten ++ (Step.v i.1 i.2).calls u | _ => oL u i :: opnL o (wt (a.op x.1) x.2.1) 1041 :: (valL o c.P v ++ (Step.v i.1 i.2).calls u)
def kidB (x : It) : Bool := let u := oQ c; let o := kxQuad u; let h := hp c a x
  match x.1 with
  | 1 => c.P.ok (innerQuad (val o) c.P true 13 h.1 h.2 x.2.2.flatten) | 5 => c.P.ok (innerQuad (val u) c.P true 13 h.1 h.2 x.2.2.flatten)
  | 3 => h.2.all fun r => !r.b (val o) 0 || x.2.2.any (srvB o (r.n (val o) 0) (r.w (val o) 0) · h.1 ChildRows.KA0) | _ => true
def tn : List TowerField.K → List (List TowerField.K)
  | _ :: _ :: _ :: _ :: a :: b :: c :: d :: e :: f :: r => [a, b, c, d, e, f] :: tn r
  | _ => []
def lkB (x : It) (l : List It) : Bool := (tn (((pc (a.f x.1)).map x.2.1).drop 4)).all fun s => l.any fun y => s == [169, 170, 171, 172, 173, 174].map y.2.1
def lks : List It → Bool | [] => true | x :: l => lkB a x l && lks l
def ncs (l : List It) : Bool × Bool := let D := l.flatMap (cal c a); let u := oQ c; (ncB u.H (zero u) D, ncB (kxQuad u).H (zero u) D)
/-- The test: p a pay, v a val over the caches l -/
def inst (p v : It) (l : List It) : Bool := ((dumps c a).all (· ()) && (p :: v :: l).all fun x => satB (a.b x.1) x.2.1 && kidB c a x) && (p.1 = 5 ∧ v.1 = 10 ∧ ∀ x ∈ l, x.1 ∈ [1, 2, 3, 4]) && lks a (v :: l) && ncs c a (p :: v :: l) == (true, true)
end CompiledCircuits.FilledTables
