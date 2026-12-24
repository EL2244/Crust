import SlhRegistry.RegistryIds
/-! The SLH-DSA registry: the cache (hs 1, up 2, hv 3, bd 4) and val (10). One test an id; what is read off an assignment; the calls of an object; the hypothesis Svc on the service proof. -/
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
/-- advice: glue, its opening with whole words, derived rows, file H with the child, files G and O, a free variable -/
structure AdC where
  (g op fi : ℕ → Ad)
  ds : ℕ → List Dv
  es : ℕ → List Dw
  h : AdQ
  j : ℕ
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (f : ℕ → Ad) (e : AdC)
/-- the tags of Inst.x -/
def cx (t : ℕ) : Leaf.Dg := if t = 1044 then Leaf.Z else c.cv t
/-- empty trees; the service chain's first key -/
def cE (k : ℕ) : W4 := let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12; if k = 9 then o.H 1043 [zero o] else emp o k
def nlift (i : ℕ) : ℕ := if i = 3 then S.lv else S.lh
def glR (i : ℕ) : Rel Ck := if i = 2 then upR (cE c) else if i = 4 then bdR (cE c) S.lb else if i = 10 then valR c.P else hsR c.P (cE c) (i = 3) (nlift i)
def flR (i : ℕ) : Rel Ck := if i = 10 then oR c.P c.dQuad c.K else hR (i = 3)
def tagC (i : ℕ) : ℕ := if i = 10 then 1041 else if i = 3 then 1042 else 1040
def file (i : ℕ) : Ad := if i = 1 then e.h.p else e.fi i
/-- the be columns: second limbs of the opening's ports -/
def bes (i : ℕ) : List ℕ := if i = 2 ∨ i = 4 then [] else (range 8).map fun j => (pc (e.op i)).getD (4 * (j + 1) + 1) 0
/-- the file, and the opening that shows its word -/
def filOk (i : ℕ) : Bool := let p := file e i; let q := e.op i
  ((flR c i).moved e.j false).checkC (cx c) (b i) (cap i) (pc p) p.1 p.2 && (opnR (tagC i)).checkC (cx c) (b i) (cap i) (pc q) q.1 q.2 && ((pc q).length = 36 ∧ (pc q).take 4 = (pc p).take 4)
def cacOk (i : ℕ) : Bool := let F := pc (f i); let g := e.g i; let p := file e i; let H := F.take 8 ++ (F.drop 14).take 4
  (glR c i).checkX (cx c) (b i) (cap i) (bes e i) (e.ds i) (e.es i) g.1 g.2 && if i = 2 ∨ i = 4 then pc g = H ++ [] else filOk c b e i &&
    if i = 10 then (pc g = F.take 8 ++ pc p && (glR c i).checkY c.cv (b i) (cap i) (bes e i) (e.ds i) (e.es i) g.1 g.2) && [c.cv, cx c].all fun t => (flR c i).checkCL t [] (b i) (cap i) e.j false p.1 p.2 []
    else pc g = H ++ (pc p).take 4 && (i = 3 || okQ c (hR false) (b i) e.j e.h)
/-- val's V input -/
def vin (w : Asg) := (cutQuad c.P false true c.dQuad 8 c.K).inp (wit (e.fi 10).2 decW w)
/-- history root and port rows of file H (1), G (3) -/
def gq (i : ℕ) (w : Asg) := let u := wit (file e i).2 decW w; (u.w 0, (range 8).map (frow u))
section
variable (o : LedgerRules.Ops W4) (P : Par) (E : ℕ → W4) (v : Vars W4 U Bool)
def evL : W4 → Path W4 Bool → Cs W4 | _, [] => [] | x, s :: p => st x s :: evL (CachedHistory.hc o (st x s)) p
def fullL (g : ℕ → W4) : ℕ → ℕ → Cs W4 | 0, _ => [] | k + 1, i => ca (CachedHistory.full o g k (2 * i)) (CachedHistory.full o g k (2 * i + 1)) :: (fullL g k (2 * i) ++ fullL g k (2 * i + 1))
def pageL (g : ℕ → W4) : Cs W4 := fullL o g 3 0 ++ (range 5).map fun l => ca (CachedHistory.pad o (CachedHistory.full o g 3 0) l) (emp o (3 + l))
def stL (k : W4) (p : ℕ) (s : U × W4) (n : ℕ) : Cs W4 := (range n).map fun j => let w := (stA (val o) v k p s (j + 1)).1; CachedHistory.dg o (stA (val o) v k p s j).2 (finOf (val o) P true k w) w
def lnL (n : ℕ) : ℕ → Cs W4
  | 0 => stL o P v (v.w 20) 32 (v.n 20, CachedHistory.cw (val o) E 9) n
  | i + 1 => let y := lnA (val o) E v n i; let p := 20 + (n + 12) * (i + 1); lnL n i ++ stL o P v (if v.b p then y.1.2 else v.w p) (p + 12) (if v.b p then y.2.1 else v.n p, if v.b p then y.2.2 else CachedHistory.cw (val o) E 9) n
def upL : Cs W4 := let a := fun i => v.w (20 + 12 * i); let z := slO (val o) v
  cr (v.w 1) (v.w 2) (v.w 3) :: cr (v.w 4) (v.w 5) (v.w 6) :: (((range 8).flatMap fun i => let p := 20 + 12 * i; let s := fun a b => CachedHistory.Un.c o ⟨a, b, v.w (p + 1), v.b (p + 2)⟩
    s (v.n p) (v.n (p + 1)) :: s (v.n p) (if v.b (p + 1) then v.n (p + 3) else v.n (p + 1)) :: s (v.n (p + 2)) (v.n (p + 3)) :: evL o (CachedHistory.hc o (s (v.n (p + 2)) (v.n (p + 3)))) (pth v (p + 4) 8)) ++
  (fullL o a 3 0 ++ (fullL o z 3 0 ++ (evL o (CachedHistory.full o a 3 0) (pth v 10 5) ++ (evL o (CachedHistory.full o z 3 0) (pth v 10 5) ++ [cr (if v.b 1 then v.w 2 else v.w 4) (v.w 2) ((val o).climb 1026 (CachedHistory.full o z 3 0) (pth v 10 5))])))))
def bdL (n : ℕ) : Cs W4 := cr (v.w 4) (v.w 5) (v.w 6) :: (lnL o P E v n 7 ++ (((range 8).flatMap fun i => let y := lnA (val o) E v n i; let s : CachedHistory.Un W4 := ⟨y.2.1, y.1.1, y.2.2, true⟩
  s.c o :: CachedHistory.Un.c o ⟨y.2.1, y.1.1, y.1.2, false⟩ :: evL o (CachedHistory.hc o (s.c o)) (pth v (22 + (n + 12) * i) 8)) ++ (pageL o (bdF (val o) E v n) ++ [cr (v.w 4) (v.w 5) (CachedHistory.pad o (CachedHistory.full o (bdF (val o) E v n) 3 0) 5)])))
def hsL (sv : Bool) (n : ℕ) : Cs W4 := LedgerRules.ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) :: (liftC o (lfL P o v (v.w 4) n) ++ (((range 8).map fun j => (port o (v.n 1) sv (prow v j)).c o) ++
  (pageL o (hsF (val o) v sv) ++ [cr (v.w 4) (hsA (val o) P v) (CachedHistory.pad o (CachedHistory.full o (hsF (val o) v sv) 3 0) 5)])))
def valL : Cs W4 := cr (v.w 4) (v.w 5) (v.w 6) :: (1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) :: (liftC o (lfL P o v (v.w 5) 1) ++ (range 8).flatMap fun j =>
  let s : CachedHistory.Un W4 := ⟨v.n (10 + 12 * j + 3), v.n (10 + 12 * j + 4), v.w (10 + 12 * j), false⟩; s.c o :: evL o (CachedHistory.hc o (s.c o)) (pth v (10 + 12 * j + 4) 8))
def opnL (t : ℕ) : Call W4 := (t, (if t = 1041 then [v.w 1, v.w 2, (val o).n (v.n 1)] else [v.w 1]) ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)])
def oL (i : VPub W4 U Bool × VWit W4 U Bool) : Call W4 := (1041, i.1.D (val o) :: i.1.anc :: (val o).n i.2.e :: (wordsQuad (val o) i.2.hr (i.2.hist.take 8)).tail)
end
variable (I : Inst)
/-- THE CALLS of an object: a function of w and, for hs, of its decoded table T -/
def calC (T : ℕ → ℕ → UInt64) (i : ℕ) (w : Asg) : Cs W4 := let o := I.x.o; let v := wit (e.g i).2 decW w
  if i = 2 then upL o v else if i = 4 then bdL o c.P (cE c) v S.lb else opnL o (wit (e.op i).2 decW w) (tagC i) ::
    if i = 10 then oL I.o (vin c e w) :: oL o (vin c e w) :: (valL I.o c.P v ++ valL o c.P v)
    else (tagC i, v.w 1 :: pws (val o) v) :: (tagC i, wordsQuad (val o) (gq e i w).1 (gq e i w).2) :: (hsL o c.P v (i = 3) (nlift i) ++ if i = 1 then rowsC o c.dQuad (rowsT c e.h T w) else [])
/-- Hypothesis on the service proof, supplied by svcS: the runs of the service's child behind the ports of file G -/
def Svc (D : Cs W4) (w : Asg) : Prop := CachedHistory.Kid I.x.o c.P true c.dQuad D (gq e 3 w).1 (gq e 3 w).2 true
end CompiledCircuits.SlhRegistry
