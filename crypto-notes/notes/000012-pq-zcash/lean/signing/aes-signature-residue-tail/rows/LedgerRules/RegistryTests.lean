import LedgerRules.RegistryIds
/-! The registry: the tests on key, shapes, frames, node texts and the pool's relations. -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.BackendDecider CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
/-- advice: frames, relations, row files with their signature verifier, pay, node texts; for wide ids second-half blocks, row filters, columns and parts -/
structure AdP where
  (f a : ℕ → Ad)
  (w r : ℕ → ℕ → Ad)
  ds : ℕ → List Dv
  q : AdQ
  j : ℕ
  v : ℕ → Lay
  xb : ℕ → ℕ → Bool
  (k1 k2 : ℕ → RowChecker.Row → Bool)
  part : ℕ → ℕ → Ad
  (cl o : Ad)
variable (c : CompiledCircuits.Cfg) (k : ByteArray) (b : ℕ → ByteArray) (d : AdP)
def keyOk (key : W4) : Bool := (blkOk k && blkEq k) && regKeyWide k (reg b) = ws4 key
/-- Every circuit has a pinned shape. The shape test and the texts apply only in that case. Otherwise they pass by definition, and only fileOk, fitB and nodeOk check the circuits. -/
def pinned : Bool := ids.all fun i => (shape i)[3]! / 2 % 2 = 1
/-- okShape, and the two header words that it leaves free; a third level multiplies Sp.cap by its fold; that cap blocks are committed is an open premise -/
def shOk (i : ℕ) : Bool := !pinned || (sp b i).okShape && [wd (b i) 2, wd (b i) 7, (sp b i).cap * if (shape i)[7]! = 3 then 2 ^ (shape i)[16]! else 1] = replicate 3 (cap i + (sp b i).zb)
def tabW (i : ℕ) : Array RowChecker.Row := (tableF (b i) (d.k1 i) (d.k2 i)).map (WideChildrenModel.ren (d.xb i))
def c4 (p : Ad) (o : ℕ) : Leaf.D ℕ := let y := (pc p).drop o; ⟨y.getD 0 0, y.getD 1 0, y.getD 2 0, y.getD 3 0⟩
def wm (i : ℕ) : ℕ := if i = 17 then S.kc else 0
/-- frame and parts of a wide id -/
def wideOk (i : ℕ) : Bool := let T := tabW b d i; let x := (index T).find; let a := d.part i; let n := (kids i).length; let F := pc (d.f i)
  CompiledCircuits.check T (cap i) (stmW (fr c i) (kn i)) x (d.f i).1 (d.f i).2 && if i = 18 then F.take 4 = (F.drop 4).take 4 else
    wideC c.P c.cv T x (cap i) n (wm i) S.sn S.sd F (c4 (a 1) 8) (c4 (a 0) 0) (fun j => c4 (a j) 0) (fun j => c4 (a (n + 2 + j)) 0) (fun j => c4 (a (n + 2 + j)) 4) a
def frOk (i : ℕ) : Bool := if i < 5 then FrameRows.check (fr c i) (b i) (cap i) (d.f i).1 (d.f i).2 else checkK (fr c i) (kn i) (b i) (cap i) (d.f i).1 (d.f i).2
/-- header variables are the frame's -/
def lay (i : ℕ) : Lay := if wide i ∨ i = 19 then { d.v i with var := fun j => if j < 99000 then (d.f i).2.var j else (d.v i).var j } else WideChildrenModel.over (d.f i).2 (d.v i)
def kind (i : ℕ) : ℕ := if i = 19 then 0 else if i = 16 then 1 else 2
/-- the text of child verifiers and fold -/
def txt (i : ℕ) : Stm := if wide i ∨ i = 19 then WideChildrenModel.stmW (kind i) (nd i) else WideChildrenModel.stm (nd i)
def txOk (i : ℕ) : Bool := (kids i = [] || !pinned) || if wide i ∨ i = 19 then WideChildrenModel.checkW (kind i) (nd i) (if wide i then d.xb i else fun _ => false) (b i) (cap i) (lay d i) else WideChildrenModel.check (nd i) (b i) (cap i) (d.f i).2 (d.v i)
/-- places of the signature rows of null, sgx, rl among the relation's words -/
def os (i : ℕ) : List ℕ := if i = 11 then (Many.seats c.d (S.g i)).map (c.P.lgE + 43 + ·) else Many.seats c.d (S.g i * if i = 8 then S.cp else if i = 9 then 1 else 0)
def rq (i : ℕ) : List ℕ := (range (os c i).length).flatMap fun n => (c4 (d.w i n) 0).l
/-- each copy of the row file meets the text S.G; seat n's list word hashes the ports of seat n % g of copy n / g -/
def rowsOk (i : ℕ) : Bool := let l := range (os c i).length; l.isEmpty || let T := more (tableC (b i)) (d.ds i); let x := (index T).find
  ((l.map (· / S.g i)).eraseDups.all fun k => CompiledCircuits.check T (cap i) (S.G (S.g i)) x (d.r i k).1 (d.r i k).2) &&
  l.all fun n => let y := d.w i n; CompiledCircuits.check T (cap i) (Many.seatR.stm c.cv) x y.1 y.2 && pc y = (c4 y 0).l ++ ((pc (d.r i (n / S.g i))).drop (8 * (n % S.g i))).take 8
/-- narrow ids of the pool but val -/
def appOk (i : ℕ) : Bool := let F := pc (d.f i); let p := d.a i; let n := cap i
  if i = 5 then okQ c c.cut.R (b i) d.j d.q && (pc d.q.p).take 4 = F.take 4 else if i = 6 then (mgR c.P).checkC c.cv (b i) n (F.take 8 ++ (F.drop 14).take 4) p.1 p.2
  else if i = 7 then (mvR c.P (S.mw + 1)).checkC c.cv (b i) n (F.take 8) p.1 p.2 else if i = 11 then let y := c4 (if S.fu then d.cl else d.f i) (if S.fu then 0 else 4)
    (Many.rlR c.P c.d (S.g i) 1 S.one).checkC c.cv (b i) n ((c4 (d.f i) 0).l ++ y.l ++ rq c d i) p.1 p.2 && (F.take 8 = (c4 (d.f i) 0).l ++ (c4 (d.f i) 4).l && (!S.fu ||
      (c.m = 8 && clR.checkC c.cv (b i) n (y.l ++ (c4 (d.f i) 4).l ++ pc d.o) d.cl.1 d.cl.2) && (LedgerRules.ChainCircuits.CachedHistory.oR c.P c.dQuad c.K).checkCL c.cv [] (b i) n d.j false d.o.1 d.o.2 []))
  else if i = 8 ∨ i = 9 then (gR c.d 1 (i = 9) (os c i)).checkD c.cv (b i) n [] p.1 p.2 && pc p = F.take 8 ++ rq c d i else F.take 4 = (F.drop 4).take 4
/-- all but the relations of the cache and of val (ca) -/
def oneOk (ca : ℕ → Bool) (i : ℕ) : Bool := (shOk b i && txOk b d i) && if wide i then wideOk c b d i else frOk c b d i && if i < 5 ∨ i = 10 then ca i else appOk c b d i && rowsOk c b d i
end CompiledCircuits.DerivationTables
