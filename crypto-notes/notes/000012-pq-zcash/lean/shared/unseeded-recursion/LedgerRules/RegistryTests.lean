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
  w : ℕ → ℕ → Ad × Ad
  q : AdQ
  j : ℕ
  v : ℕ → Lay
  xb : ℕ → ℕ → Bool
  (k1 k2 : ℕ → RowChecker.Row → Bool)
  part : ℕ → ℕ → Ad
variable (c : CompiledCircuits.Cfg) (k : ByteArray) (b : ℕ → ByteArray) (d : AdP)
def keyOk (key : W4) : Bool := (blkOk k && blkEq k) && regKeyWide k (reg b) = ws4 key
/-- Whether every shape has a seeded (pinned) last level. If any does not, shOk and txOk are true by definition for all ids, and the shapes and the verifier's constraints are checked by fileOk, fitB and nodeOk alone. -/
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
def os (i : ℕ) : List ℕ := if i = 8 then [8, 12 + c.d + 2 ^ c.d] else if i = 9 then [8] else if i = 11 then [c.P.lgE + 51] else []
def rq (i : ℕ) : List ℕ := (range (os c i).length).flatMap fun n => (c4 (d.w i n).1 0).l
def rowsOk (i : ℕ) : Bool := (range (os c i).length).all fun n => let y := d.w i n; rowR.checkCL c.cv [c.G] (b i) (cap i) d.j false y.1.1 y.1.2 [y.2] && (pc y.1).take 4 = (c4 y.1 0).l
/-- narrow ids of the pool but val -/
def appOk (i : ℕ) : Bool := let F := pc (d.f i); let p := d.a i; let n := cap i
  if i = 5 then okQ c c.cut.R (b i) d.j d.q && (pc d.q.p).take 4 = F.take 4 else if i = 6 then (mgR c.P).checkC c.cv (b i) n (F.take 8 ++ (F.drop 14).take 4) p.1 p.2
  else if i = 7 then (mvR c.P (S.mw + 1)).checkC c.cv (b i) n (F.take 8) p.1 p.2 else if i = 11 then (rlR c.P c.d 1 S.one).checkC c.cv (b i) n (F.take 8 ++ rq c d i) p.1 p.2
  else if i = 8 ∨ i = 9 then (gR c.d 1 (i = 9) (os c i)).checkD c.cv (b i) n [] p.1 p.2 && pc p = F.take 8 ++ rq c d i else F.take 4 = (F.drop 4).take 4
/-- all but the relations of the cache and of val (ca) -/
def oneOk (ca : ℕ → Bool) (i : ℕ) : Bool := (shOk b i && txOk b d i) && if wide i then wideOk c b d i else frOk c b d i && if i < 5 ∨ i = 10 then ca i else appOk c b d i && rowsOk c b d i
end CompiledCircuits.DerivationTables
