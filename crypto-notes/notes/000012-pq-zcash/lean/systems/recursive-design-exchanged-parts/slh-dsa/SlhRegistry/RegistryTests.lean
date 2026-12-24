import SlhRegistry.RegistryIds
import SlhRegistry.LeafFrame
import SlhRegistry.DeferredClaimText
import SlhCircuit.LittleEndianWords
import SlhCircuit.RegionFile
/-! The SLH-DSA registry: the tests on key, shapes, frames, node texts, sl and the pool's relations; the rows an assignment must satisfy. -/
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.BackendDecider CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
/-- advice: frames, relations, the reading of sl, pay, node texts; for wide ids second-half blocks, row filters, columns and parts -/
structure AdP where
  (f a : ℕ → Ad)
  sl : SlhRows.Env
  so : ℕ → ℕ
  q : AdQ
  j : ℕ
  v : ℕ → Lay
  xb : ℕ → ℕ → Bool
  (k1 k2 : ℕ → RowChecker.Row → Bool)
  part : ℕ → ℕ → Ad
variable (c : CompiledCircuits.Cfg) (k : ByteArray) (b : ℕ → ByteArray) (d : AdP)
/-- Sp.digSpan, regKeyWide with the digest of the region file b 0 and log2 of its copies last -/
def dig (W : Ws) (i : ℕ) : Ws := let y := b i; let O := offs y; let x := fun a b => y.extract (8 * a) (8 * b)
  hsh ((range 64).foldl (fun v q => v ++ x O[q]! (O[q]! + 1) ++ x (O[q]! + 2) O[q + 1]!) (bytes ((shape i).map (·.toUInt64)) ++ x 4 6) ++ (if wide i then bytes W else .empty) ++ k.extract 0 (8 * (ko k)[3]!) ++ if i = 14 then bytes ((hsh (b 0)).push 5) else .empty)
def regKey : Ws := let W := (par hsh (LedgerRules.BackendDecider.wide k)).flatten ++ words (k.extract (8 * (ko k)[6]!) k.size)
  b2 0x6765727170 ((#[1] : Ws) ++ ka ++ W ++ (par (fun i => let s := sp b i; #[s.id, s.r0, s.r1, s.ch, s.ib].map (·.toUInt64) ++ dig k b W i) ids.toArray).flatten)
def keyOk (key : W4) : Bool := (blkOk k && blkEq k) && regKey k b = ws4 key
omit S in
/-- Sp.ok for 2^14 blocks, glue on any committed word -/
def okL (s : LedgerRules.BackendDecider.Sp) : Bool := let b := s.b; let O := offs b
  [wd b 0, wd b 1, wd b 3, wd b 4, wd b 6, 8 * O[64]!, s.e.size, s.e[0]!, s.e[1]!, s.e[2]!, s.e[3]!, s.e[7]!, s.e[8]!] = [14, 0, 42, 0, 1, b.size, 19, 14, 52, 1, 2, 2, 6] && (range 32).all (fun q => s.rows q ≤ if q < 4 then 2 ^ 16 else 0) && (range 64).all fun q => let o := O[q]!; let n := wd b o
    (range n).all (fun r => r = 0 ∨ wd b (o + 1 + r) ≤ wd b (o + 2 + r)) && wd b (o + 1) = (if n = 0 then 0 else wd b (o + 1 + n)) && (range (wd b (o + 1))).all fun i => let x := wd b (o + 2 + n + 4 * i); x / 256 < s.cap ∧ x % 256 < 208
/-- okShape, and the two header words that it leaves free; a third level multiplies Sp.cap by its fold; that cap blocks are committed is an open premise -/
def shOk (i : ℕ) : Bool := (if i = 14 then okL (sp b i) else (sp b i).okShape) && [wd (b i) 2, wd (b i) 7, (sp b i).cap * if (shape i)[7]! = 3 then 2 ^ (shape i)[16]! else 1] = replicate 3 (cap i + (sp b i).zb)
def tabW (i : ℕ) : Array RowChecker.Row := (tableF (b i) (d.k1 i) (d.k2 i)).map (WideChildrenModel.ren (d.xb i))
def c4 (p : Ad) (o : ℕ) : Leaf.D ℕ := let y := (pc p).drop o; ⟨y.getD 0 0, y.getD 1 0, y.getD 2 0, y.getD 3 0⟩
def wm (i : ℕ) : ℕ := if i = 17 then S.kc else 0
/-- frame and parts of a wide id -/
def wideOk (i : ℕ) : Bool := let T := tabW b d i; let x := (index T).find; let a := d.part i; let n := (kids i).length; let F := pc (d.f i)
  CompiledCircuits.check T (cap i) (stmW (fr c i) (kn i)) x (d.f i).1 (d.f i).2 && if i = 18 then F.take 4 = (F.drop 4).take 4 else
    wideC c.P c.cv T x (cap i) n (wm i) S.sn S.sd F (c4 (a 1) 8) (c4 (a 0) 0) (fun j => c4 (a j) 0) (fun j => c4 (a (n + 2 + j)) 0) (fun j => c4 (a (n + 2 + j)) 4) a
def frOk (i : ℕ) : Bool := if i < 5 then FrameRows.check (fr c i) (b i) (cap i) (d.f i).1 (d.f i).2 else checkK (fr c i) (kn i) (b i) (cap i) (d.f i).1 (d.f i).2
def txB (i : ℕ) : WideChildrenModel.B := WideChildrenModel.buildO (if i = 19 then 0 else if i = 16 then 1 else if wide i then 2 else 3) (if i = 16 then 1 else 2) (nd i)
/-- header variables are the frame's -/
def lay (i : ℕ) : Lay := { d.v i with var := fun j => if j < 99000 then (d.f i).2.var j else (d.v i).var j }
def tabO (i : ℕ) := if wide i then (tableC (b i)).map (WideChildrenModel.ren (d.xb i)) else tableC (b i)
/-- texts of child verifiers and fold; NOT for null, sgx, rl, fw -/
def txOk (i : ℕ) : Bool := (kids i = [] ∨ i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 13) || if i < 5 then WideChildrenModel.check (nd i) (b i) (cap i) (d.f i).2 (d.v i) else let T := tabO b d i; let x := txB i; CompiledCircuits.check T (cap i) (WideChildrenModel.stmO x) (index T).find x.prog (lay d i)
/-- blocks 1..510 of each 512 of sl are the region, not hash blocks: the reading moves their columns above cap -/
def reg (j : ℕ) : Bool := 1 ≤ j % 512 ∧ j % 512 ≤ 510
def mvc (x : ℕ) : ℕ := if reg (x / 256) ∨ 2 ^ 22 ≤ x then x + 2 ^ 22 else x
def mvL (r : RowChecker.Row) : RowChecker.Row := let f := fun (l : List (ℕ × TowerField.T)) => l.map fun e => (mvc e.1, e.2); RowChecker.normR ⟨r.ps.map fun p => (f p.1, f p.2), f r.c⟩
def tabL : Array RowChecker.Row := (tableC (b 14)).map mvL
def up (w : Asg) : Asg := fun x => w (x + 2 ^ 22)
def RowsS (xb : ℕ → ℕ → Bool) (i : ℕ) (w : Asg) : Prop := if i = 14 then (w 168 = 1#64 ∧ (∀ j < cap 14, Leaf.BK Leaf.RealLg (RowChecker.blk w j)) ∧ ∀ r ∈ tabL b, r.Holds w) ∧
  (up w 168 = 1#64 ∧ (glueC (b 14)).Sat (up w) ∧ SlhRows.RegH (b 0) (cap 14 / 512) (up w)) ∧ ∀ x < 256, up w (256 * 1023 + x) = w (256 * 1023 + x) else Rows b xb i w
def outS : Option SlhRows.Out := SlhRows.check (SlhRows.env (b 0) d.sl (b 14) d.so (cap 14 / 512)) SlhRows.ctx0 (c.cv 1033).l
/-- sl: frame, root = the result of block 1023; the region's form; the region checker -/
def slOk : Bool := let T := tabL b
  (CompiledCircuits.check T (cap 14) (plS 14#64 kA) (index T).find (d.f 14).1 (d.f 14).2 && pc (d.f 14) = range' (256 * 1023 + 184) 4) && (SlhRows.wf (b 0) && (outS c b d).isSome)
/-- places of the signature rows of null, sgx, rl among the relation's words -/
def os (i : ℕ) : List ℕ := if i = 8 then [8, 12 + c.d + 2 ^ c.d] else if i = 9 then [8] else if i = 11 then [c.P.lgE + 51] else []
/-- narrow ids of the pool but val -/
def appOk (i : ℕ) : Bool := let F := pc (d.f i); let p := d.a i; let n := cap i
  if i = 5 then okQ c c.cut.R (b i) d.j d.q && (pc d.q.p).take 4 = F.take 4 else if i = 6 then (mgR c.P).checkC c.cv (b i) n (F.take 8 ++ (F.drop 14).take 4) p.1 p.2
  else if i = 7 then (mvR c.P (S.mw + 1)).checkC c.cv (b i) n (F.take 8) p.1 p.2 else if i = 11 then (RowPred.rlR c.P c.d 1 S.one).checkC c.cv (b i) n (F.take 8 ++ (F.drop 14).take 4) p.1 p.2
  else if i = 8 ∨ i = 9 then (RowPred.gR c.d 1 (i = 9) (os c i)).checkD c.cv (b i) n [] p.1 p.2 && pc p = F.take 8 ++ (F.drop 14).take 4 else F.take 4 = (F.drop 4).take 4
/-- all but the relations of the cache and of val (ca) -/
def oneOk (ca : ℕ → Bool) (i : ℕ) : Bool := (shOk b i && txOk b d i) && if wide i then wideOk c b d i else if i = 14 then slOk c b d else frOk c b d i && if i < 5 ∨ i = 10 then ca i else appOk c b d i
end CompiledCircuits.SlhRegistry
