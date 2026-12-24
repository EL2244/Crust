import RecursiveGate.ClosedInstance
import RecursiveGate.RegistryGate
import RecursiveGate.HonestProofTest
import RecursiveGate.StoredTableRows
import RecursiveGate.FastCompression
/-! THE CLOSED INSTANCE, the test: objects, tables, trees, one list of calls. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
open CompiledCircuits (realC)
/-- an object with its prover's files; steps and tree keys are advice -/
structure Fil where
  (id rank : ℕ)
  root : List K
  e : List UInt8
  (w z sl : ByteArray)
  st : List Km
  km : ℕ → LedgerRules.ChainCircuits.W4
variable (R : Rg) (g : Gt) (n : ℕ) (F : ℕ → Fil) (E : Array Cx) (find : UInt64 → ℕ) (ix : K → ℕ) (r : Rgy)
def obF (j : ℕ) : Obj := let f := F j; ⟨f.id, f.rank, f.root, f.e, asg 208 f.w⟩
def pfF (j : ℕ) : Pf := let f := F j; let s := R.s f.id; ⟨NodeText.sp s 0, s.As, R.lay.en f.id, f.st, f.w, f.z, f.sl, f.km⟩
def honI (j : ℕ) : Bool := let f := F j; let s := R.s f.id
  ((R.sh f.id = .inl s ∧ s.lv = []) ∧ (s.R ≤ 2 ^ s.k0 ∧ s.R + s.ns ≤ 118) ∧ s.k0 ≤ 8 ∧ 208 ≤ 2 ^ (8 - s.k0) * s.R ∧ 2 ^ s.kk * (2 ^ s.mm * s.H) = 2 ^ (8 - s.k0) * (g.cap f.id + s.zb) ∧ f.w.size / 8 ≤ 208 * g.cap f.id) && g.top { r with n := 10 + 3 * (R.np f.id + 1) } f.id &&
  rowsB 208 f.w (R.C f.id) R.k (R.sh f.id).isRight s.nb (1 :: ((obF F j).d (xof cF) R g.X).l ++ [.ofNat 64 f.id, .ofNat 64 f.rank, 0]) && honOk E find (uD R.key) (pfF R F) j
variable (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (one many : ℕ) (blk : Bool) (a : LedgerRules.ChainCircuits.W4) (ws : List (List LedgerRules.ChainCircuits.W4))
def clR : Bool := (0 < n ∧ (find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) ∧ idH r one many blk ws = (F 0).id ∧ r.rk + 1 + blk.toNat = (F 0).rank ∧ r.ka = g.X.ka ∧ RootCheck.head (F 0).e o r one many blk a ws = (obF F 0).m R) &&
  instOk (xof cF) cF (fun u => inE E find (ofCu u)) R g.V g.X tv g.cap (fun i v => if g.wd i then LedgerRules.BackendDecider.CarryBlocks.rdW (g.xb i) (g.ct i) v else v) g.a n (obF F) ix (fun j => (walkX E find (uD R.key) (F j).st).1.l) &&
  (range n).all (honI R g F E find r)
/-- THE TEST: object 0 answers the statement (a, ws) -/
def closed : Bool := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); clR (Rg.of g.key g.k g.S g.kids (memo t shOf)) g n F E find ix r o one many blk a ws
end RecursiveGate
