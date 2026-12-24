import GenericNodeText.NodeText
import LedgerRules.SpanWideChildren
/-! The check of a text state against a file with copies, one copy at a time: terms, calls and ports are dealt to the copies, and each part is checked on the rows of its copy and the plain rows. -/
namespace GenericNodeText
open CompiledCircuits TowerField Leaf RecursiveVerifier.NodeText LedgerRules.BackendDecider
/-- the rows R of glueC with f (number of repeated rows) R -/
def glueF (b : ByteArray) (f : Nat → Nat → Bool) : Glue := let O := offs b; let k := 2 ^ min (wd b 4) 13; let M := matC b O k
  let rs := fun (l : List Nat) => (List.range (min (l.foldl (fun m s => max m (wd b O[s]! * k + wd b O[32 + s]!)) 0) 1048576)).filter (f (wd b O[l.headD 0]! * k))
  ⟨(rs [0, 1, 2]).map fun R => (M 0 R, M 1 R, M 2 R), (rs [3]).map (M 3), (rs (8 :: List.range' 16 16)).map fun R => ((List.range 8).map fun i => (M (16 + i) R, M (24 + i) R), M 8 R)⟩
def tabF (b : ByteArray) (xb : RowChecker.Row → RowChecker.Row) (f : Nat → Nat → Bool) : Array RowChecker.Row := (⟨[], []⟩ :: (rowsG (glueF b f)).flatMap parts).toArray.map xb
def deal {α} (n : Nat) (f : α → Nat) (l : List α) : Array (List α) := l.foldl (fun A x => A.modify (f x % n) (x :: ·)) (.replicate n [])
/-- advice: forms of the variables, the copy of a term, op list and blocks of a part -/
structure AdC where
  var : Nat → Kv
  cls : Tm → Nat
  prog : Stm → List Nat → Prog × (Nat → Nat)
def AdC.lay (a : AdC) (f : Nat → Nat) : Lay := ⟨a.var, f, fun _ _ => []⟩
/-- THE TEST; xb renames the rows (WideChildrenModel.ren: second output halves; RegionReader.mv: a region) -/
def chkC (b : ByteArray) (xb : RowChecker.Row → RowChecker.Row) (cap : Nat) (s : S) (pub port : List Tm) (pc : List Nat) (a : AdC) : Bool :=
  let n := 2 ^ min (wd b 4) 13; let P := tabF b xb (· ≤ ·); let i := index P; let Z := deal n a.cls s.z; let C := deal n (fun c => a.cls (c.2.a.getLastD .nil)) s.c; let Q := deal n (a.cls ·.1) (port.zip pc)
  port.length = pc.length && (par (fun y => let T := tabF b xb fun m R => R < m && R % n = y; let j := index T; let u : S := ⟨0, Z.getD y [], C.getD y [], #[]⟩; let q := Q.getD y []; let p := a.prog (stmS u pub (q.map (·.1))) (q.map (·.2))
    chkS (T ++ P) (fun r => (j[r]?).elim (T.size + i.find r) id) cap u pub (q.map (·.1)) (q.map (·.2)) p.1 (a.lay p.2)) (.range n)).all id
/-- GenericNodeText.check on the whole renamed table, one copy at a time; the advice reads the run -/
def checkC (kh : D Tm → List Tm → M (D Tm)) (H : Tm → WideChildren.Hl) (N : Nd) (b : ByteArray) (xb : RowChecker.Row → RowChecker.Row) (cap : Nat) (pc : List Nat) (a : S → AdC) : Bool := let y := run kh H N; chkC b xb cap y.2 (y.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) (ports y.1.2) pc (a y.2)
end GenericNodeText
