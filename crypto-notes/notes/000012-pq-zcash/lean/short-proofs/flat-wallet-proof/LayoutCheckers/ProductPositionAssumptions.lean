import LayoutCheckers.ExpandedCircuitRelation
/-! Product positions (ppos) and what the verifier takes for granted of the four graphs. -/
namespace LayoutChecks
open CompiledCircuits
/-- 4096 = a pad -/
def ppos (e : Nat) : Nat := let k := e / 64; let c := if k < 31 then k else if k < 32 then 46 else k - 1
  if e % 1024 = 1023 then 4096 else if e = 2046 then 1343 else 64 * (if 46 < k then 62 else if c < 42 then c / 3 * 4 + c % 3 else c + 14) + e % 64
def pinv (p : Nat) : Nat := let h := p / 64; let c := if h < 56 then h / 4 * 3 + h % 4 else h - 14
  if p = 1343 then 2046 else 64 * (if h = 62 then 47 else if c < 31 then c else if c = 46 then 31 else c + 1) + p % 64
variable (b : ByteArray) (d : Dp) (sel : Bool)
/-- used in the proof: every product has a position, check flags lie in the window -/
def gw1 : Bool := (List.range 4).all fun l => (List.range 4096).all fun p =>
  ((dg b d l 0 p = 0 ∧ dg b d l 1 p = 0 ∧ dg b d l 3 p = 0) ∨ (p < 3968 ∧ pinv p < 3072 ∧ ppos (pinv p) = p)) ∧ (1 < dg b d l 5 p → 3584 ≤ p ∧ p < 3968)
/-- not used in the proof; where they fail the verifier differs from the table: reads of T at outputs (weights overwritten), of T_(-1), of unplaced bits,
of later nodes; gates on glue positions; wire order not injective -/
def gw2 : Bool := let P := (List.range 2768).foldl (fun m i => m ^^^ 2 ^ min (wd b (d.o + i)) 2816) 0
  let ok := fun l c => if c = 0 then true else if c ≤ 4096 then l ≠ 0 ∧ c ≤ 3968 ∧ !isO (c - 1) else if c ≤ 10496 then
    (let j := c - 4097; if j < 2816 then P.testBit j else j / 64 < 71 ∧ vwd (j / 64) < if sel then 68 else 64) else true
  ((List.range 2816).filter P.testBit).length = 2768 && (List.range 32).all (fun i => wd b (d.o + 2768 + i) < 512) &&
  (List.range 4).all fun l => let n := min (wd b d.DG[l]!) 100000
    (List.range n).all (fun i => (List.range 3).all fun k => let c := f3 (wd b (d.DG[l]! + 1 + i)) k; ok l c && c ≤ 10496 + i) &&
    (List.range 4096).all fun p => (List.range 5).all fun k => let c := dg b d l k p; ok l c && c ≤ 10496 + n && (p < 3968 || c = 0)
def gwf : Bool := gw1 b d && gw2 b d sel
end LayoutChecks
