import LayoutCheckers.GateBitDumpRelation
/-! The circuit's dump and the relation that its verifier tests on the cells. One table of 12,288 positions, no gates, sel = 0. -/
set_option autoImplicit false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
variable (b : ByteArray)
/-- as parseB with no gate rows; d.o = offset of the carry order PI (10,432 words), d.DG[0] = offset of the graph -/
def parseF : DB := let n := b.size / 8; let o3 := 12 + wd b 5; let o5 := o3 + 6 * wd b 9 + 6 * wd b 10; let o := o5 + wd b 0
  let r := rowsF b (min (wd b 4) n) (o + 10432 + 2 * wd b 6) #[]
  ⟨⟨wd b 0, min (wd b 1) 13, wd b 2, min (wd b 3) 13, o, (List.range (min (wd b 5) n)).map fun i => wd b (12 + i),
    (List.range (min (wd b 6) n)).map fun i => (wd b (o + 10432 + 2 * i), wd b (o + 10433 + 2 * i)), r.1.toList, #[r.2]⟩,
    [], recs b o3 6 (wd b 9), recs b (o3 + 6 * wd b 9) 6 (wd b 10), #[], o5, false⟩
def exactF : Bool := let d := (parseF b).d
  d.NI = wd b 1 && d.kb = wd b 3 && d.rows.length = wd b 4 && wd b 7 = 0 && wd b 8 = 0 && wd b 11 = 0 && 8 * (d.DG[0]! + 1 + wd b d.DG[0]! + 24576) = b.size
/-- row u of the virtual table that holds carry word k < 163 -/
def cw (k : Nat) : Nat := if k < 44 then k else k + 84
variable (d : Dp) (W : Nat → K)
/-- bit j of the 268 words: carries (j = 6400 + position) through the order PI, IO words 44..70 in rows below 64, else 0 -/
def bitF (j : Nat) : Bool := xr ((List.range 10432).map fun i => 6400 + wd b (d.o + i) = j && (W (cw (i / 64))).getLsbD (i % 64)) ^^
  (decide (44 ≤ j / 64 ∧ j / 64 < 71 ∧ vwd (j / 64) < 64) && (W (vwd (j / 64))).getLsbD (j % 64))
/-- node c - 1 (0 = none): a bit, or a sum of earlier nodes -/
def nodeF (c : Nat) : Bool :=
  if c ≤ 4096 then false else if c ≤ 21248 then bitF b d W (c - 4097) else
  let x := wd b (d.DG[0]! + c - 21248); let g := fun i => if f3 x i < c then nodeF (f3 x i) else false
  g 0 ^^ g 1 ^^ g 2
/-- the forms A, B, C (k = 0, 1, 2) of position p -/
def frm (k p : Nat) : Bool := nodeF b d W (dg b d 0 k p) ^^ nodeF b d W (dg b d 0 3 p)
def rowF (p : Nat) : Bool := (frm b d W 0 p && frm b d W 1 p) ^^ frm b d W 2 p
/-- rows: weight c' kap(p / 64) X^(p % 64) -/
def isRow (p : Nat) : Bool := p < 11584 ∧ p / 256 ≠ 42 ∧ p / 256 ≠ 44
def OPF (t z : Nat) : Nat := 64 * (if t < 4 then 176 + t else 164 + t) + z
def GatesF : Prop := ∀ p, isRow p → rowF b d W p = false
/-- o_t -/
def outF (t : Nat) : K := (BitVec.ofBoolListLE ((List.range 64).map fun z => rowF b d W (OPF t z))).cast (by simp)
/-- what the verifier takes for granted of the graph: no product behind o_0..3 or at a row without C entry, nothing past the rows, no fifth entry;
nodes read placed carries, IO rows below 63, earlier nodes; the order PI is injective -/
def gwF : Bool := let n := min (wd b d.DG[0]!) 100000
  let P := (List.range 10432).foldl (fun m i => let x := wd b (d.o + i); if x < 10752 then m ^^^ 2 ^ x else m) 0
  let ok := fun c => c = 0 || 4096 < c && (21248 < c || let j := c - 4097; if j < 6400 then 44 ≤ j / 64 ∧ j / 64 < 71 ∧ vwd (j / 64) < 63 else P.testBit (j - 6400))
  (List.range 12288).all (fun p => (p / 256 = 44 ∨ 11584 ≤ p ∨ p / 256 ≠ 42 ∧ dg b d 0 2 p = 0 → dg b d 0 0 p = 0 ∧ dg b d 0 1 p = 0 ∧ dg b d 0 3 p = 0) ∧
    (11584 ≤ p → dg b d 0 2 p = 0) ∧ dg b d 0 4 p = 0 ∧ dg b d 0 5 p = 0) &&
  (List.range 10432).all (fun i => wd b (d.o + i) < 10752 ∨ wd b (d.o + i) = 2 ^ 64 - 1) &&
  ((List.range 10752).filter P.testBit).length = ((List.range 10432).filter fun i => wd b (d.o + i) < 10752).length &&
  (List.range n).all (fun i => (List.range 3).all fun k => let c := f3 (wd b (d.DG[0]! + 1 + i)) k; ok c && c ≤ 21248 + i) &&
  (List.range 12288).all fun p => (List.range 4).all fun k => let c := dg b d 0 k p; ok c && c ≤ 21248 + n
variable (B : DB) (Cn : Nat) (v : Nat → K)
/-- W(I,u) -/
def WF (I u : Nat) : K := (lcv v (WB B Cn I u)).c0
def extF (j : Nat) : K := if j < 2 ^ 30 then v j else outF b B.d (WF B Cn v ((j - 2 ^ 30) / 8)) ((j - 2 ^ 30) % 8)
/-- v = the cells 1024 col + row (col < Cn), one, and bits read off their cells; x = the four public words -/
structure RelF (x : Nat → K) : Prop where
  one : v (1024 * Cn) = 1#64
  bits : ∀ q ∈ B.BT, v q[3]! = bitK ((v q[4]!).getLsbD q[5]!)
  gates : ∀ I < 2 ^ B.d.NI, GatesF b B.d (WF B Cn v I)
  glue : ∀ I < 2 ^ B.d.NI, ∀ r ∈ instB b B (G B.d) I, dotv (extF b B Cn v) r.ps = lcv (extF b B Cn v) r.c
  pub : ∀ i < 4, lcv v (G B.d 3 i 0) = kT (x i)
/-- the well-formedness test for the circuit (r0 = first data row; no copies): references name cells, one or bits, once each; rows 63..127 of W are V's own -/
def wfF (r0 : Nat) : Bool := let d := B.d
  let cell := fun x => x / 1024 < Cn ∧ r0 ≤ x % 1024 ∧ x % 1024 < d.RD; let vw := fun u => u < 63 ∨ 128 ≤ u ∧ u < 247
  let srt := fun l : List Nat => let s := l.mergeSort; (s.zip s.tail).all fun p => p.1 < p.2
  let ids := B.BT.map (·[3]!); let bt := fun x => x ∈ ids
  decide (d.NB ≤ 2 ^ d.NI ∧ d.RD ≤ 1024 ∧ d.kb = 0 ∧ Cn < 65536) &&
  d.RF.all (fun x => cell (1024 * (x >>> 24 % 65536) + x >>> 40) ∧ x >>> 40 < 1024 ∧ vw (x / 65536 % 256) ∧ x % 65536 < d.NB) && srt d.RF &&
  d.CN.all (fun x => vw (x.1 / 65536) ∧ x.1 % 65536 < d.NB) && srt (d.CN.map (·.1)) &&
  B.BT.all (fun q => Cn < q[3]! / 1024 ∧ q[3]! < 2 ^ 27 ∧ cell q[4]! ∧ q[5]! < 60) && srt ids &&
  B.RB.all (fun x => x[0]! < d.NB ∧ 44 ≤ x[4]! ∧ x[4]! < 71 ∧ x[1]! = vwd x[4]! ∧ x[1]! < 63 ∧ x[5]! = 0 ∧ bt x[3]!) &&
  srt (B.RB.map fun x => x[0]! + 65536 * (x[1]! + 256 * x[3]!)) &&
  d.rows.all fun q => decide (q.I < 2 ^ d.NI ∧ !q.rep ∧ if q.kind < 3 then q.slot < (if q.kind < 2 then 38 else 44) else
    q.kind = 3 ∧ q.slot < 4 ∧ q.I = 0 ∧ q.e.all fun x => x.2.2.2.drop 1 = [0, 0]) &&
    q.e.all fun x => x.2.1 < 1024 ∧ x.2.2.1 = 0 ∧ (cell (1024 * x.1 + x.2.1) ∨ 1024 * x.1 + x.2.1 = 1024 * Cn ∨ bt (1024 * x.1 + x.2.1))
end CommitFirst
