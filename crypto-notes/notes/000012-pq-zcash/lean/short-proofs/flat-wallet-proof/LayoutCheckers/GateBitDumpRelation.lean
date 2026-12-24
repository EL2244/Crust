import LayoutCheckers.ExpandedCircuitRelation
/-! A dump with gate rows, bits and unnamed outputs, and its relation. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
/-- LW: 36 words a gate row; RL: its forms; BT: (.,.,., bit, cell, z); RB: (I, u, d, bit, ..); un = offset of the masks of unnamed outputs -/
structure DB where
  d : Dp
  (LW BT RB : List (List Nat))
  RL : Array (List (Nat × T))
  un : Nat
  sel : Bool
variable (b : ByteArray)
def recs (o k n : Nat) : List (List Nat) := (List.range (min n (b.size / 8))).map fun i => (List.range k).map fun j => wd b (o + k * i + j)
def parseB : DB := let n := b.size / 8; let o1 := 12 + wd b 5
  let O := (List.range (min (wd b 8) n)).scanl (fun o _ => o + 1 + 4 * wd b o) (o1 + 36 * wd b 7); let o3 := O.getLastD 0; let o5 := o3 + 6 * wd b 9 + 6 * wd b 10; let o := o5 + wd b 0
  let r := rowsF b (min (wd b 4) n) (o + 2800 + 2 * wd b 6) #[]
  ⟨⟨wd b 0, min (wd b 1) 13, wd b 2, min (wd b 3) 13, o, (List.range (min (wd b 5) n)).map fun i => wd b (12 + i),
    (List.range (min (wd b 6) n)).map fun i => (wd b (o + 2800 + 2 * i), wd b (o + 2801 + 2 * i)), r.1.toList,
    ((List.range 4).scanl (fun o _ => o + 1 + wd b o + 8192) r.2).toArray⟩, recs b o1 36 (wd b 7), recs b o3 6 (wd b 9), recs b (o3 + 6 * wd b 9) 6 (wd b 10),
    (O.dropLast.map fun o => (recs b (o + 1) 4 (wd b o)).map fun e => (e[0]!, ⟨.ofNat 64 e[1]!, .ofNat 64 e[2]!, .ofNat 64 e[3]!⟩)).toArray, o5, wd b 11 = 1⟩
def exactB : Bool := let d := (parseB b).d
  d.NI = wd b 1 && d.kb = wd b 3 && d.rows.length = wd b 4 && wd b 11 < 2 && 8 * d.DG[4]! = b.size
/-! Variables 1024 col + row: cells (col < Cn), one, bits and gates (col > Cn); OB I t names o_t. -/
def OB (I t : Nat) : Nat := 2 ^ 30 + 8 * I + t
variable (B : DB) (Cn : Nat)
def WB (I u : Nat) : Lc := Wl B.d Cn I u ++ (B.RB.filter fun x => x[0]! = I ∧ x[1]! = u).map fun x => (x[3]!, kT (.ofNat 64 x[2]!))
def oB (I s : Nat) : Lc := let u := if I < B.d.NB then wd b (B.un + I) else 0; let k := fun i (e : Nat × T) => if u.testBit i then [] else [e]
  if s = 36 then (OB I 0, one) :: k 0 (OB I 1, yT) ++ k 1 (OB I 2, y2T) else if s = 37 then k 1 (OB I 3, one) ++ [(OB I 4, yT), (OB I 5, y2T)]
  else if s = 38 then [(OB I 6, one), (OB I 7, yT)] else []
def instB (G : Nat → Nat → Nat → Lc) (I : Nat) : List Row :=
  (List.range 4).map (fun j => ⟨(List.range' (8 * j) 8).map fun s => (G 0 s I, G 1 s I), (List.range' (8 * j) 8).flatMap (G 2 · I)⟩) ++
  (List.range' 32 12).map fun s => ⟨if s < 38 then [(G 0 s I, G 1 s I)] else [], G 2 s I ++ oB b B I s⟩
def rl (i y : Nat) : Lc := (B.RL.getD i []).map fun e => (1024 * (e.1 / 2048 + e.1 / 1024 % 2 * y) + e.1 % 1024, e.2)
def cut (m : Nat) (l : Lc) : Lc := l.map fun e => (e.1, ⟨if m.testBit 0 then e.2.c0 else 0, if m.testBit 1 then e.2.c1 else 0, if m.testBit 2 then e.2.c2 else 0⟩)
/-- copy y of gate row q: (Σ a_i b_i, rest) -/
def gRow (q : List Nat) (y : Nat) : Row := ⟨(List.range (min q[4]! 8)).map fun k => (cut q[5 + k]! (rl B q[13 + k]! y), rl B q[21 + k]! y), rl B q[29]! y⟩
def co (t : Nat) (a : T) : K := if t = 0 then a.c0 else if t = 1 then a.c1 else a.c2
def cps (q : List Nat) : Nat := if q[2]! = 0 then 1 else 2 ^ B.d.kb
variable (v : Nat → K)
def extB (j : Nat) : K := if j < 2 ^ 30 then v j else out b B.d B.sel (fun u => (lcv v (WB B Cn ((j - 2 ^ 30) / 8) u)).c0) ((j - 2 ^ 30) % 8)
/-- v = the cells, with bits read off their cells and gates at their values -/
structure RelB (x : Nat → K) : Prop where
  one : v (1024 * Cn) = 1#64
  bits : ∀ q ∈ B.BT, v q[3]! = bitK ((v q[4]!).getLsbD q[5]!)
  lw : ∀ q ∈ B.LW, ∀ y < cps B q, ∀ t < 3, q[33 + t]! ≠ 0 →
    v (q[30 + t]! + 1024 * y) = kmul (.ofNat 64 q[33 + t]!) (co t (fadd (dotv v (gRow B q y).ps) (lcv v (gRow B q y).c)))
  gates : ∀ I < 2 ^ B.d.NI, Gates b B.d B.sel fun u => (lcv v (WB B Cn I u)).c0
  glue : ∀ I < 2 ^ B.d.NI, ∀ r ∈ instB b B (G B.d) I, dotv (extB b B Cn v) r.ps = lcv (extB b B Cn v) r.c
  pub : ∀ i < 4, lcv v (G B.d 3 i 0) = kT (x i)
end LayoutChecks
