import LedgerRules.LoadedCircuitFile
/-! The expanded circuit of the proof system (the words that cid hashes) and the relation that the verifier tests on the cells. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
/-- header NB NI RD kb; references, constants, rows; o = offset of the wire order; DG = offsets of the four graphs -/
structure Dp where
  (NB NI RD kb o : Nat)
  RF : List Nat
  CN : List (Nat × Nat)
  rows : List GR
  DG : Array Nat
variable (b : ByteArray)
def parse : Dp := let n := b.size / 8; let o := 7 + wd b 5; let r := rowsF b (min (wd b 4) n) (o + 2800 + 2 * wd b 6) #[]
  ⟨wd b 0, min (wd b 1) 13, wd b 2, min (wd b 3) 13, o, (List.range (min (wd b 5) n)).map fun i => wd b (7 + i),
    (List.range (min (wd b 6) n)).map fun i => (wd b (o + 2800 + 2 * i), wd b (o + 2801 + 2 * i)), r.1.toList,
    ((List.range 4).scanl (fun o _ => o + 1 + wd b o + 8192) r.2).toArray⟩
/-- the parse read every byte once and cut nothing -/
def exact : Bool := let d := parse b
  d.NI = wd b 1 && d.kb = wd b 3 && d.rows.length = wd b 4 && d.RF.length = wd b 5 && d.CN.length = wd b 6 && 8 * d.DG[4]! = b.size

/-! Gates of one instance.  W u = row u of the virtual table. -/
def f3 (x i : Nat) : Nat := x >>> (21 * i) % 2097152
def vwd (k : Nat) : Nat := if k < 44 then k else [56,57,44,45,46,47,48,49,50,51,52,53,54,55,64,65,66,67,68,69,70,71,58,59,60,61,62].getD (k - 44) 0
def xr (l : List Bool) : Bool := l.foldr xor false
variable (d : Dp) (sel : Bool) (W : Nat → K)
/-- bit j of the 100 words: wires through the wire order, IO words 44..70 (rows from 64 only if sel), else 0 -/
def bit (j : Nat) : Bool := xr ((List.range 2768).map fun i => wd b (d.o + i) = j && (W (i / 64)).getLsbD (i % 64)) ^^
  (decide (44 ≤ j / 64 ∧ j / 64 < 71 ∧ (sel ∨ vwd (j / 64) < 64)) && (W (vwd (j / 64))).getLsbD (j % 64))
/-- node c - 1 of layer l (0 = none): table below, bit, or a sum of earlier nodes -/
def node (l : Nat) (T : Nat → Bool) (c : Nat) : Bool :=
  if c = 0 then false else if c ≤ 4096 then T (c - 1) else if c ≤ 10496 then bit b d sel W (c - 4097) else
  let x := wd b (d.DG[l]! + c - 10496); let g := fun i => if f3 x i < c then node l T (f3 x i) else false
  g 0 ^^ g 1 ^^ g 2
/-- field k < 5 of gate p (node + 1); k = 5: check flag + 1 -/
def dg (l k p : Nat) : Nat := f3 (wd b (d.DG[l]! + 1 + wd b d.DG[l]! + 2 * p + k / 3)) (k % 3)
/-- low (l+1) = T_l = A B + C -/
def low : Nat → Nat → Bool
  | 0, _ => false
  | l + 1, p => let n := fun k => node b d sel W l (low l) (dg b d l k p); ((n 0 ^^ n 3) && (n 1 ^^ n 3)) ^^ (n 2 ^^ n 3 ^^ n 4)
def PP (q n : Nat) : Nat := 7 - n / 2 + 8 * (n % 2) + 16 * q
def OP (t n : Nat) : Nat := PP (if t < 4 then 244 + t else 232 + t) n
def isO (p : Nat) : Bool := 236 ≤ p / 16 ∧ p / 16 < 240 ∨ 244 ≤ p / 16 ∧ p / 16 < 248
/-- closing rows of layer 3, check rows below -/
def Gates : Prop := (∀ p < 3968, ¬ isO p → ¬ (3520 ≤ p ∧ p < 3552) → low b d sel W 4 p = false) ∧
  ∀ l < 3, ∀ p < 4096, ¬ isO p → 1 < dg b d l 5 p → low b d sel W (l + 1) p = false
/-- o_t -/
def out (t : Nat) : K := (BitVec.ofBoolListLE ((List.range 64).map fun z => low b d sel W (z % 4 + 1) (OP t (z / 4)) ^^
  xr ((List.range 32).map fun i => wd b (d.o + 2768 + i) = 64 * t + z && low b d sel W 4 (3520 + i)))).cast (by simp)

/-! Cells are numbered 1024 col + row; cell 1024 Cn is the constant 1; OV I t names o_t of instance I. -/
def OV (I t : Nat) : Nat := 2 ^ 40 + 8 * I + t
variable (Cn : Nat)
/-- W(I,u) = kap + XOR of cells -/
def Wl (I u : Nat) : Lc := (d.RF.filter fun x => x % 65536 = I ∧ x / 65536 % 256 = u).map (fun x => (1024 * (x >>> 24 % 65536) + x >>> 40, one)) ++
  (d.CN.filter fun x => x.1 % 65536 = I ∧ x.1 / 65536 = u).map fun x => (1024 * Cn, kT (.ofNat 64 x.2))
def atF (kb k sl I : Nat) (q : GR) : Lc := if q.kind = k ∧ q.slot = sl ∧ (if q.rep then I / 2 ^ kb = q.I / 2 ^ kb else I = q.I) then
  q.e.map fun x => (1024 * (if x.2.2.1 = 1 then x.1 / 2 ^ kb * 2 ^ kb + I % 2 ^ kb else x.1) + x.2.1, ⟨.ofNat 64 (x.2.2.2.getD 0 0), .ofNat 64 (x.2.2.2.getD 1 0), .ofNat 64 (x.2.2.2.getD 2 0)⟩) else []
def G (k sl I : Nat) : Lc := d.rows.flatMap (atF d.kb k sl I)
def oL (I s : Nat) : Lc := if s = 36 then [(OV I 0, one), (OV I 1, yT), (OV I 2, y2T)] else if s = 37 then [(OV I 3, one), (OV I 4, yT), (OV I 5, y2T)]
  else if s = 38 then [(OV I 6, one), (OV I 7, yT)] else []
/-- the 16 glue rows of instance I: four sums of eight products, six products (slots 32..37), six linear rows; o in slots 36..38 -/
def instF (G : Nat → Nat → Nat → Lc) (I : Nat) : List Row :=
  (List.range 4).map (fun j => ⟨(List.range' (8 * j) 8).map fun s => (G 0 s I, G 1 s I), (List.range' (8 * j) 8).flatMap (G 2 · I)⟩) ++
  (List.range' 32 12).map fun s => ⟨if s < 38 then [(G 0 s I, G 1 s I)] else [], G 2 s I ++ oL I s⟩
variable (cell : Nat → K)
def Wv (I u : Nat) : K := (lcv cell (Wl d Cn I u)).c0
def ext (j : Nat) : K := if j < 2 ^ 40 then cell j else out b d sel (Wv d Cn cell ((j - 2 ^ 40) / 8)) ((j - 2 ^ 40) % 8)
/-- the relation of the proof system on the cells; x = the four public words -/
structure Rel (x : Nat → K) : Prop where
  one : cell (1024 * Cn) = 1#64
  gates : ∀ I < 2 ^ d.NI, Gates b d sel (Wv d Cn cell I)
  glue : ∀ I < 2 ^ d.NI, ∀ r ∈ instF (G d) I, dotv (ext b d sel Cn cell) r.ps = lcv (ext b d sel Cn cell) r.c
  pub : ∀ i < 4, lcv cell (G d 3 i 0) = kT (x i)
end LayoutChecks
