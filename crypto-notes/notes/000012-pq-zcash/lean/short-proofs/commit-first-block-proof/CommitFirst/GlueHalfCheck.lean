import CommitFirst.CounterCensusTest
import CommitFirst.AdmissionCheck
/-! The glue half: a test that every row of the dump, but for the carries, follows from the file. -/
set_option autoImplicit false
namespace CommitFirst.Back
open TowerField RowChecker CompiledCircuits LayoutChecks CounterCensusModel
/-- advice: S = cells and bits as forms in the file's words, D the converse; per block (on, adder, LF = l0 + dl be); the loader's eliminations; carry cells, packed cells, their bits -/
structure Ad where
  (S D : Nat → Fm)
  (on ad car pk : Nat → Bool)
  (l0 dl : Nat → K)
  (be f : Nat → Nat)
  T : List (Nat × List (Nat × Nat × K))
  g : Nat → Nat → Nat
variable (h : Ad) (o n id rk : Nat) (row : Nat → Row) (Kn : Array Bool)
def tau (x : Nat) : Fm := if x < 2 ^ 30 then h.S x else let I := (x - 2 ^ 30) / 8; let t := (x - 2 ^ 30) % 8
  if !h.on I then [] else if t < 4 then [(256 * I + (184 + t), 1)] else if (h.l0 I).getLsbD 63 then [(256 * I + (176 + t), 1)] else []
def kn (c : Nat) : Bool := Kn.getD c false
def cst (c : Nat) (a : K) : Bool := kn Kn c && h.D c = [(o, a)]
/-- a form that vanishes: a linear row, a public word, a tie under a constant LF, AND of constants -/
def zf (x : Nat × Nat × K) : Lc := if x.1 < 2 ^ 40 then (if (row x.1).ps = [] then cp (co x.2.1) (row x.1).c else []) else let I := (x.1 - 2 ^ 40) / 16; let u := x.1 % 16; let c := 256 * I
  if n ≤ I then [] else if u < 12 then (if cst h o Kn (c + 167) (h.l0 I) && (h.l0 I).getLsbD (57 + u / 2) then var (c + (180 + u % 4)) ++ var (c + inW u) else []) else
  if u = 12 then (let a := fun j => ((h.D (c + j)).headD (0, 0)).2; if cst h o Kn (c + 188) (a 188) && cst h o Kn (c + 189) (a 189) then var (c + 192) ++ [(168, kT (a 188 &&& a 189))] else []) else
  var (160 + u) ++ [(168, kT (.ofNat 64 (if u = 13 then id else if u = 14 then rk else 0)))]
def known (l : List (Nat × List (Nat × Nat × K))) (Kn : Array Bool) : Array Bool := l.foldl (fun Kn s => let L := norm (var s.1 ++ s.2.flatMap fun x => scale (kT x.2.2) (zf h o n id rk row Kn x))
  if L.all (kn Kn ·.1) && norm (kl (h.D s.1) ++ sub h.D L) = [] then Kn.setIfInBounds s.1 true else Kn) Kn
def lam (I u : Nat) : Lc := [(o, kT (bitK ((h.l0 I).getLsbD (57 + u / 2)))), (h.be I, kT (bitK ((h.dl I).getLsbD (57 + u / 2))))]
def mux (I t : Nat) : Row := ⟨[t, 4 + t, 8 + t].map fun u => (lam h o I u, kl (h.D (256 * I + (180 + t))) ++ kl (h.D (256 * I + inW u))), []⟩
def tbl (ib : Nat → Bool) (l : List Row) : Array Row := (⟨[], []⟩ :: l.flatMap fun r => if small 2147483648 r then let p := pol o ib r; canon (norm (cp T.c1 p ++ cp T.c2 p)) :: co3 p else []).toArray
def pl (x : Nat) : Bool := x < 2 ^ 30 && !h.car x && !h.pk x
def blk (ib : Nat → Bool) (W : Nat → Lc) (I : Nat) : Bool := let rd := fun l : List Nat => l.all fun j => kn Kn (256 * I + j) && norm (kl (h.D (256 * I + j)) ++ W (vwd (j - 122))) = []
  (List.range' 44 19).all (fun u => (W u).all (pl h ·.1)) && (if h.ad I then decide (I < n) && rd (List.range' 188 5) else (List.range' 58 5).all (W · = [])) &&
  if h.on I then decide (I < n) && rd (166 :: List.range' 168 12) && kn Kn (256 * I + 167) && norm (kl (h.D (256 * I + 167)) ++ kl [(o, h.l0 I), (h.be I, h.dl I)]) = [] &&
    norm (W 57 ++ kl [(o, h.l0 I &&& msk)]) = [] && h.dl I &&& msk = 0 && (h.l0 I).getLsbD 56 && ib (h.be I) else (List.range' 44 14).all (W · = [])
def backL (b : ByteArray) (B : DB) (Cn : Nat) (c : ByteArray) : List Bool := let d := B.d; let o := 1024 * Cn; let n := wd c 2; let m := 2 ^ d.NI; let ib := isBit B.BT.toArray h.f
  let Kn := known h o n id rk (rowAt c (offs c) (2 ^ min (wd c 4) 13)) h.T ((Array.range (256 * n)).map fun x => norm (var x ++ sub (tau h) (kl (h.D x))) = [])
  let F := ((rowsG (glueC c)).filter fun r => (cols r).all (kn Kn)).map (subR h.D); let R0 := tbl o (fun _ => false) F; let i0 := index R0
  let R := tbl o ib (F ++ ((List.range' (2 ^ 30) (8 * m)).filter fun x => (kl (tau h x)).all (kn Kn ·.1)).map (fun x => eqR (var x) (sub h.D (kl (tau h x)))) ++ ((List.range (4 * m)).filter fun x => h.on (x / 4) && kn Kn (256 * (x / 4) + (180 + x % 4))).map fun x => mux h o (x / 4) (x % 4)); let i := index R
  let A1 := bkt m (· % 65536) d.RF; let A2 := bkt m (·.1 % 65536) d.CN; let A3 := bkt m (·[0]!) B.RB; let A := buckets d.kb (132 * m) d.rows
  [pl h o && h.S o = [(168, 1)], B.BT.all fun q => pl h q[3]! && h.pk q[4]! && !h.car q[4]! && q[5]! < 64 && h.g q[4]! q[5]! = q[3]! && hasB o (fun _ => false) (inK R0 i0) (mulR (var q[3]!) (var q[3]!) (var q[3]!)),
   (List.range 4).all fun j => (G d 3 j 0).all (pl h ·.1) && kn Kn (169 + j) && norm (kl (h.D (169 + j)) ++ G d 3 j 0) = [],
   (List.range m).all fun I => blk h o n Kn ib (WB { B with d := dI d A1 A2 I, RB := A3.getD I [] } Cn I) I,
   (List.range m).all fun I => (instB b B (fun k sl I => (A.getD (key d.kb k sl I) []).flatMap (atF d.kb k sl I)) I).all fun r =>
     (cols r).all (fun x => pl h x || 2 ^ 30 ≤ x && x < 2 ^ 30 + 8 * m) && hasB o ib (inK R i) r]
def backOk (b : ByteArray) (B : DB) (Cn : Nat) (c : ByteArray) : Bool := (backL h id rk b B Cn c).all (·)
end CommitFirst.Back
