import CommitFirst.DumpRelationDefinition
/-! What V computes in the front of the protocol from the dump, for any coefficient type (executable).
Tables are functions of numbers: positions p < 12288, instances I, rows u < 256, columns. -/
set_option autoImplicit false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
variable {E : Type} [Add E] [Mul E] [Zero E] [One E] (b : ByteArray) (B : DB) (Cn : Nat)
def slotRow (s : Nat) : Nat := if s < 32 then s / 8 else s - 28
/-- U(p); kap = tensor of (1, kap_b), et t = eta^t, bX z = X^z, thp z = th^z -/
def Upos (kap et bX thp : Nat → E) (zz c' : E) (p : Nat) : E :=
  if isRow p then kap (p / 64) * c' * bX (p % 64) else if p < 11584 then
    let t := if p / 256 = 44 then p / 64 - 176 else p / 64 - 164
    kap (8 + t / 3) * zz * et (t % 3) * thp (p % 64)
  else if 12224 ≤ p ∧ p < 12268 then kap (slotRow (p - 12224)) * zz else 0
/-- o_t of instance I is dropped (q = 176 + t) -/
def unB (I q : Nat) : Bool := let u := if I < B.d.NB then wd b (B.un + I) else 0
  (q = 177 && u.testBit 0) || ((q = 178 || q = 179) && u.testBit 1)
@[inline] def addA (a : Array E) (i : Nat) (x : E) : Array E := a.modify i (· + x)
def nN : Nat := min (wd b B.d.DG[0]!) 100000
def back : Nat → Array E → Array E
  | 0, a => a
  | i + 1, a => let c := 21249 + i; let x := wd b (B.d.DG[0]! + c - 21248); let s := a.getD c 0
    let g := fun (a : Array E) k => if f3 x k < c then addA a (f3 x k) s else a
    back i (g (g (g a 0) 1) 2)
/-- the pull-back: weights of the nodes -/
def pullA (wa wb wc : Nat → E) : Array E := back b B (nN b B) ((List.range 12224).foldl (fun a p =>
  addA (addA (addA (addA a (dg b B.d 0 0 p) (wa p)) (dg b B.d 0 1 p) (wb p)) (dg b B.d 0 2 p) (wc p))
    (dg b B.d 0 3 p) (wa p + wb p + wc p)) (Array.replicate (21249 + nN b B) 0))
def bw (a : Array E) (j : Nat) : E := if j < 17152 then a.getD (4097 + j) 0 else 0
def icw (u : Nat) : Nat := if u < 44 then u else u - 84
def ivw (u : Nat) : Nat := if u < 56 then u + 2 else if u < 58 then u - 12 else u + 8
/-- the table B -/
def wN (a : Array E) (thp : Nat → E) (u z : Nat) : E :=
  if u < 44 ∨ 128 ≤ u ∧ u < 247 then bw a (6400 + wd b (B.d.o + (64 * icw u + z))) else if u < 63 then bw a (64 * ivw u + z)
  else if u = 63 then thp z else if u < 128 ∧ u = 68 + z then 1 else 0
/-- Σ_z f z · (bit z of x) -/
def dotB (f : Nat → E) (x : K) : E := ((List.range 64).map fun z => if x.getLsbD z then f z else 0).sum
/-- weights on e(variable): glue rows, forms, bit parts of words.  cs k s = weight of side k of slot s -/
def Ge (io : K → E) (η : E) (eq wf : Nat → E) (cs w : Nat → Nat → E) : List (Nat × E) :=
  B.d.rows.flatMap (fun q => let c := fun (x : Nat × Nat × Nat × List Nat) i => io (.ofNat 64 (x.2.2.2.getD i 0))
    if q.kind < 3 then let s := eq q.I * (if q.slot < (if q.kind < 2 then 38 else 64) then cs q.kind q.slot else 0)
      q.e.map fun x => (1024 * x.1 + x.2.1, s * (c x 0 + η * c x 1 + η * η * c x 2))
    else q.e.map fun x => (1024 * x.1 + x.2.1, (if q.kind = 3 ∧ q.I = 0 then wf q.slot else 0) * c x 0)) ++
  B.RB.map fun x => (x[3]!, eq x[0]! * dotB (w x[1]!) (.ofNat 64 x[2]!))
def csN (wa wb wc : Nat → E) (k s : Nat) : E := (if k = 0 then wa else if k = 1 then wb else wc) (12224 + s)
/-- G(one) -/
def gOne (G : List (Nat × E)) : E := (G.map fun e => if e.1 = 1024 * Cn then e.2 else 0).sum
/-- entries (row u, cell, weight) of the table A; lk bit = (cell, z) -/
def Te (lk : Nat → Nat × Nat) (eq : Nat → E) (G : List (Nat × E)) : List (Nat × Nat × E) :=
  G.map (fun e => if e.1 = 1024 * Cn then (0, 0, 0) else if Cn < e.1 / 1024 then (68 + (lk e.1).2 % 60, (lk e.1).1, e.2) else (63, e)) ++
  B.d.RF.map fun x => (x / 65536 % 256, 1024 * (x >>> 24 % 65536) + x >>> 40, eq (x % 65536))
def lkOk (lk : Nat → Nat × Nat) : Bool := B.BT.all fun q => lk q[3]! = (q[4]!, q[5]!)
/-- ee(z); xi = tensor of (1, 1/x) on u -/
def eeN (xi : Nat → E) (w : Nat → Nat → E) (z : Nat) : E := ((List.range 256).map fun u => xi u * w u z).sum
/-- constants of the virtual words; rw = tensor of (1, x) on u -/
def kcN (eq rw ee : Nat → E) : E := (B.d.CN.map fun x => rw (x.1 / 65536) * (eq (x.1 % 65536) * dotB ee (.ofNat 64 x.2))).sum
/-- A'(row); tt = tensor of (1, 1/x) on columns -/
def apA (rw tt : Nat → E) (T : List (Nat × Nat × E)) : Array E :=
  T.foldl (fun a e => addA a (e.2.1 % 1024) (tt (e.2.1 / 1024) * (rw e.1 * e.2.2))) (Array.replicate 1024 0)
end CommitFirst
