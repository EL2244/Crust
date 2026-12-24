import CommitFirst.DumpRelationDefinition
import LayoutCheckers.FlatSealChecker
import LedgerRules.ByteHash
/-! The admission test of the circuit: leF and exF on its parse, BLAKE3 run on the forms of the one table, cid as a chain of oracle calls. -/
set_option autoImplicit false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
section
variable (b : ByteArray) (Cn : Nat) (D : Nat → List (Nat × K)) (H : Nat → HB)
/-- pi, f, vs, Q, D, H are untrusted -/
def leF (c : ByteArray) (id k : Nat) (pi : Nat → Nat) (f : Nat → Nat) (vs : Nat → List (Nat × K × K)) (Q : Array Row → Nat → List Nat) : Bool :=
  let B := parseF b; let d := B.d; let ib := isBit B.BT.toArray f; let R := tabB b B Cn ib; let has := hasB (1024 * Cn) ib (inK R (index R)); let Q := Q R
  let A1 := bkt d.NB (· % 65536) d.RF; let A2 := bkt d.NB (·.1 % 65536) d.CN; let A3 := bkt d.NB (·[0]!) B.RB; let eq := fun a b => has ⟨[], a ++ b⟩
  exactF b && decide (d.NB ≤ 2 ^ d.NI ∧ Cn < 65536) && d.RF.all (· >>> 40 < 1024) && B.RB.all (·[3]! < 2 ^ 30) &&
    eq (kl (D 168)) (var (1024 * Cn)) && eq (kl (D 173)) [(1024 * Cn, kT (.ofNat 64 id))] &&
    (List.range 4).all (fun i => eq (kl (D (169 + i))) (G d 3 (k + i) 0) && (G d 3 (k + i) 0).all (·.1 < 2 ^ 30)) &&
    (rowsG (glueC c)).all (fun r => r.ps.all (fun p => nofree H p.1 && nofree H p.2) && nofree H r.c && has (subR D r)) &&
    (List.range (wd c 2 - wd c 1)).all fun I => let J := pi I; let W := WB { B with d := dI d A1 A2 J, RB := A3.getD J [] } Cn J
      decide (J < d.NB) && blkB (fun y => D (y + 256 * I - 256 * J)) (fun y => H (y + I - J)) B.sel has W J fun _ => muxB Cn ib (fun y => D (y + 256 * I - 256 * J)) B.sel has W J (vs I) ((Q I).map fun k => (R.getD k ⟨[], []⟩).c)
end
def exF (b : ByteArray) (Cn : Nat) (D : Nat → List (Nat × K)) (c : ByteArray) (rk : Nat) (f : Nat → Nat) : Bool :=
  let ib := isBit (parseF b).BT.toArray f; let on := fun I => on56 (1024 * Cn) ib (D (256 * I + 167)) = some true
  D 174 = [(1024 * Cn, .ofNat 64 rk)] && D 175 = [] && (List.range (wd c 2)).all (fun I => on I || D (256 * I + 167) = []) &&
    (rowsG (glueC c)).all fun r => (cols r).all fun x => x / 256 < wd c 2 && 166 ≤ x % 256 && x % 256 < 166 + wd c 3 && (on (x / 256) || x % 256 < 184 || 188 ≤ x % 256)
variable (b : ByteArray) (d : Dp)
/-! Masks: variable j < 6400 = IO bit j, 16384 + j = carry bit j ≥ 6400; the gate checker's tv (z % 4) (OP t (z / 4)) = bit z of o_t. -/
def nmF (a : Array Nat) (c : Nat) : Nat := if c ≤ 21248 then (if c ≤ 4096 then 0 else 2 ^ (if c < 10497 then c - 4097 else c + 12287)) else a.getD (c - 21249) 0
def masksF : Nat → Array Nat
  | 0 => #[]
  | n + 1 => let a := masksF n; let x := wd b (d.DG[0]! + n + 1); a.push (nmF a (f3 x 0) ^^^ nmF a (f3 x 1) ^^^ nmF a (f3 x 2))
/-- the gate checker's place (l, p) in the one table (12288 = none) -/
def plc (l p : Nat) : Nat := let q := p / 16; let n := if p % 16 < 8 then 14 - 2 * (p % 16) else 31 - 2 * (p % 16)
  if q < 224 then (if q % 16 < 12 then 64 * (12 * (q / 16) + q % 16) + 4 * n + l else 12288) else
  if 236 ≤ q ∧ q < 248 then 64 * (if q = 242 then 180 else q - 68) + 4 * n + l else 12288
def factF (a : Array Nat) (p : Nat) : Nat × Nat × Nat := let n := fun k => nmF a (dg b d 0 k p) ^^^ nmF a (dg b d 0 3 p)
  if isRow p then (n 0, n 1, n 2) else if p / 256 = 42 then (n 0, n 1, n 2 ^^^ om b d (p / 64 - 164) (p % 64)) else
  if p / 256 = 44 then (n 0, n 1, n 2 ^^^ om b d (p / 64 - 176) (p % 64)) else (0, 0, 0)
/-- the gate test for this dump -/
def gateF : Bool := let n := min (wd b d.DG[0]!) 100000; let a := masksF b d n; let F := fun l p => factF b d a (plc l p)
  (List.range 4).all (fun k => (List.range 11584).all fun p => dg b d 0 k p ≤ 21248 + n) && (roundsS F 7 0 s0 ((List.range' 336 16).map hf)).any (last b d F false)
/-! cid: a chain of calls G(st; 8 words, counter), with the kinds of the three-tree wallet proof's cid (0: the length of the dump) -/
def blkO (w : Nat → Nat) (n kind lane : Nat) : List (List K) := (List.range (2 * ((n + 15) / 16))).map fun j =>
  (List.range 8).map (fun i => .ofNat 64 (w (8 * j + i))) ++ [.ofNat 64 (j / 2 + kind * 2 ^ 44 + lane * 2 ^ 48 + j % 2 * 2 ^ 52 + 4 * 2 ^ 54)]
def msgF (h : List Nat) (lane : Nat) (c b : ByteArray) : List (List K) :=
  blkO (h.getD · 0) 48 7 lane ++ (blkO (wd c) (c.size / 8) 8 lane ++ (blkO (wd b) (b.size / 8) 10 lane ++ blkO ([b.size / 8].getD · 0) 1 0 lane))
def cidF (O : List K → List K → List K) (h : List Nat) (lane : Nat) (c b : ByteArray) : List K := (msgF h lane c b).foldl O [0, 0, 0, 0]
/-- keyed BLAKE3's output block on 64 bytes (length 64, flags 27), first half -/
def realO (st m : List K) : List K := let w := fun (l : List K) i => (⟨⟨l.getD i 0⟩, ⟨l.getD (i + 1) 0⟩, ⟨l.getD (i + 2) 0⟩, ⟨l.getD (i + 3) 0⟩⟩ : LedgerRules.ChainCircuits.W4)
  let o := LedgerRules.ChainCircuits.ByteBridge.cmp ⟨m.getD 8 0⟩ (LedgerRules.ChainCircuits.ByteBridge.lf 64 27) (w st 0) (w m 0) (w m 4); [o.a.toBitVec, o.b.toBitVec, o.c.toBitVec, o.d.toBitVec]
def hdF (s : List Nat) (c : ByteArray) : List Nat := ((hdS s c).set 0 0x706663).set 10 7
/-- all but cid: dump b with Cn columns of cells and data rows from r0 carries file c with id and rank -/
def fitF (Cn r0 : Nat) (b c : ByteArray) (id rk : Nat) (h : Hint) : Bool :=
  decide (wd c 0 = id) && framed c && exF b Cn h.D c rk h.f && leF b Cn h.D h.H c id 0 h.pi h.f h.vs h.Q && gateF b (parseF b).d && (gwF b (parseF b).d && wfF (parseF b) Cn r0)
/-- the proof system named cid (shape s with entries 10 to 14 fixed at 1, 0, 0, 0, 4 and four public words; dump b) proves file c with id and rank -/
def admitF (O : List K → List K → List K) (cid : List K) (s : List Nat) (b c : ByteArray) (id rk : Nat) (h : Hint) : Bool :=
  cidF O (hdF s c) s[29]! c b = cid && decide (s.length = 31 ∧ s[7]! = id ∧ s[30]! = rk ∧ s[29]! < 16 ∧ (s.drop 10).take 5 = [1, 0, 0, 0, 4] ∧ s[25]! = 4) && fitF (cnOf s) 4 b c id rk h
end CommitFirst
