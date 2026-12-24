import Verifier.BinaryFieldArithmetic
/-! Weights pulled through Keccak rounds: transposed linear steps, gate tables, one layer on one half state. -/
namespace TerminalVerifier.KeccakLayerWeights
def rot : Array Nat := #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def pi (l : Nat) : Nat := (l % 5 * 2 + l / 5 * 3) % 5 * 5 + l / 5
def rc : Array UInt64 := #[0x1, 0x8082, 0x800000000000808A, 0x8000000080008000, 0x808B, 0x80000001, 0x8000000080008081, 0x8000000000008009, 0x8A, 0x88,
  0x80008009, 0x8000000A, 0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800A,
  0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
@[inline] def tab (n : Nat) (g : Nat → F) : Array F := .ofFn (n := n) fun i => g i
@[inline] def rd (a : Array F) (i : Nat) : F := a.getD i 0
def lsum (x : UInt64) (a : Array F) (o : Nat) : F := (64).fold (fun i _ s => if x.toNat.testBit i then s + rd a (o + i) else s) 0
/-! Transposed linear steps on 1,600 weights (place 64 lane + z). -/
section
variable {M} [Add M]
@[inline] def gp (q : Nat → M) (e i : Nat) : M := q i + q ((i + 64 * (e % 5)) % 320) + q ((i / 64 + 5 - e % 5) % 5 * 64 + (i + e) % 64)
@[inline] def par (a : Nat → M) (i : Nat) : M := a i + a (i + 320) + a (i + 640) + a (i + 960) + a (i + 1280)
end
def theta (a : Array F) (es : List Nat) : Array F := let p := tab 320 (par (rd a)); let q := es.foldl (fun q e => tab 320 (gp (rd q) e)) p
  let s := tab 320 fun i => rd p i + rd q i; tab 1600 fun i => rd a i + rd s (i % 320)
def src (i : Nat) : Nat := 64 * pi (i / 64) + (i + rot[i / 64]!) % 64
def dst (i : Nat) : Nat := let l := (i / 64 % 5 + 3 * (i / 320)) % 5 + 5 * (i / 64 % 5); 64 * l + (i % 64 + 64 - rot[l]!) % 64
def lT (t : Array F) : Array F := theta (tab 1600 fun i => rd t (src i)) [1]
def iT (a : Array F) : Array F := let t := theta a [1, 2, 4, 8, 16, 32, 128]; tab 1600 fun i => rd t (dst i)
/-- A row has 11 wires (5 of the state, 6 inner ones).  Terms: 0-10 linear parts of the outputs, 11-13 the nl left operands,
14.. right operands for (left, output) in pr; tr i = the terms that read input i. -/
structure Gt where (nl : Nat) (pr : List (Nat × Nat)) (tr : List (List Nat))
def chi : Gt := ⟨3, [(0, 4), (0, 0), (1, 1), (1, 2), (2, 3)], [[0, 3, 13, 14], [1, 4, 11], [2, 0, 15, 16], [3, 1, 12], [4, 2, 17, 18]]⟩
/-- the two layers of χ⁻¹ in ranks (3, 1) or (2, 2) -/
def in1 (m : Bool) : Gt := if m then ⟨3, [(0, 5), (0, 6), (1, 8), (1, 9), (2, 10), (0, 7)], [[0, 11], [1, 14, 12], [2, 15, 16, 13], [3, 17, 18], [4, 19]]⟩
  else ⟨2, [(0, 5), (0, 7), (1, 6), (0, 8)], [[0, 17, 12], [1, 11], [2, 15, 16], [3, 14], [4]]⟩
def in2 (m : Bool) : Gt := if m then ⟨1, [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], [[0, 1, 3, 18], [0, 2, 4, 11, 1, 14], [2, 0, 3, 17],
    [0, 2, 4, 11, 1, 3, 14, 16], [0, 2, 4, 11], [0, 2, 4, 11], [1, 15], [1, 3, 4], [0, 3, 17], [14], [0, 2, 4, 11, 1]]⟩
  else ⟨2, [(0, 0), (0, 3), (0, 1), (1, 4), (1, 2), (1, 1)], [[0, 3, 1, 16, 17, 15], [1, 4, 2, 14], [2, 0, 3, 15, 19, 17], [3, 1, 4, 14, 12],
    [4, 2, 0, 18, 11], [2, 14], [1, 16, 17], [0, 3, 15], [2, 4, 18]]⟩
/-- place of wire x of row r < 320, and back -/
def pos (x r : Nat) : Nat := if x < 10 then x / 5 * 1600 + r / 64 * 320 + x % 5 * 64 + r % 64 else 3200 + r
def xo (j : Nat) : Nat := if j < 3200 then j / 1600 * 5 + j / 64 % 5 else 10
def ro (j : Nat) : Nat := if j < 3200 then j % 1600 / 320 * 64 + j % 64 else j - 3200
def Gt.lp (g : Gt) (l r : Nat) : Nat := 64 * (g.nl * (r / 64) + l) + r % 64
@[inline] def Gt.term {M} (g : Gt) (P : M → Nat → M) (cy w : Nat → M) (r t : Nat) : M := if t < 11 then w (pos t r) else if t < 14 then cy (g.lp (t - 11) r) else
  let p := g.pr.getD (t - 14) (0, 0); P (w (pos p.2 r)) (g.lp p.1 r)
def gate (f : GF) (g : Gt) (phi : Map) (cu cy w : Array F) : Array F :=
  let T : Array (Array F) := .ofFn (n := 320) fun r => tab (14 + g.pr.length) (g.term (fun x u => f.mul (phi x) (rd cu u)) (rd cy) (rd w) r)
  tab (if g.tr.length ≤ 5 then 1600 else 3520) fun j => let t := T.getD (ro j) #[]; (g.tr.getD (xo j) []).foldl (fun s i => s + rd t i) 0
/-- N calls, call c' nu + u; C states a call, state i at round cr i, bw i rounds back and fw i on; the first m31 values of c' use ranks (3, 1).
ht = 1: state 0 holds In lanes 0-19 and Out lanes 0-4, its backward side starts at round 24 -/
structure Sh where (N C J nu up mm m31 s8 pl ht : Nat) (bw fw cr so : Array Nat)
namespace Sh
variable (B : Sh)
/-! Half h = 2 (c' C + i) + side (0 forward, 1 backward) in layer d = 1.. -/
def st (h : Nat) : Nat := h / 2 % B.C
def gt (d h : Nat) : Option Gt := if h % 2 = 0 then (if d ≤ B.fw[B.st h]! then some chi else none) else
  if d ≤ 2 * B.bw[B.st h]! then some ((if d % 2 = 1 then in1 else in2) (h / 2 / B.C < B.m31)) else none
def rcd (d h : Nat) : UInt64 := rc[if h % 2 = 0 then B.cr[B.st h]! + d - 1 else (if B.st h < B.ht then 24 else B.cr[B.st h]!) - 1 - d / 2]!
/-- first left lane -/
def off (d h : Nat) : Nat := h.fold (fun i _ s => s + 5 * (B.gt d i).elim 0 (·.nl)) 0
def nsy (d : Nat) : Nat := (B.off d (2 * (B.mm * B.C)) + B.s8 - 1) / B.s8 * 8
end Sh
/-- a product layer after its rounds -/
structure Ly where (phi : Map) (wy wu : Array F) deriving Inhabited
/-- weights of right and left places on n lanes from p: symbol 8g + a holds octet a of lanes g s8 .. -/
def cucy (f : GF) (s8 : Nat) (E : Ly) (p n : Nat) : Array F × Array F := let g := p / s8; let r := Array.range' (8 * g) (8 * ((p + n + s8 - 1) / s8 - g))
  let e := fun (w : Array (Array F)) => tab (64 * n) fun i => let l := p + i / 64; w[8 * (l / s8 - g) + i % 64 / 8]![8 * (l % s8) + i % 8]!
  (e (r.map fun b => f.tpow E.wu[b]! (8 * s8)), e (r.map fun b => f.dual E.wy[b]!))
/-- weights of half h below layer d -/
def pull (f : GF) (B : Sh) (E : Ly) (d h : Nat) (s : Array F) : Array F := match B.gt d h with
  | none => s
  | some g => let c := cucy f B.s8 E (B.off d h) (5 * g.nl); let G := gate f g E.phi c.1 c.2
    if h % 2 = 0 then lT (G s) else if d % 2 = 0 then G (iT s) else G s
@[specialize] def sum (n : Nat) (g : Nat → F) : F := n.fold (fun i _ s => s + g i) 0
/-- over the units that have a call at c -/
@[inline] def Sh.us (B : Sh) (c : Nat) (g : Nat → F) : F := sum (min B.nu (B.N - c * B.nu)) g
/-- round constants on the halves with q -/
def kst (f : GF) (B : Sh) (d : Nat) (q : Nat → Prop) [DecidablePred q] (w : Array F) (S : Array (Array F)) : F := sum (2 * (B.mm * B.C)) fun h =>
  if q h ∧ (B.gt d h).isSome then f.mul (B.us (h / 2 / B.C) (rd w)) (lsum (B.rcd d h) (S.getD h #[]) 0) else 0
/-- side y of the system (3,200 places a call), folded over the units -/
def top (f : GF) (B : Sh) (w A : Array F) (c y : Nat) : Array F := tab 1600 fun j => B.us c fun u =>
  let a := rd A (3200 * (c * B.nu + u) + (y + j)); if a.isZero then 0 else f.mul (rd w u) a
/-- weights of junction k from its 20 coins -/
def junc (f : GF) (js : F) (z : Array F) : Array F := let t := z.map fun x => f.tpow (f.mul js x) 80; tab 1600 fun j => t[j / 80]![j % 80]!
def tops (f : GF) (B : Sh) (w A : Array F) (js : F) (z : Nat → Array F) (h : Nat) : Array F := let k := (h + 2) / 2 - h % 2
  if k % B.C ≠ 0 then junc f js (z k) else if B.ht = 0 then top f B w A (h / 2 / B.C) (1600 * (1 - h % 2)) else lT ((junc f js (z (h / 2 / B.C * B.C))).extract 0 320)
/-- first symbol of unit group h -/
def Sh.sb (B : Sh) (h : Nat) : Nat := h.fold (fun i _ s => s + (B.so[i]! + B.pl - 1) / B.pl * 8) 0
/-- symbol sb h + 8g + e holds, at bit u pl + v, bit e of octet g pl + v of unit h up + u; r k = weights of state k -/
def syms (f K : GF) (B : Sh) (w : Array F) (r : Array (Array F)) (ph : Map) : Array F := (B.nu / B.up).fold (fun h _ o =>
  let I := (Array.range B.up).map fun u => (f.tpow (rd w (h * B.up + u)) f.s).map ph
  let M := pmap B.pl fun v => Map.build (tab f.s fun a => sum B.up fun u => K.mul K.bs[u * B.pl + v]! I[u]![a]!)
  o ++ pmap ((B.so[h]! + B.pl - 1) / B.pl * 8) fun j => let x := j / 8 * B.pl
    sum (min B.pl (B.so[h]! - x)) fun v => M[v]! (rd (r.getD ((x + v) / 200) #[]) ((x + v) % 200 * 8 + j % 8))) #[]
end TerminalVerifier.KeccakLayerWeights
