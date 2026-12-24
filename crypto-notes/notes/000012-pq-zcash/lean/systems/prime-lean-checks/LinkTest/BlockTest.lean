import LinkStatement.BlockMatrices
/-! The block test: the linear part of the block rows (add) or of the wide rows, run on masks; row numbers are hints. -/
namespace PrimeDesign.CircuitLink.BlockMatrix
abbrev SW := Array Nat
def mk (f : Nat → Nat) : SW := Array.ofFn (n := 32) fun i => f i
def SW.g (a : SW) (i : Nat) : Nat := a.getD i 0
def cl (j i : Nat) : Nat := 2 ^ (256 * i + j)
def w32 (q : Nat) : SW := mk fun i => cl (q / 2) (32 * (q % 2) + i)
def xr (a b : SW) : SW := mk fun i => a.g i ^^^ b.g i
def ror (a : SW) (n : Nat) : SW := mk fun i => a.g ((i + n) % 32)
def shl (a : SW) : SW := mk fun i => if i = 0 then 0 else a.g (i - 1)
variable (M : Mats)
def row (r a b c : Nat) : Bool := M[r]? = some (a, b, c)
def put (ρ : Nat → Nat) (a b c : Nat → Nat) (n := 32) : Bool := (List.range n).all fun i => row M (ρ i) (a i) (b i) (c i)
def rn (q i : Nat) : Nat := 256 * (32 * (q % 2) + i) + q / 2
/-- o = s + u, by the carries s + u + o. -/
def addN (q : Nat) (s u o : SW) : Bool := let c := xr (xr s u) o
  put M (rn q) (xr o u).g (xr o s).g (fun i => c.g i ^^^ c.g (i + 1)) 31 && row M (rn q 31) 0 0 (c.g 0)
def zq (q : Nat) : Nat := q - (q - 312) / 6
def nxt (v : List SW) (g : Mix) (A D C : SW) : List SW := (((v.set g.a A).set g.d D).set g.c C).set g.b (ror (xr (v.getD g.b #[]) C) g.s)
def stepN (m v : List SW) (g : Mix) (n : Nat) : List SW × Bool :=
  let q := 3 * n; let a := v.getD g.a #[]; let b := v.getD g.b #[]; let x := m.getD g.m #[]; let j := w32 (zq q); let A := w32 (zq (q + 1)); let D := ror (xr (v.getD g.d #[]) A) g.r
  let C := if 312 ≤ q ∧ q % 6 = 3 then xr (w32 (360 + g.c)) (w32 (zq (268 + 6 * g.c))) else w32 (zq (q + 2))
  (nxt v g A D C, put M (rn q) (xr a x).g (xr b x).g (xr j x).g && addN M (q + 1) (xr (xr a b) x) (shl j) A && addN M (q + 2) (v.getD g.c #[]) D C)
/-- s + u, by a word of carries. -/
def addW (n j : Nat) (s u : SW) : SW × Bool := let j := 3 * (n % 2) + j; let t := 6 * (n / 8) + j; let o := w32 (4 * (if t = 83 then 94 else t) + n / 2 % 4); let c := shl o
  (xr (xr s c) u, put M (1024 * (n / 8) + 128 * j + 32 * (n / 2 % 4) + ·) (xr s c).g (xr u c).g (xr o c).g)
def stepW (m v : List SW) (g : Mix) (n : Nat) : List SW × Bool :=
  let p := addW M n 0 (v.getD g.a #[]) (v.getD g.b #[]); let A := addW M n 1 p.1 (m.getD g.m #[]); let D := ror (xr (v.getD g.d #[]) A.1) g.r; let C := addW M n 2 (v.getD g.c #[]) D
  (nxt v g A.1 D C.1, p.2 && A.2 && C.2)
def go (st : List SW → Mix → Nat → List SW × Bool) : List Mix → Nat → List SW → Option (List SW)
  | [], _, v => some v | g :: l, n, v => let r := st v g n; if r.2 then go st l (n + 1) r.1 else none
def ws (j n : Nat) : List SW := (List.range n).map fun i => w32 (2 * j + i)
def sel (add : Bool) (j : Nat) : Bool := (List.range 8).all fun i => put M (if add then rn (344 + 8 * j + i) else (14592 + 256 * j + 32 * i + ·))
  (fun _ => cl 167 (59 + 2 * j + i / 4)) (xr (w32 (2 * 180 + i)) (w32 (2 * (168 + 4 * j) + i))).g fun _ => 0
def adds : Bool := put M (256 * · + 184) (fun i => cl 188 i ^^^ cl 190 i) (fun i => cl 189 i ^^^ cl 190 i) (fun i => cl 190 i ^^^ if i < 63 then cl 190 (i + 1) else cl 191 0) 64 &&
  row M 441 0 0 (cl 190 0 ^^^ cl 191 1) && put M (256 * · + 697) (fun _ => 0) (fun _ => 0) (fun i => cl 191 (i + 2)) 62 && put M (256 * · + 186) (cl 188) (cl 189) (cl 192) 64
def start (P : Arx) : List SW := ws 176 8 ++ P.iv.map (fun c => mk fun i => if c.getLsbD i then cl 167 56 else 0) ++ ws 166 2 ++ (ws 167 2).map fun a => mk fun i => if i < 8 then a.g i else 0
def outs (add : Bool) (v : List SW) : Bool := (List.range 8).all fun i => put M (if add then rn (360 + i) else (15360 + 32 * i + ·)) (fun _ => 0) (fun _ => 0)
  (xr (w32 (2 * 184 + i)) (xr (v.getD i #[]) (v.getD (i + 8) #[]))).g
/-- With bit 63 on, the words from 180 hold the upper half. -/
def upper (v : List SW) : Bool := (List.range 8).all fun i => put M (rn (374 + i)) (fun _ => cl 167 63)
  (xr (xr (w32 (2 * 180 + i)) (w32 (2 * 176 + i))) (v.getD (i + 8) #[])).g fun _ => 0
def test (P : Arx) (add : Bool) (M : Mats) : Bool := let m := ws 168 8 ++ ws 172 8
  (go (if add then stepN M m else stepW M m) P.l 0 (start P)).any (fun v => outs M add v && (!add || upper M v)) && sel M add 0 && sel M add 1 && (!add || adds M)
end PrimeDesign.CircuitLink.BlockMatrix
