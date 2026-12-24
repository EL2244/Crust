import Verifier.ByteWordBasics
/-! Fields GF(2^s), s <= 32 (Sm, UInt32) or 80..128 (GF, F); linear maps; polynomials; K over F. All values in normal form. -/
namespace TerminalVerifier
namespace F
@[inline] def xor (a b : F) : F := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩
instance : Add F := ⟨xor⟩
instance : OfNat F 2 := ⟨⟨2, 0⟩⟩
def ofNat (n : Nat) : F := ⟨n.toUInt64, (n >>> 64).toUInt64⟩
def toNat (a : F) : Nat := a.lo.toNat + a.hi.toNat <<< 64
@[inline] def isZero (a : F) : Bool := (a.lo ||| a.hi) == 0
@[inline] def bit (a : F) (i : Nat) : Bool := if i < 64 then (a.lo >>> i.toUInt64) &&& 1 == 1 else i < 128 && (a.hi >>> (i - 64).toUInt64) &&& 1 == 1
/-- X^i -/
@[inline] def pow2 (i : Nat) : F := if i < 64 then ⟨1 <<< i.toUInt64, 0⟩ else if i < 128 then ⟨0, 1 <<< (i - 64).toUInt64⟩ else ⟨0, 0⟩
@[inline] def shl (a : F) (n : Nat) : F := if n = 0 then a else if n < 64 then ⟨a.lo <<< n.toUInt64, a.hi <<< n.toUInt64 ||| a.lo >>> (64 - n).toUInt64⟩
  else if n < 128 then ⟨0, a.lo <<< (n - 64).toUInt64⟩ else ⟨0, 0⟩
@[inline] def shr (a : F) (n : Nat) : F := if n = 0 then a else if n < 64 then ⟨a.lo >>> n.toUInt64 ||| a.hi <<< (64 - n).toUInt64, a.hi >>> n.toUInt64⟩
  else if n < 128 then ⟨a.hi >>> (n - 64).toUInt64, 0⟩ else ⟨0, 0⟩
@[inline] def of32 (a : UInt32) : F := ⟨a.toUInt64, 0⟩
end F
/-- carry-less product of two words below 2^32, by masked integer products (the method of T. Pornin's constant-time GHASH in BearSSL) -/
def cl32 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x11111111; let x1 := x &&& 0x22222222; let x2 := x &&& 0x44444444; let x3 := x &&& 0x88888888
  let y0 := y &&& 0x11111111; let y1 := y &&& 0x22222222; let y2 := y &&& 0x44444444; let y3 := y &&& 0x88888888
  ((x0 * y0 ^^^ x1 * y3 ^^^ x2 * y2 ^^^ x3 * y1) &&& 0x1111111111111111) ||| ((x0 * y1 ^^^ x1 * y0 ^^^ x2 * y3 ^^^ x3 * y2) &&& 0x2222222222222222) |||
  ((x0 * y2 ^^^ x1 * y1 ^^^ x2 * y0 ^^^ x3 * y3) &&& 0x4444444444444444) ||| ((x0 * y3 ^^^ x1 * y2 ^^^ x2 * y1 ^^^ x3 * y0) &&& 0x8888888888888888)
@[inline] def cl64 {α} (a b : UInt64) (k : UInt64 → UInt64 → α) : α :=
  let a0 := a &&& 0xffffffff; let a1 := a >>> 32; let b0 := b &&& 0xffffffff; let b1 := b >>> 32
  let l := cl32 a0 b0; let h := cl32 a1 b1; let m := cl32 (a0 ^^^ a1) (b0 ^^^ b1) ^^^ l ^^^ h
  k (l ^^^ m <<< 32) (h ^^^ m >>> 32)
/-! polynomials over GF(2) as numbers; Rabin's test; the smallest low with X^s + low irreducible -/
def nmod (m d : Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => nmod m d n (if a.testBit (d + n) then a ^^^ m <<< n else a)
def nsq (s a : Nat) : Nat := (List.range s).foldl (fun r i => if a.testBit i then r ||| 1 <<< (2 * i) else r) 0
def ngcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => if b = 0 then a else ngcd n b (nmod b b.log2 (a.log2 + 1 - b.log2) a)
def irr (s low : Nat) : Bool := let m := 2 ^ s + low
  let r := (List.range' 1 s).foldl (fun (p : Nat × Bool) d => let a := nmod m s s (nsq s p.1); (a, p.2 && (d = s || s % d ≠ 0 || ngcd (s + 2) m (a ^^^ 2) = 1))) (2, true)
  r.2 && r.1 = 2
def lowOf (s : Nat) : Nat := (((List.range 4096).map (2 * · + 3)).find? (irr s)).getD 0
/-- byte tables of an F2-linear map on the low n bits -/
structure Map where
  nb : Nat
  t : Array F
deriving Inhabited, DecidableEq
/-- all sums of v 0, .., v (k-1) -/
def tbl (v : Nat → F) : Nat → Array F
  | 0 => #[0]
  | k + 1 => let t := tbl v k; t ++ t.map (· + v k)
def Map.build (im : Array F) : Map := let nb := (im.size + 7) / 8; ⟨nb, nb.fold (fun i _ t => t ++ tbl (fun k => im.getD (8 * i + k) 0) 8) #[]⟩
def Map.go (t : Array F) : Nat → Nat → UInt64 → UInt64 → UInt64 → UInt64 → F
  | 0, _, _, _, l, h => ⟨l, h⟩
  | n + 1, o, x, y, l, h => let e := t[o + (x &&& 255).toNat]!; go t n (o + 256) (x >>> 8 ||| y <<< 56) (y >>> 8) (l ^^^ e.lo) (h ^^^ e.hi)
@[inline] def Map.ap (m : Map) (a : F) : F := Map.go m.t m.nb 0 a.lo a.hi 0 0
instance : CoeFun Map fun _ => F → F := ⟨Map.ap⟩

/-- 80 <= s <= 128; FB[t s + i] = (X^i)^(2^t); bs = trace-dual basis of the X^i -/
structure GF where
  s : Nat
  sh : UInt64
  low : UInt64
  FB : Array F := #[]
  bs : Array F := #[]
deriving Inhabited
namespace GF
variable (f : GF)
/-- times X -/
@[inline] def mx (a : F) : F := let c := (a.hi >>> (63 - f.sh)) &&& 1
  ⟨a.lo <<< 1 ^^^ (f.low &&& (0 - c)), (a.hi <<< 1 ||| a.lo >>> 63) &&& (0xffffffffffffffff >>> f.sh)⟩
def go : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → F
  | 0, _, _, _, _, l, h => ⟨l, h &&& (0xffffffffffffffff >>> f.sh)⟩
  | n + 1, x, y, u, v, l, h => let m := 0 - (x &&& 1); let b := f.mx ⟨u, v⟩
    go n (x >>> 1 ||| y <<< 63) (y >>> 1) b.lo b.hi (l ^^^ (u &&& m)) (h ^^^ (v &&& m))
/-- a b + c -/
@[inline] def mac (a b c : F) : F := f.go f.s a.lo a.hi b.lo b.hi c.lo c.hi
def mul (a b : F) : F := f.mac a b 0
/-- Σ_(k<n) a[i+k] b[j+k] -/
def dot (a : Array F) (i : Nat) (b : Array F) (j n : Nat) : F := n.fold (fun k _ r => f.mac a[i + k]! b[j + k]! r) 0
def inv (a : F) : F := ((f.s - 1).repeat (fun p : F × F => let t := f.mul p.1 p.1; (t, f.mul p.2 t)) (a, 1)).2
/-- a^(2^t); a negative t is given as s - t % s -/
def frob (a : F) (t : Nat) : F := let o := t % f.s * f.s; f.s.fold (fun i _ r => if a.bit i then r + f.FB[o + i]! else r) 0
def neg (t : Nat) : Nat := (f.s - t % f.s) % f.s
/-- a, a X, .. -/
def tpow (a : F) (n : Nat) : Array F := (n.repeat (fun p : Array F × F => (p.1.push p.2, f.mx p.2)) (.mkEmpty n, a)).1
def pows (a : F) (n : Nat) : Array F := (n.repeat (fun p : Array F × F => (p.1.push p.2, f.mul p.2 a)) (.mkEmpty n, 1)).1
def tabm (w : F) (t : Array F) : Array F := t.map (f.mul w)
def dualOf (w0 : F) : Array F := (f.s.fold (fun j _ (p : Array F × F) => let i := f.s - 1 - j; let a := f.mx p.2
  (p.1.push p.2, if i < 64 && (f.low >>> i.toUInt64) &&& 1 == 1 then a + w0 else a)) (.mkEmpty f.s, w0)).1.reverse
/-- w b*_i -/
def dual (w : F) : Array F := f.dualOf (f.mul w f.bs[f.s - 1]!)
/-- a coin from 128 bits -/
@[inline] def coin (x : F) : F := x.shr f.sh.toNat
def init (s : Nat) : GF := let low := lowOf s; let f : GF := ⟨s, (128 - s).toUInt64, low.toUInt64, #[], #[]⟩
  let FB := (s.repeat (fun p : Array F × Array F => (p.1 ++ p.2, p.2.map fun a => f.mul a a)) (#[], (Array.range s).map F.pow2)).1
  let dp := (if s % 2 = 1 then F.pow2 (s - 1) else 0) + F.ofNat ((low >>> 1) &&& 0x5555555555555555)
  { f with FB, bs := f.dualOf (f.inv dp) }
/-- the test behind the field proofs: sizes, table, Rabin, dual basis -/
def ok : Bool := let s := f.s; let tr := Map.build (.ofFn (n := s) fun c => s.fold (fun t _ y => y + f.FB[t * s + c]!) 0)
  decide (64 < s ∧ s ≤ 128 ∧ f.sh.toNat = 128 - s) && s.all (fun i _ => f.FB[i]! = .pow2 i) &&
  (s * s).all (fun i _ => f.mul f.FB[i]! f.FB[i]! = f.FB[(i + s) % (s * s)]!) &&
  s.all (fun d _ => s % d ≠ 0 || f.mul (f.FB[d * s + 1]! + 2) (f.inv (f.FB[d * s + 1]! + 2)) = 1) &&
  f.dualOf f.bs[s - 1]! = f.bs && s.all fun i _ => let t := f.tpow f.bs[i]! s; s.all fun j _ => tr t[j]! = if i = j then 1 else 0
end GF
/-- Lagrange weights -/
structure Lg where (d iv : Array F) deriving Inhabited
def Lg.init (k : GF) (d : Array F) : Lg := ⟨d, d.mapIdx fun i x => k.inv (d.size.fold (fun j _ r => if i = j then r else k.mul r (x + d[j])) 1)⟩
def Lg.pts (k : GF) (n : Nat) : Lg := Lg.init k ((Array.range n).map F.ofNat)
def Lg.ev (l : Lg) (k : GF) (z : F) : Array F := l.iv.mapIdx fun i y => l.d.size.fold (fun j _ r => if i = j then r else k.mul r (z + l.d[j])) y

abbrev Poly := Array UInt32
structure Sm where
  L : Nat
  s : UInt64
  low : UInt64
  mask : UInt64
  b : UInt32 := 0
deriving Inhabited
namespace Sm
variable (f : Sm)
@[inline] def mx (a : UInt32) : UInt32 := (a <<< 1 ^^^ (f.low.toUInt32 &&& (0 - ((a >>> (f.s.toUInt32 - 1)) &&& 1)))) &&& f.mask.toUInt32
def go : Nat → UInt32 → UInt32 → UInt32 → UInt32
  | 0, _, _, r => r &&& f.mask.toUInt32
  | n + 1, x, b, r => go n (x >>> 1) (f.mx b) (r ^^^ (b &&& (0 - (x &&& 1))))
@[inline] def mac (a b c : UInt32) : UInt32 := f.go f.L a b c
def mul (a b : UInt32) : UInt32 := f.mac a b 0
def inv (a : UInt32) : UInt32 := ((f.L - 1).repeat (fun p : UInt32 × UInt32 => let t := f.mul p.1 p.1; (t, f.mul p.2 t)) (a, 1)).2
def init (L : Nat) : Sm := let low := lowOf L; let f : Sm := ⟨L, L.toUInt64, low.toUInt64, (2 ^ L - 1).toUInt64, 0⟩
  { f with b := f.inv ((if L % 2 = 1 then 2 ^ (L - 1) else 0) ^^^ ((low >>> 1) &&& 0x55555555)).toUInt32 }
/-- w b*_i -/
def dual (w : UInt32) : Poly := let w0 := f.mul w f.b
  (f.L.fold (fun j _ (p : Poly × UInt32) => let a := f.mx p.2
    (p.1.push p.2, if (f.low >>> (f.L - 1 - j).toUInt64) &&& 1 == 1 then a ^^^ w0 else a)) (.mkEmpty f.L, w0)).1.reverse
def ok : Bool := let x := fun d : Nat => d.repeat (fun a => f.mul a a) 2
  decide (2 ≤ f.L ∧ f.L ≤ 32 ∧ f.s.toNat = f.L ∧ f.mask.toNat = 2 ^ f.L - 1) && x f.L = 2 && f.L.all fun d _ => f.L % d ≠ 0 || f.mul (x d ^^^ 2) (f.inv (x d ^^^ 2)) = 1
def dot (a : Poly) (i : Nat) (b : Poly) (j n : Nat) : UInt32 := n.fold (fun k _ r => f.mac a[i + k]! b[j + k]! r) 0
/-- coefficient t of a b -/
def co (a b : Poly) (t : Nat) : UInt32 := let lo := t + 1 - b.size; (min a.size (t + 1) - lo).fold (fun k _ r => f.mac a[lo + k]! b[t - (lo + k)]! r) 0
def pmul (a b : Poly) : Poly := if a.size = 0 ∨ b.size = 0 then #[] else .ofFn (n := a.size + b.size - 1) fun t => f.co a b t
def padd (a b : Poly) : Poly := .ofFn (n := max a.size b.size) fun i => a.getD i 0 ^^^ b.getD i 0
/-- a[o + i] += c b[i], i < n -/
def axpy (c : UInt32) (b : Poly) (a : Poly) (o n : Nat) : Poly := n.fold (fun i _ a => a.set! (o + i) (a[o + i]! ^^^ f.mul c b[i]!)) a
/-- quotient by a monic m -/
def pdiv (a m : Poly) : Poly := let d := m.size - 1; let n := a.size - d
  (n.fold (fun j _ a => let i := n - 1 - j; f.axpy a[i + d]! m a i d) a).extract d
def pev (a : Poly) (x : UInt32) : UInt32 := a.foldr (fun c r => f.mul r x ^^^ c) 0
def pows (x : UInt32) (n : Nat) : Poly := (n.repeat (fun p : Poly × UInt32 => (p.1.push p.2, f.mul p.2 x)) (.mkEmpty n, 1)).1
def pzero (x : Poly) : Poly := x.foldl (fun z a => f.pmul z #[a, 1]) #[1]
def pinterp (x y : Poly) : Poly := let z := f.pzero x
  x.size.fold (fun i _ r => let q := f.pdiv z #[x[i], 1]; f.axpy (f.mul y[i]! (f.inv (f.pev q x[i]))) q r 0 q.size) (.replicate x.size 0)
def shift (p : Poly) (a : UInt32) : Poly := (p.foldr (fun c r => (f.pmul r #[a, 1]).modify 0 (· ^^^ c)) #[0]).extract 0 p.size
end Sm
/-- K over F of degree D, ζ = X, points ζ + j; Bm[a] = basis polynomial a = (j, d) -/
structure Ext where
  (f : Sm) (K : GF) (D k : Nat) (al : F) (ci : Array F) (emb crd : Map) (M0 M M1 : Poly) (iw Ss : Array F) (Bm : Array Poly)
deriving Inhabited
namespace Ext
variable (X : Ext)
@[inline] def unp (c : F) : Poly := .ofFn (n := X.D) fun d => ((c.shr (d * X.f.L)).lo &&& X.f.mask).toUInt32
def coords (a : F) : Poly := X.unp (X.crd a)
@[inline] def e (a : UInt32) : F := X.emb (.of32 a)
def evK (p : Poly) (z : F) : F := p.foldr (fun c r => X.K.mul r z + X.e c) 0
def sumchk (z : Poly) : F := X.K.dot (z.map X.e) 0 X.Ss 0 z.size
def trim (a : Array F) : Array F := a.popWhile (·.isZero)
def kgcd (K : GF) : Nat → Array F → Array F → Array F
  | 0, a, _ => a
  | n + 1, a, c => let a := trim a
    let (a, c) := if a.size < c.size then (c, a) else (a, c)
    if c.size = 0 then a else let m := K.mul a.back! (K.inv c.back!); let o := a.size - c.size
      kgcd K n (a.mapIdx fun i x => if i < o then x else x + K.mul m c[i - o]!) c
/-- a root in K of F's modulus, by splitting with the traces of X, X^2, .. -/
def root (f : Sm) (K : GF) : F := Id.run do
  let mut P : Array F := ((Array.range f.L).map fun i => ⟨(f.low >>> i.toUInt64) &&& 1, 0⟩).push 1; let mut be : F := 1
  for _ in [0:256] do
    if P.size ≤ 2 then break
    be := K.mx be; let mut T : Array F := .replicate f.L 0; let mut b := be; let mut xp : UInt32 := 2
    for _ in [0:K.s] do
      T := T.mapIdx fun c t => if (xp >>> c.toUInt32) &&& 1 == 1 then t + b else t
      b := K.mul b b; xp := f.mul xp xp
    let a := kgcd K 200 T P
    if 1 < a.size ∧ a.size < P.size then P := a
  return K.mul P[0]! (K.inv P[1]!)
/-- images of the X^i under the inverse of the map with images B -/
def gauss (B : Array F) : Array F := Id.run do
  let s := B.size; let mut B := B; let mut I := (Array.range s).map F.pow2
  for c in [0:s] do
    let q := ((List.range' c (s - c)).find? fun q => B[q]!.bit c).getD c
    B := B.swapIfInBounds q c; I := I.swapIfInBounds q c
    for i in [0:s] do if i ≠ c ∧ B[i]!.bit c then B := B.set! i (B[i]! + B[c]!); I := I.set! i (I[i]! + I[c]!)
  return I
def init (L D k : Nat) : Ext := let f := Sm.init L; let K := GF.init (L * D); let nj := k / D; let al := root f K; let p := K.pows al L
  let ci := gauss (.ofFn (n := L * D) fun i => K.mul p[i.1 % L]! (.pow2 (i / L)))
  let X : Ext := { (default : Ext) with f, K, D, k, al, ci, emb := .build p, crd := .build ci }
  let M0 := (X.coords (.pow2 D)).push 1; let M1 := (List.range' 1 (nj - 1)).foldl (fun m j => f.pmul m (f.shift M0 j.toUInt32)) #[1]; let M := f.pmul M1 M0
  let iw := (Array.range nj).map fun j => K.inv (nj.fold (fun i _ w => if i = j then w else K.mul w (X.evK M0 (2 + X.e (i ^^^ j).toUInt32))) 1)
  let Ss := nj.fold (fun j _ S => S.zipWith (· + ·) (K.pows (2 + X.e j.toUInt32) (2 * k))) (.replicate (2 * k) 0)
  { X with M0, M, M1, iw, Ss, Bm := .ofFn (n := k) fun a => let j := (a.1 / D).toUInt32
      f.pmul (f.pdiv M (f.shift M0 j)) (f.shift (X.coords (K.mul iw[a.1 / D]! (.pow2 (a % D)))) j) }
@[inline] def zt (j : Nat) : F := 2 + X.e j.toUInt32
/-- the test behind the extension proofs: fields, root, coordinates, basis polynomials -/
def ok : Bool := X.f.ok && X.K.ok && decide (X.K.s = X.f.L * X.D ∧ X.ci.size = X.K.s ∧ X.emb = .build (X.K.pows X.al X.f.L) ∧ X.crd = .build X.ci ∧
    X.e X.f.low.toUInt32 = (X.K.pows X.al (X.f.L + 1))[X.f.L]!) && X.K.s.all (fun c _ => X.evK (X.unp X.ci[c]!) 2 = .pow2 c) &&
  X.k.all fun a _ => X.Bm[a]!.size ≤ X.k && (X.k / X.D).all fun j _ => X.evK X.Bm[a]! (X.zt j) = if a / X.D = j then .pow2 (a % X.D) else 0
/-- element b of an array of coordinates -/
def el (a : Poly) (b : Nat) : F := X.evK (.ofFn (n := X.D) fun d => a[b * X.D + d]!) 2
def flat (a : Array F) : Poly := let c := a.map X.coords; .ofFn (n := a.size * X.D) fun i => c[i.1 / X.D]![i.1 % X.D]!
/-- U ↦ value at ze of the polynomial that is U at point j and 0 at the others -/
def zmap (ze : F) (j : Nat) : Map := let b := Array.ofFn (n := X.D) fun d => X.evK X.Bm[j * X.D + d]! ze
  .build (.ofFn (n := X.K.s) fun a => X.K.dot ((X.coords (.pow2 a)).map X.e) 0 b 0 X.D)
def deg (z : F) : Bool := X.D.all fun d _ => d = 0 || X.K.mul (X.K.frob z (d * X.f.L)) 1 ≠ z
end Ext
/-- parallel map over 0..n-1 in c chunks -/
def pmap {α} (n : Nat) (g : Nat → α) (c : Nat := 8) : Array α := let h := (n + c - 1) / c
  ((Array.range c).map fun i => Task.spawn fun _ => (Array.range' (i * h) (min h (n - i * h))).map g).flatMap (·.get)
end TerminalVerifier
