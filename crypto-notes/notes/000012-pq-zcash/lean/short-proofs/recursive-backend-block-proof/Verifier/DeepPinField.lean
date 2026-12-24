import Verifier.BinaryFieldArithmetic
/-! The deep field: K0 = F[Y]/(Y^t + Σ Y^tap) (plain), or F[X]/M with M the minimal polynomial of ξ (power basis). -/
namespace TerminalVerifier
/-- reduction mod Y^t + Σ Y^tap (taps hold 0) -/
@[specialize] def rdT {α} [Inhabited α] (ad : α → α → α) (tp : Array Nat) (t : Nat) (c : Array α) : Array α :=
  ((c.size - t).fold (fun j _ c => let s := c.size - 1 - j; let v := c[s]!; tp.foldl (fun c x => c.modify (s - t + x) (ad · v)) c) c).extract 0 t
/-- s[a] = top coefficient of g Y^a -/
@[specialize] def tops {α} [Inhabited α] (ad : α → α → α) (tp : Array Nat) (t : Nat) (g : Array α) : Array α :=
  t.fold (fun a _ s => s.push (tp.foldl (fun y x => if t ≤ a + x then ad y s[a + x - t]! else y) g[t - 1 - a]!)) (.mkEmpty t)
section
variable (f : Sm) (tp : Array Nat) (t : Nat)
def binv (b : Poly) : Option Poly := Id.run do
  let mut a : Poly := tp.foldl (·.set! · 1) ((Array.replicate t 0).push 1); let mut b := b
  let mut u : Poly := .replicate (t + 1) 0; let mut w := u.set! 0 1
  for _ in [0:t + 1] do
    b := b.popWhile (· == 0)
    if b.size = 0 then return none
    let il := f.inv b.back!
    if b.size = 1 then return some ((w.extract 0 t).map (f.mul il))
    let dw := t + 2 - a.size
    for _ in [0:a.size + 1 - b.size] do
      let c := f.mul a.back! il; let o := a.size - b.size
      a := f.axpy c b a.pop o (b.size - 1); u := f.axpy c w u o dw
    (a, b, u, w) := (b, a, w, u)
  return none
/-- a b mod Y^t + Σ_(tb i) Y^i, by Horner's rule -/
def bmul (tb : Array Bool) (a b : Poly) : Poly := a.foldr (fun c r => .ofFn (n := t) fun i =>
  f.mac c b[i.1]! ((if i.1 = 0 then 0 else r[i.1 - 1]!) ^^^ if tb[i.1]! then r[t - 1]! else 0)) (.replicate t 0)
/-- y + Σ w_j rows_j -/
def comb (w : Poly) (rows : Nat → Poly) (r : Nat) (y : Poly) : Poly := .ofFn (n := t) fun a => r.fold (fun j _ s => f.mac w[j]! (rows j)[a.1]! s) y[a.1]!
def tapN : Nat := tp.foldl (· ^^^ 2 ^ ·) 0
/-- u / (ξ + x), tested -/
def q0 (xi u : Poly) (x : UInt32) : Poly × Bool := let a := Array.ofFn (n := t) fun i => if i.1 = 0 then xi[0]! ^^^ x else xi[i.1]!
  let tb := Array.ofFn (n := t) fun i => (tapN tp).testBit i; let io := (binv f tp t a).getD #[]
  (bmul f t tb u io, bmul f t tb a io = .ofFn (n := t) fun i => if i.1 = 0 then 1 else 0)
/-- power basis: N/M = Σ γ_s X^(-s-1); w_0 = N(x)/M(x), w_(a+1) = x w_a + γ_a -/
def wkPow (M pos ga : Poly) : Array Poly := let r := (ga.extract 0 t).reverse; let N := pmap t fun j => f.co r M (t + j)
  pos.map fun x => (t.fold (fun a _ (p : Poly × UInt32) => (p.1.push p.2, f.mul p.2 x ^^^ ga[a]!)) (.mkEmpty t, f.mul (f.pev N x) (f.inv (f.pev M x)))).1
end
/-- u / (θ + x) in K[θ]/(θ^k2 + ze), on coordinates, tested -/
def q1 (X : Ext) (k2 : Nat) (ze : F) (u : Poly) (x : UInt32) : Poly × Bool := let K := X.K; let e := X.e x; let U := Array.ofFn (n := k2) (X.el u ·); let p := K.pows e (k2 + 1)
  let Q := X.flat (k2.fold (fun i _ (s : Array F × F) => (s.1.push s.2, K.mac e s.2 U[k2 - 1 - i]!)) (#[], K.mul (K.dot U 0 p 0 k2) (K.inv (p[k2]! + ze)))).1.reverse
  (Q, k2.all fun b _ => K.mac e (X.el Q b) (if b = 0 then K.mul ze (X.el Q (k2 - 1)) else X.el Q (b - 1)) = X.el u b)
/-! Rabin's test over GF(2^L) for Y^t + m, on numbers -/
def ngo (t m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, r => r
  | n + 1, a, b, r => ngo t m n (a / 2) ((2 * b ^^^ if b.testBit (t - 1) then m else 0) % 2 ^ t) (if a.testBit 0 then r ^^^ b else r)
def ninv : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, u, _ => u
  | n + 1, a, b, u, v => if a ≤ 1 then u else if a.log2 < b.log2 then ninv n b a v u else let j := a.log2 - b.log2; ninv n (a ^^^ b <<< j) b (u ^^^ v <<< j) v
def irrL (L t m : Nat) : Bool := let x := ((t + 1).repeat (fun p : Array Nat × Nat => (p.1.push p.2, ngo t m t p.2 p.2 0)) (.mkEmpty 0, 2)).1
  1 < t && x[t]! = 2 && t.all fun d _ => t % d ≠ 0 || let u := x[L * d % t]! ^^^ 2; ngo t m t u (ninv (4 * t) u (2 ^ t + m) 1 0) 0 = 1
def kmulP (K : GF) (a b : Array F) : Array F := let r := b.reverse
  pmap (a.size + b.size - 1) (c := 32) fun s => let lo := s + 1 - b.size; K.dot a lo r (b.size - 1 - s) (min a.size (s + 1) - lo)
/-- norm to F[X] of the minimal polynomial over K of ξ in K[Y]/(Y^t + ..): Berlekamp-Massey on the top coefficients of ξ^i -/
def minP (X : Ext) (tp : Array Nat) (xi : Array F) : Option Poly := Id.run do
  let K := X.K; let t := xi.size; let m := (2 * t).sqrt + 1; let ml := fun a b => rdT (· + ·) tp t (kmulP K a b)
  let mut b : Array (Array F) := #[(Array.replicate t 0).set! 0 1]
  for _ in [0:m] do b := b.push (ml b.back! xi)
  let mut G := b[0]!; let mut p : Array F := #[]
  for _ in [0:2 * t / m + 1] do
    let s := tops (· + ·) tp t G; p := p ++ pmap m fun i => K.dot s 0 b[i]! 0 t; G := ml G b[m]!
  let N := 2 * t; let r := (p.extract 0 N).reverse
  let mut C : Array F := (Array.replicate (N + 1) 0).set! 0 1; let mut B := C; let mut l := 0; let mut u := 1; let mut y : F := 1
  for n in [0:N] do
    let d := K.dot C 0 r (N - 1 - n) (l + 1)
    if d.isZero then u := u + 1 else
      let c := K.mul d y; let T := C; let l' := if 2 * l ≤ n then n + 1 - l else l
      C := (l' + 1 - u).fold (fun i _ C => C.set! (u + i) (C[u + i]! + K.mul c B[i]!)) C
      if 2 * l ≤ n then B := T; y := K.inv d; u := 1 else u := u + 1
      l := l'
  if l ≠ t then return none
  let M := (C.extract 0 (t + 1)).reverse
  let P := (List.range' 1 (X.D - 1)).foldl (fun P j => let o := j * X.f.L * K.s; kmulP K P (M.map (Map.build (K.FB.extract o (o + K.s))))) M
  return some (P.map fun x => (X.crd x).lo.toUInt32)
/-- rows 64 g .. 64 g + 63 of φ from the squeezes u G + g: byte planes of 7 coefficients, or (L ≤ 20) of 8 with two top nibbles a plane -/
def phiRows (f : Sm) (t G g : Nat) (sq : Nat → ByteArray) : Array Poly := let nb := f.L < 21; let cs := if nb then 8 else 7
  let bl := (Array.range ((t + cs - 1) / cs)).map fun u => sq (u * G + g)
  (Array.range 64).map fun i => .ofFn (n := t) fun s => let j := s.1 % cs; let a := bl[s.1 / cs]!; let y := if nb then j / 2 * 5 + j % 2 * 2 else 3 * j
    let h := if nb then a[64 * (j / 2 * 5 + 4) + i]! >>> (j % 2 * 4).toUInt8 else a[64 * (y + 2) + i]!
    (a[64 * y + i]!.toUInt32 ||| a[64 * (y + 1) + i]!.toUInt32 <<< 8 ||| h.toUInt32 <<< 16) &&& f.mask.toUInt32
end TerminalVerifier
