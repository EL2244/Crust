/-!
# The Legendre symbol from divsteps, on words

The model of `code/c/symbol.c` with the step in C, one run at a time, in the same names: `uint64_t` is `BitVec 64`,
`unsigned __int128` is `BitVec 128`, and an array of limbs is the list of the limbs in use.
-/
namespace Symbol

abbrev Word := BitVec 64
abbrev Wide := BitVec 128

def sar (x : Word) (k : Nat) : Word := x.sshiftRight k
def smul (x y : Word) : Wide := x.signExtend 128 * y.signExtend 128
/-- `(u128)x * y` -/
def umul (x y : Word) : Wide := x.setWidth 128 * y.setWidth 128
/-- `(uint64_t)x` -/
def low (x : Wide) : Word := x.setWidth 64

structure Regs where
  a : Word
  g : Word
  c : Word
  s : Word
  t : Word
  deriving DecidableEq

def step (w : Regs) : Regs :=
  let z := sar w.c 63
  let odd := -(w.g &&& 1)
  let keep := z ||| ((w.g &&& 1) - 1)
  let h := sar w.g 1
  let a := h ^^^ ((w.a ^^^ h) &&& keep)
  { g := h - ((w.a ^^^ z) &&& odd)
    c := -(w.c ^^^ keep)
    t := w.t ^^^ w.a
    s := w.s ^^^ (w.a ||| a)
    a := a }

structure Matrix where
  u : Word
  v : Word
  q : Word
  r : Word

def LOW31 : Word := (1 <<< 31) - 1
def LOW60 : Word := (1 <<< 60) - 1

structure Divisor where
  inv : Word
  ratio : Word

def begin (w : Regs) (f g : Word) : Regs × Divisor :=
  let f := f &&& LOW31
  let g := g &&& LOW31
  let inv := Nat.repeat (fun inv => inv * (2 - f * inv)) 3 ((3 * f) ^^^ 2)
  ({ w with a := f >>> 1, g := g + (1 <<< 62) }, ⟨inv, g * inv⟩)

def «end» (w : Regs) (d : Divisor) : Matrix :=
  let v := sar (w.a + (1 <<< 30)) 31
  let r := sar (w.g + (1 <<< 31)) 32
  { v := v
    r := r
    u := sar (((2 * w.a + 1) * (d.inv <<< 30) - v * d.ratio) <<< 32) 32
    q := sar ((w.g * (d.inv <<< 30) - r * d.ratio) <<< 32) 32 }

def turn (a b c : Word) : Word := (b ^^^ c) &&& (b ^^^ a)

def VEIL : Word := 0x5555555555555555
def GET (limb : Word) : Word := VEIL ^^^ limb
def PUT (x : Word) : Word := x ^^^ VEIL

structure Field where
  words : Nat
  bits : Nat
  limbs : Nat
  passes : Nat
  inv : Word
  p : List Word

def P384 : Field := ⟨6, 384, 7, 15, 0x100000001,
  [0xffffffff, 0xffffff000000000, 0xffffffffffffeff, LOW60, LOW60, LOW60, 0xffffff]⟩
def P521 : Field := ⟨9, 521, 9, 20, 1,
  [LOW60, LOW60, LOW60, LOW60, LOW60, LOW60, LOW60, LOW60, 0x1ffffffffff]⟩

/-- The loop of `update` from limb 1 on, and the line after it. -/
def updateLoop (m : Matrix) (j k : Word) (x y : Wide) :
    List Word → List Word → List Word → List Word × List Word
  | ai :: a, bi :: b, p =>
    let x := x.sshiftRight 60 + smul m.u (GET ai) + smul m.v (GET bi) + umul j (p.headD 0)
    let y := y.sshiftRight 60 + smul m.q (GET ai) + smul m.r (GET bi) + umul k (p.headD 0)
    let rest := updateLoop m j k x y a b p.tail
    (PUT (low x &&& LOW60) :: rest.1, PUT (low y &&& LOW60) :: rest.2)
  | _, _, _ => ([PUT (low (x >>> 60))], [PUT (low (y >>> 60))])

def update (a b : List Word) (m : Matrix) (F : Option Field) : List Word × List Word :=
  let a0 := GET (a.headD 0)
  let b0 := GET (b.headD 0)
  let x := smul m.u a0 + smul m.v b0
  let y := smul m.q a0 + smul m.r b0
  match F with
  | none => updateLoop m 0 0 x y a.tail b.tail []
  | some F =>
    let j := low x * F.inv &&& LOW60
    let k := low y * F.inv &&& LOW60
    updateLoop m j k (x + umul j (F.p.headD 0)) (y + umul k (F.p.headD 0)) a.tail b.tail F.p.tail

structure Run where
  w : Regs
  turns : Word
  f : List Word
  g : List Word
  d : List Word
  e : List Word

def start (x : List Word) (F : Field) : Run :=
  { w := ⟨0, 0, 0, 0, 0⟩
    turns := 0
    f := F.p.map PUT
    g := (List.range F.limbs).map fun i =>
      let j := 60 * i / 64
      let k := 60 * i % 64
      let high := if j + 1 < F.words then x.getD (j + 1) 0 <<< 1 <<< (63 - k) else 0
      PUT ((x.getD j 0 >>> k ||| high) &&& LOW60)
    d := []
    e := [] }

/-- The last limb goes into the one below it. -/
def shorten : List Word → List Word
  | [x, y] => [PUT (GET x + (GET y <<< 60))]
  | x :: l => x :: shorten l
  | [] => []

/-- The body of the loop of `passes` for one run; `n` is the length of `z.f`. -/
def pass (invert : Bool) (F : Field) (z : Run) (pass : Nat) : Run :=
  let n := z.f.length
  let f := GET (z.f.getD 0 0) + (GET (z.f.getD 1 0) <<< 60)
  let g := GET (z.g.getD 0 0) + (GET (z.g.getD 1 0) <<< 60)
  let (w, d) := begin z.w f g
  let w := Nat.repeat step 30 w
  let a := «end» w d
  let (w, d) := begin w ((a.u * f + a.v * g) >>> 30) ((a.q * f + a.r * g) >>> 30)
  let w := Nat.repeat step 30 w
  let b := «end» w d
  let c : Matrix := ⟨b.u * a.u + b.v * a.q, b.u * a.v + b.v * a.r,
                     b.q * a.u + b.r * a.q, b.q * a.v + b.r * a.r⟩
  let before := GET (z.f.getLastD 0)
  let (f, g) := update z.f z.g c none
  let (d, e) := if invert then update z.d z.e c (some F) else (z.d, z.e)
  let turns := z.turns ^^^ (turn a.v c.v b.v ^^^ turn before (GET (f.getLastD 0)) c.v)
  if n > 2 ∧ 129 * F.bits + 19 ≤ 56 * 60 * pass + 73 * 60 * (n - 1) then
    ⟨w, turns, shorten f, shorten g, d, e⟩
  else ⟨w, turns, f, g, d, e⟩

def passes (z : Run) (invert : Bool) (F : Field) : Run :=
  (List.range' 1 F.passes).foldl (pass invert F) z

def symbol (z : Run) : Word :=
  let sum := z.w.s ^^^ z.w.t >>> 1 ^^^ (z.w.s ^^^ z.w.t ^^^ z.turns) >>> 63
  (sum &&& 1) - 1

def isSquare (x : List Word) (F : Field) : Word := symbol (passes (start x F) false F)

/-- The two runs share nothing but the pass number and the number of limbs. -/
def isSquare2 (x y : List Word) (F : Field) : Word × Word := (isSquare x F, isSquare y F)

/-- The loop `e = d - p`: the limbs of `e` and the last borrow. -/
def subtract (borrow : Word) : List Word → List Word → List Word × Word
  | di :: d, pi :: p =>
    let t := GET di - pi + borrow
    let rest := subtract (sar t 63) d p
    (PUT (t &&& LOW60) :: rest.1, rest.2)
  | _, _ => ([], borrow)

/-- From the run after its passes to the words of the inverse. -/
def finish (z : Run) (F : Field) : List Word :=
  let last : Matrix := ⟨(1 - (GET (z.f.headD 0) &&& 2)) <<< 54, 1 <<< 59, 0, 0⟩
  let d := (update z.d (F.p.map PUT) last (some F)).1
  let (e, borrow) := subtract 0 d F.p
  let d := List.zipWith (fun di ei => ((di ^^^ ei) &&& borrow) ^^^ ei) d e
  (List.range F.words).map fun i =>
    let j := 64 * i / 60
    let k := 64 * i % 60
    let high := if j + 1 < F.limbs then GET (d.getD (j + 1) 0) <<< (60 - k) else 0
    GET (d.getD j 0) >>> k ||| high

/-- The symbol and the inverse. -/
def invertIsSquare (x : List Word) (F : Field) : Word × List Word :=
  let z := { start x F with
    d := (List.range F.limbs).map fun _ => PUT 0
    e := (List.range F.limbs).map fun i => PUT (if i = 0 then 64 else 0) }
  let z := passes z true F
  (symbol z, finish z F)

/-- The number that little-endian words stand for. -/
def value : List Word → Nat
  | [] => 0
  | x :: l => x.toNat + 2 ^ 64 * value l

end Symbol
