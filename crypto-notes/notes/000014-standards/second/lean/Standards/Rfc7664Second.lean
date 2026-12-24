import Standards.Rfc9382Second

/-!
# RFC 7664, Dragonfly Key Exchange (November 2015), second text

Both kinds of group are written additively: `scalar-op(x, Y)` is `x • Y`, `element-op(X, Y)` is `X + Y` and
`inverse(X)` is `-X`. An element is sent as the list of its coordinates. Loops are searches for the first value that
is accepted, and a peer is a process, as in the second text of RFC 9382.
-/
namespace Standards.Rfc7664Second
open Rfc9382Second (Process Affine firstValue)
open Rfc9382Second.Process

/-! ## 1 Introduction -/

/-- 1.2.1: `len` of a number, `lsb`, `lgr`, `min` and `max`. -/
def len (p : Nat) : Nat := p.log2 + 1

def lsb (a : Bits) : Nat := natOfBitsMsb a % 2

def lgr {p : Nat} [NeZero p] (a : GF p) : Int := if a = 0 then 0 else if a ^ (p / 2) = 1 then 1 else -1

def min (a b : Bits) : Bits := if a < b then a else if b < a then b else [0]
def max (a b : Bits) : Bits := if a < b then b else if b < a then a else [0]

/-! ## 2 Discrete logarithm cryptography -/

/-- 2: what the exchange takes from a group. `valid` gives the element with these coordinates if they are valid, and
`peck` the element that a seed and a bit lead to, if any (3.2). -/
structure Group (G : Type) where
  (p q : Nat)
  coordinates : G → List Nat
  valid : List Nat → Option G
  peck : (seed bit : Nat) → Option G

variable {p : Nat} [NeZero p]

/-- 2.1: the right side of the equation. -/
def cubic (E : Curve (.prime p)) (x : GF p) : GF p := x ^ 3 + E.a * x + E.b

/-- 2.1. -/
def ecc (D : Domain (.prime p)) (_h : D.h = 1 := by bound) : Group (Affine D.toCurve) where
  p := p
  q := D.n
  coordinates
    | none => []
    | some (x, y) => [x.val, y.val]
  valid
    | [x, y] =>
      if (0 < x ∧ x < p) ∧ (0 < y ∧ y < p) ∧ GF.ofNat p y ^ 2 = cubic D.toCurve (.ofNat p x) then
        some (some (.ofNat p x, .ofNat p y))
      else none
    | _ => none
  peck seed bit := do
    let x := GF.ofNat p seed
    guard (lgr (cubic D.toCurve x) = 1)
    let root ← Sp800186.sqrt (cubic D.toCurve x)
    let y ← [root, -root].find? (·.val % 2 = bit)
    return some (x, y)

/-- 2.2: residues under multiplication. -/
def Residue (p : Nat) := GF p

instance : Add (Residue p) := ⟨fun X Y : GF p => (X * Y : GF p)⟩
instance : Neg (Residue p) := ⟨fun X : GF p => (X⁻¹ : GF p)⟩
instance : SMul Nat (Residue p) := ⟨fun x (Y : GF p) => (Y ^ x : GF p)⟩

/-- 2.2. -/
def ffc (p q : Nat) [NeZero p] [NeZero q] : Group (Residue p) where
  p := p
  q := q
  coordinates X := [GF.val X]
  valid
    | [X] => if (1 < X ∧ X + 1 < p) ∧ GF.ofNat p X ^ q = 1 then some (GF.ofNat p X) else none
    | _ => none
  peck seed _ := (some (GF.ofNat p seed ^ ((p - 1) / q))).filter (1 < ·.val)

/-! ## 3 The Dragonfly key exchange -/

variable {G : Type} (D : Group G)

/-- 3.1: `F`, the first coordinate. -/
def Group.F (X : G) : Option Nat := (D.coordinates X).head?

def string (s : String) : Bits := bitsOfBytesMsb (Rfc8032.ascii s)

/-- 3.1: the functions, the labels, and the strings that stand for scalars, elements and the shared secret. -/
structure Profile (x : Nat) where
  H : Bits → Vector Bool x
  KDF : (n : Nat) → (k label : Bits) → Vector Bool n
  scalar : Nat → Bits
  element : List Nat → Bits
  secret : Nat → Bits
  hunting : Bits := string "Dragonfly Hunting And Pecking"
  derivation : Bits := string "Dragonfly Key Derivation"

variable {x : Nat} (P : Profile x)

/-- 3.2. -/
def base (Alice Bob password : Bits) (counter : BitVec 8) : Vector Bool x :=
  P.H (max Alice Bob ++ min Alice Bob ++ password ++ bitsMsb counter)

def seed (base : Bits) : Nat := natOfBitsMsb (P.KDF (len D.p + 64) base P.hunting) % (D.p - 1) + 1

/-- 3.2: the element of the first counter that gives one. -/
def PE (Alice Bob password : Bits) : Option G :=
  (List.range' 1 255).findSome? fun counter =>
    let base := base P Alice Bob password (.ofNat 8 counter)
    D.peck (seed D P base) (lsb base)

/-- 3.2.1: `qr` for the symbol `1` and `qnr` for `-1`, where `random i` is call `i` of `random()`. -/
def withSymbol (p : Nat) [NeZero p] (symbol : Int) (random : Nat → Nat) : IfEnds (GF p) :=
  firstValue fun i => (some (GF.ofNat p (random i))).filter (lgr · = symbol)

/-- 3.2.1. -/
def is_quadratic_residue (qr qnr val : GF p) (random : Nat) : Bool :=
  let r := random % (p - 1) + 1
  let (factor, symbol) := if r % 2 = 1 then (qr, 1) else (qnr, -1)
  lgr (val * GF.ofNat p r ^ 2 * factor) = symbol

/-- 3.3: the two random numbers, and the first pair that is kept. -/
structure Draw (q : Nat) where
  («private» mask : Nat)
  range : (1 < «private» ∧ «private» < q) ∧ (1 < mask ∧ mask < q)

def Draw.scalar {q : Nat} (d : Draw q) : Nat := (d.private + d.mask) % q

abbrev Kept (q : Nat) := {d : Draw q // 2 ≤ d.scalar}

def keep {q : Nat} (draws : Nat → Draw q) : IfEnds (Kept q) :=
  firstValue fun i => if h : _ then some ⟨draws i, h⟩ else none

/-- 3.3: the messages of the two exchanges, and why authentication fails. -/
structure Commit where
  scalar : Nat
  Element : List Nat
  deriving DecidableEq

inductive Message
  | commit (c : Commit)
  | confirm (c : Bits)
  deriving DecidableEq

inductive Failure
  | unexpected | reflection | scalar | element | identity | confirmation
  deriving DecidableEq

variable [Add G] [Neg G] [SMul Nat G]

/-- 3.3: the scalar and the Element. -/
def commit (PE : G) (d : Kept D.q) : Commit := ⟨d.val.scalar, D.coordinates (-(d.val.mask • PE))⟩

/-- 3.3: `ss`, after the checks. -/
def ss (PE : G) (d : Kept D.q) (peer : Commit) : Except Failure Nat :=
  if peer = commit D PE d then throw .reflection
  else if ¬(1 < peer.scalar ∧ peer.scalar < D.q) then throw .scalar
  else match D.valid peer.Element with
    | none => throw .element
    | some X => (D.F (d.val.private • (X + peer.scalar • PE))).elim (throw .identity) pure

/-- 3.3: `kck` and `mk`. -/
def subkeys (ss : Nat) : Vector Bool (len D.p) × Vector Bool (len D.p) :=
  let K := P.KDF (len D.p * 2) (P.secret ss) P.derivation
  (.ofFn fun i => K[i.val], .ofFn fun i => K[len D.p + i.val])

/-- 3.4. -/
def confirm (kck : Bits) (sender recipient : Commit) (id : Bits) : Vector Bool x :=
  P.H (kck ++ P.scalar sender.scalar ++ P.scalar recipient.scalar ++
    P.element sender.Element ++ P.element recipient.Element ++ id)

/-- 3: a peer with the identity `own`, which exports `mk`. -/
def peer (own other : Bits) (PE : G) (d : Kept D.q) : Process Message Failure (Vector Bool (len D.p)) := do
  let sent := commit D PE d
  send (.commit sent)
  let .commit received ← expect | abort .unexpected
  match ss D PE d received with
  | .error e => abort e
  | .ok ss =>
    let (kck, mk) := subkeys D P ss
    send (.confirm (confirm P kck sent received own))
    require ((← expect) = .confirm (confirm P kck received sent other)) .confirmation
    return mk

end Standards.Rfc7664Second
