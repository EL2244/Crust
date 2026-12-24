import Run.Value
import Standards.Domain

/-! A field is written `p` or `b m r`, where `b` is the empty string of bits and `r` the reduction polynomial without
its leading term. The point at infinity is written `fail`. -/
namespace Run.Domain
open Standards

/-- Reads arguments from the left. -/
abbrev Reader := StateT (List Value) Option

def value : Reader Value := fun | v :: rest => some (v, rest) | [] => none
def nat : Reader Nat := do
    let .int (.ofNat n) ← value | failure
    pure n
def bytes : Reader Bytes := do
    let .bytes x ← value | failure
    pure x
def bits : Reader Bits := do
    let .bits x ← value | failure
    pure x
def flag : Reader Bool := (· = 1) <$> nat

def field : Reader Fq := do
  match ← value with
  | .int (.ofNat (p + 1)) => pure (.prime (p + 1))
  | .bits [] =>
    let (m, r) := (← nat, ← nat)
    if h : m % 2 = 1 then pure (.binary m (.ofNat m r) h) else failure
  | _ => failure

def elem (K : Fq) : Reader K := do K.ofNat? (← nat)

/-- A pair of numbers, or `fail`. -/
def pair : Reader (Option (Nat × Nat)) := do
  match ← value with
  | .int (.ofNat x) => pure (some (x, ← nat))
  | .fail => pure none
  | _ => failure

def point (K : Fq) : Reader (Point K) := do (← pair).mapM fun (x, y) => do pure (← K.ofNat? x, ← K.ofNat? y)
def curve (K : Fq) : Reader (Curve K) := do pure ⟨← elem K, ← elem K⟩

/-- The field, `a`, `b`, `G`, `n` and `h`. -/
def domain : Reader (Σ K, Domain K) := do
  let K ← field
  let (E, x, y) := (← curve K, ← elem K, ← elem K)
  let (n + 1) ← nat | failure
  pure ⟨K, { E with G := (x, y), n := n + 1, h := ← nat }⟩

/-- An operation that reads all its arguments. -/
def op (name : String) (f : Reader (List Value)) : Op :=
  (name, fun args => do
    let (r, []) ← f args | none
    r)

variable {K : Fq}
def showElem (x : K) : Value := .int (Fq.val x)
def showPair (P : Option (Nat × Nat)) : List Value := P.elim [.fail] fun (x, y) => [.int x, .int y]
def showPoint (P : Point K) : List Value := showPair P.val
def truth (b : Bool) : Value := .int b.toNat

def ops : List Op := [
  op "fq" do
    let K ← field
    pure [.int K.q, (K.ofNat? (← nat)).elim .fail showElem, showElem (0 : K)],
  op "fq-elements" do pure ((← field).elements.map showElem),
  op "add" do
    let K ← field
    let (E, P, Q, k) := (← curve K, ← point K, ← point K, ← nat)
    pure ([E.add P Q, E.add P P, E.sub P Q, E.sub P P, Curve.neg P, E.mul k P].flatMap showPoint),
  op "binary-mul" do
    let Fq.binary m r odd ← field | failure
    let (E, P, k) := (← curve (.binary m r odd), ← point (.binary m r odd), ← nat)
    pure (showPoint (K := .binary m r odd) (E.binaryWeierstrass.mul k P)),
  op "on-curve" do
    let K ← field
    pure [truth (decide ((← curve K).OnCurve (← point K)))],
  op "card" do
    let K ← field
    pure [.int (← curve K).card]]

end Run.Domain
