/-!
# Two-party communication protocols

Yao's model. Alice holds `x : X`, Bob holds `y : Y`, and only the bits that they exchange are counted. A public-coin
protocol is a distribution on these protocols. For private coins, make each party's coins part of its input.
-/
namespace Communication
variable {X Y Z : Type}

/-- A deterministic protocol is a binary tree. At an inner node one party sends a bit that depends on its own input, and
both go to the child that the bit names. The output is written on the leaf, so both know it. -/
inductive Protocol (X Y Z : Type)
  | output (z : Z)
  | alice (bit : X → Bool) (next : Bool → Protocol X Y Z)
  | bob (bit : Y → Bool) (next : Bool → Protocol X Y Z)

namespace Protocol

def run : Protocol X Y Z → X → Y → Z
  | output z, _, _ => z
  | alice bit next, x, y => (next (bit x)).run x y
  | bob bit next, x, y => (next (bit y)).run x y

/-- The bits sent, in order. -/
def transcript : Protocol X Y Z → X → Y → List Bool
  | output _, _, _ => []
  | alice bit next, x, y => bit x :: (next (bit x)).transcript x y
  | bob bit next, x, y => bit y :: (next (bit y)).transcript x y

/-- The height of the tree, which bounds the number of bits sent. -/
def cost : Protocol X Y Z → Nat
  | output _ => 0
  | alice _ next | bob _ next => max (next false).cost (next true).cost + 1

def leaves : Protocol X Y Z → Nat
  | output _ => 1
  | alice _ next | bob _ next => (next false).leaves + (next true).leaves

def Computes (P : Protocol X Y Z) (f : X → Y → Z) : Prop := ∀ x y, P.run x y = f x y

/-- On every input, the output is an answer that the relation allows. -/
def Solves (P : Protocol X Y Z) (R : X → Y → Z → Prop) : Prop := ∀ x y, R x y (P.run x y)

end Protocol

/-- The Karchmer–Wigderson game of `f`: given `x` with `f x = 1` and `y` with `f y = 0`, find a position where they differ. -/
def KarchmerWigderson {V : Type} (f : (V → Bool) → Bool) (x y : V → Bool) (v : V) : Prop :=
  f x = true → f y = false → x v ≠ y v

/-- In the monotone game, the position must hold 1 in `x` and 0 in `y`. -/
def MonotoneKarchmerWigderson {V : Type} (f : (V → Bool) → Bool) (x y : V → Bool) (v : V) : Prop :=
  f x = true → f y = false → x v = true ∧ y v = false

end Communication
