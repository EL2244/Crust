import Bisection.Certificate.Kernel

/-! # Many numbers in one

The kernel takes microseconds for each step, but one step can multiply numbers of thousands of digits. So a row of a
table is written as one number, whose digits in the base `2 ^ 84` are its entries. Adding two such numbers adds the
rows, and multiplying them convolves the rows, as long as no digit overflows.

A digit `d` stands for `d / 2 ^ 40`. An entry is at most `δ / √(2π) < 1 / 64`, so between operations all digits are
below `2 ^ 34`, and 128 convolutions of 352 products fit into 84 bits. -/

namespace Bisection.Certificate

/-- The digit `j` of `n` in the base `2 ^ 84`. -/
def digit (n j : Nat) : Nat := n >>> (84 * j) % 2 ^ 84

/-- Numbers of at most `width` digits, side by side. -/
def join {α : Type} (width : Nat) (l : List α) (f : α → Nat) : Nat :=
  fold (fun a rest => (f a).add (rest.shiftLeft (84 * width))) 0 l

/-- The number with the digits `f 0, …, f (width - 1)`, repeated `blocks` times. -/
def pattern (width blocks : Nat) (f : Nat → Nat) : Nat :=
  join width (List.range blocks) fun _ => join 1 (List.range width) f

/-- The mask that keeps 34 bits of each digit. -/
def entryMask (width blocks : Nat) : Nat := pattern width blocks fun _ => 2 ^ 34 - 1

/-- Divides each digit by `2 ^ 40`, rounding down, as is due after a multiplication. Only the bits of the mask are
kept. -/
def roundDown (mask n : Nat) : Nat := (n.shiftRight 40).land mask

/-- The bits of `a` where the mask has a one, and those of `b` elsewhere. -/
def select (mask a b : Nat) : Nat := b.xor ((a.xor b).land mask)

/-- Subtracts digit by digit, and puts 0 in place of a negative difference. In `guards` every digit is `2 ^ 83`, and
the digits of `a` and `b` must be smaller. -/
def monus (guards a b : Nat) : Nat :=
  let difference := (a.add guards).sub b
  let signs := difference.land guards
  difference.land (signs.sub (signs.shiftRight 83))

/-- The sum of the rows `n - 1`, `n - 2`, … with the given weights. -/
def Rows.weighted (t : Rows) (weights : List Nat) : (n : Nat) → Nat :=
  fold (fun w rest n => Nat.casesOn n 0 fun i => (w.mul (t.row i)).add (rest i)) (fun _ => 0) weights

/-! ## Moving the entries of a table

Several tables of the same width lie side by side, as blocks, and are moved together. -/

variable (width blocks : Nat)

/-- Moves the column `c` up by `c % 2 ^ k` rows, one bit of `c` at a time. -/
def Rows.skewBits : (k : Nat) → Rows → Rows
  | 0, t => t
  | k + 1, t =>
    let mask := pattern width blocks fun c => ((c.shiftRight k).mod 2).mul (2 ^ 84 - 1)
    skewBits k (.of fun i => force (i.add (2 ^ k)) fun below => select mask (t.row below) (t.row i))

/-- Moves the column `c` up by `c` rows. -/
def Rows.skew (t : Rows) : Rows := t.skewBits width blocks ((width - 1).log2 + 1)

/-- Moves the digits down by `k`, cyclically within each block. In `starts` each block is 1. -/
def rotate (starts k n : Nat) : Nat :=
  select (starts <<< (84 * (width - k)) - starts) (n >>> (84 * k)) (n <<< (84 * (width - k)))

/-- Exchanges rows and columns, by three shears. -/
def Rows.transpose (t : Rows) : Rows :=
  let starts := join width (List.range blocks) fun _ => 1
  let skewed := skew width blocks (.of fun i => force (i % width) fun i => rotate width starts (width - i) (t.row i))
  .of fun i => bif i.blt width then force (width - i) fun j => rotate width starts i (skewed.row j) else 0

/-- The table in the block `b`. -/
def Rows.block (t : Rows) (b : Nat) : Rows :=
  let mask := entryMask width 1
  force b fun b => .of fun i => ((t.row i).shiftRight (84 * (width * b))).land mask

end Bisection.Certificate
