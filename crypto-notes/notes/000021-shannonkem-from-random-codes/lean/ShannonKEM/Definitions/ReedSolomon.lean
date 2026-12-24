import ShannonKEM.Definitions.Bits
/-!
# One polynomial of the message code, and when the decoder finds it

The message is the list of coefficients of two polynomials. The decoder treats them one after the
other, in the same way. This file describes one such *level*. The correct polynomial *wins* if some
test pattern yields it and no other polynomial is as close to the received strings.
-/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Finset Polynomial
variable {h n lm : ℕ}

/-! ## The fields -/

/-- An element of the field with `2 ^ h` elements is written as the coefficients of a polynomial of
degree below `h`. Mathlib's `ofFn h` gives this polynomial, and `toFn h` goes back. -/
abbrev Symbol (h : ℕ) : Type := Fin h → Bit

/-- The number written by a symbol, lowest bit first. -/
def val (a : Symbol h) : ℕ := toNumber (bitAt a) h

/-- The symbol that writes the number `x`. -/
def symbolOf (x : ℕ) : Symbol h := fun i => if x.testBit i then 1 else 0

/-- The polynomial that defines the field. The number `p` lists its lower coefficients. -/
def modulus (h p : ℕ) : Bit[X] := X ^ h + ofFn h (symbolOf p)

/-- The product of `x` and `a` in the field. Here and below, a number `x` stands for its symbol. -/
def mul (p x : ℕ) (a : Symbol h) : Symbol h :=
  toFn h (ofFn h (symbolOf x) * ofFn h a %ₘ modulus h p)

/-- The value `c 0 + c 1 x + c 2 x² + ...` of a polynomial over the field. -/
def evalAt (p x : ℕ) {k : ℕ} (c : Fin k → Symbol h) : Symbol h :=
  toFn h ((∑ j, ofFn h (c j) * ofFn h (symbolOf x) ^ j.1) %ₘ modulus h p)

/-! ## The code -/

/-- The constants of one level. -/
structure Level where
  /-- The number of bits of a symbol. -/
  h : ℕ
  /-- The number of coefficients. -/
  k : ℕ
  /-- The lower coefficients of the polynomial that defines the field. -/
  poly : ℕ
  /-- The element whose powers give the evaluation points. -/
  w : ℕ
  /-- The lower end of the interval to which metrics are clipped. -/
  lo : ℕ
  /-- The upper end of that interval. -/
  clip : ℕ
  /-- The threshold θ in the reliability of a block. -/
  theta : ℕ
  /-- The weight of the longest rank in the cost of a test pattern. -/
  eta : ℕ
  /-- The greatest bit length of a rank that a test pattern may name. -/
  most : ℕ
  /-- The table of limits on the cost of a test pattern. -/
  C : List (List ℕ)

/-- The coefficients, read from the message from bit `off` on. -/
def Level.coef (L : Level) (off : ℕ) (μ : Fin lm → Bit) : Fin L.k → Symbol L.h :=
  fun j x => bitAt μ (off + (L.h * j + x))

/-- The evaluation point of inner block `i < 32`: the sum of `w ^ j` over the bits `j` that are set
in `i`. For `w = 2` it is `i`. -/
def Level.point (L : Level) (i : ℕ) : ℕ :=
  val (evalAt L.poly L.w fun (j : Fin 5) (x : Fin L.h) => if i.testBit j ∧ x.1 = 0 then 1 else 0)

/-- The values of the polynomial `c` at the points of the `n` inner blocks. -/
def Level.codeword (L : Level) (c : Fin L.k → Symbol L.h) : Fin n → Symbol L.h :=
  fun i => evalAt L.poly (L.point i) c

/-! ## The decoder -/

/-- The rank of `a`, from 0, when the symbols are sorted by the metric `s`, and then by their sum
with the tie-breaking value `pad`. -/
def symbolRank (s : Symbol h → ℕ) (pad a : Symbol h) : ℕ :=
  #{b | s b < s a ∨ s b = s a ∧ val (b + pad) < val (a + pad)}

/-- The `k`th least metric in a block, for `k ≥ 1`. -/
def kthMetric (s : Symbol h → ℕ) (k : ℕ) : ℕ := sInf {y | k ≤ #{a | s a ≤ y}}

/-- How clearly the best symbol of a block leads, for the threshold `s0`. -/
def reliability (s0 : ℕ) (s : Symbol h → ℕ) : ℕ := min (kthMetric s 2) s0 - min (kthMetric s 1) s0

/-- The limit on the cost of a pattern that names `a` symbols other than the best. It is lower the
more reliable the erased or altered blocks are, which `x` measures. Outside the table it is 0. -/
def Level.budget (L : Level) (a x : ℕ) : ℕ := (L.C.getD (a - 1) []).getD x 0

/-- Some allowed test pattern yields the polynomial whose symbols have the ranks `I`, in blocks of
the reliabilities `S`. The pattern erases all blocks but those in `kept`. It has to be allowed however
blocks of equal reliability are ordered. `Nat.size` is the number of binary digits. -/
def Level.Covered (L : Level) (I S : Fin n → ℕ) : Prop :=
  ∃ kept : Finset (Fin n), #kept = L.k ∧
    let unaltered := {i ∈ kept | I i = 0}
    unaltered = kept ∨ ∃ l ≤ L.most, (∀ i ∈ kept, (I i).size ≤ l) ∧
      ∀ a b x, a ≠ b → a ∉ unaltered → b ∉ unaltered →
        x ≤ #{i ∈ unaltered | S i ≤ S a} + #{i ∈ unaltered | S i ≤ S b} →
        ∑ i ∈ kept, (I i).size + L.eta * l ≤ L.budget #{i ∈ kept | I i ≠ 0} x

/-- The codeword of `c` has a lower total metric than that of any other polynomial. -/
def Nearest {C : Type} (w : C → Fin n → Symbol h) (s : Fin n → Symbol h → ℕ) (c : C) : Prop :=
  ∀ c' ≠ c, ∑ i, s i (w c i) < ∑ i, s i (w c' i)

/-- The polynomial `c` is covered by a test pattern and is the nearest, for the metrics `s`. -/
def Level.Wins (L : Level) (s : Fin n → Symbol L.h → ℕ) (pad : Fin n → Symbol L.h)
    (c : Fin L.k → Symbol L.h) : Prop :=
  L.Covered (fun i => symbolRank (s i) (pad i) (L.codeword c i))
    (fun i => reliability L.theta (s i)) ∧ Nearest L.codeword s c

end ShannonKEM.ReedSolomon
