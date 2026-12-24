import LedgerSpec.SetNames
/-! Tables, rows, calls. The claim and its limits are stated with Whole. -/
namespace PrimeDesign.CircuitLink
abbrev K := BitVec 64
def kmul : K → K → K := gmul 0x1b
/-- A table gives a word of K to each column (256 b + j: word j of block b). A form over K; over F, one form a limb. -/
abbrev Tab := Nat → K
abbrev Form := List (Nat × K)
structure F3 where (a b c : Form) deriving DecidableEq
/-- The sum of the products is c (no product: a linear row). -/
structure Row where (ps : List (F3 × F3)) (c : F3) deriving DecidableEq
/-- one: the column of 1; blocks below nb; columns of the children's roots, then of the key; of its own root;
add: blocks hold adders (wide shapes have none); sig: columns of key and message that the signer's rows test, ungated. -/
structure File where (one nb : Nat) (add : Bool) (kid out : List Nat) (sig : List (Nat × Nat)) (rows : List Row)
/-- ANY compression (key, two message words, counter, length and flags) and ANY start for each tag. Words here are little-endian numbers. -/
structure Cf where (cmp : W → W → W → K → K → W) (cv : Nat → W)
variable (z : Cf) (y : Tab)
def ev (f : Form) : K := f.foldr (fun x s => kmul x.2 (y x.1) ^^^ s) 0
def F3.ev (f : F3) : BitVec 192 := CircuitLink.ev y f.c ++ CircuitLink.ev y f.b ++ CircuitLink.ev y f.a
def Row.Holds (r : Row) : Prop := r.ps.foldr (fun p s => fmul (p.1.ev y) (p.2.ev y) ^^^ s) 0 = r.c.ev y
def w4 (a b c d : K) : W := d ++ c ++ b ++ a
def wAt (i : Nat) : W := w4 (y i) (y (i + 1)) (y (i + 2)) (y (i + 3))
/-- The calls of a message from state s, and its digest. -/
def md (s : W) : List W → List (W × W × W × K) × W
  | [] => ([], s) | [a] => ([(s, a, 0, 0xa00000020)], z.cmp s a 0 0 0xa00000020) | [a, b] => ([(s, a, b, 0xa00000040)], z.cmp s a b 0 0xa00000040)
  | a :: b :: l => let r := md (z.cmp s a b 0 64) l; ((s, a, b, 64) :: r.1, r.2)
/-- Blocks of the table make these calls (bit 56 of word 167: a call; key at 176, message at 168, counter at 166). -/
def Spelled (nb t : Nat) (l : List W) : Prop := ∀ u ∈ (md z (z.cv t) l).1, ∃ q < nb, let b := 256 * q
  (y (b + 167)).getLsbD 56 ∧ y (b + 166) = 0 ∧ u = (wAt y (b + 176), wAt y (b + 168), wAt y (b + 172), y (b + 167) &&& 0xff000000ff)
def bytes (w : W) : Str := (List.range 32).map fun i => .ofNat (w.toNat / 256 ^ i)
end PrimeDesign.CircuitLink
