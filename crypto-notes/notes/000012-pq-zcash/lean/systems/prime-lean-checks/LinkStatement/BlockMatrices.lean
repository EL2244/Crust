import LinkStatement.TablesRows
/-! Block matrices, and the add-xor-rotate program that P spells. P is ANY list of steps and start words; nothing is said of a hash. -/
namespace PrimeDesign.CircuitLink
abbrev U := BitVec 32
/-- A row: three masks over the 2^14 bits of the block at column b (place 256 i + j: bit i of word j); (A z)(B z) = C z over GF(2). -/
abbrev Mats := Array (Nat × Nat × Nat)
def par (y : Tab) (b n : Nat) : Bool := (List.range (2 ^ 14)).foldr (fun c s => (n.testBit c && (y (b + c % 256)).getLsbD (c / 256)) ^^ s) false
def Mats.Holds (M : Mats) (y : Tab) (b : Nat) : Prop := ∀ r ∈ M, (par y b r.1 && par y b r.2.1) = par y b r.2.2
/-- A step: four places of the state, a message place, two rotations. -/
structure Mix where (a b c d m r s : Nat)
structure Arx where (iv : List U) (l : List Mix)
def Mix.run (m v : List U) (g : Mix) : List U := let A := v.getD g.a 0 + v.getD g.b 0 + m.getD g.m 0; let D := (v.getD g.d 0 ^^^ A).rotateRight g.r
  let C := v.getD g.c 0 + D; (((v.set g.a A).set g.d D).set g.c C).set g.b ((v.getD g.b 0 ^^^ C).rotateRight g.s)
def halves {n : Nat} (w : BitVec n) : List U := (List.range (n / 32)).map fun i => w.extractLsb' (32 * i) 32
def Arx.cmp (P : Arx) (k p q : W) (t lf : K) : W := let v := P.l.foldl (Mix.run (halves p ++ halves q)) (halves k ++ P.iv ++ halves t ++ halves lf)
  let o := fun i => v.getD i 0 ^^^ v.getD (i + 8) 0; o 7 ++ o 6 ++ o 5 ++ o 4 ++ o 3 ++ o 2 ++ o 1 ++ o 0
/-- The upper half of the output. -/
def Arx.hi (P : Arx) (k p q : W) (t lf : K) : W := let v := P.l.foldl (Mix.run (halves p ++ halves q)) (halves k ++ P.iv ++ halves t ++ halves lf)
  let o := fun i => v.getD (i + 8) 0 ^^^ k.extractLsb' (32 * i) 32; o 7 ++ o 6 ++ o 5 ++ o 4 ++ o 3 ++ o 2 ++ o 1 ++ o 0
/-- The table meets the file's rows, and its blocks the matrices of the file's shape. -/
def RowsMats (M : Bool → Mats) (y : Tab) (f : File) : Prop := y f.one = 1 ∧ (∀ r ∈ f.rows, r.Holds y) ∧ ∀ q < f.nb, f.one / 256 ≤ q → (M f.add).Holds y (256 * q)
end PrimeDesign.CircuitLink
