import LinkStatement.BlockMatrices
/-! What blocks mean. -/
namespace PrimeDesign.CircuitLink
variable (z : Cf) (y : Tab)
/-- Block at column b: a call if bit 56 of the control word is on; a message word equal to cur where two bits say so. Its adder and its and are stated by Adds. -/
def Blk (b : Nat) : Prop := let g := (y (b + 167)).getLsbD
  (g 56 → wAt y (b + 184) = z.cmp (wAt y (b + 176)) (wAt y (b + 168)) (wAt y (b + 172)) (y (b + 166)) (y (b + 167) &&& 0xff000000ff)) ∧
  (g 56 ∧ g 59 ∧ g 60 → wAt y (b + 168) = wAt y (b + 180)) ∧ (g 56 ∧ g 61 ∧ g 62 → wAt y (b + 172) = wAt y (b + 180))
def Adds (b : Nat) : Prop := (y (b + 191)).toNat < 4 ∧
  (y (b + 188) ^^^ y (b + 189) ^^^ y (b + 190)).toNat + 2 ^ 64 * ((y (b + 191)).toNat % 2) =
    (y (b + 188)).toNat + (y (b + 189)).toNat + (y (b + 191)).toNat / 2 ∧ y (b + 192) = y (b + 188) &&& y (b + 189)
def Sat (f : File) : Prop := y f.one = 1 ∧ (∀ r ∈ f.rows, r.Holds y) ∧ ∀ q < f.nb, f.one / 256 ≤ q → Blk z y (256 * q) ∧ (f.add → Adds y (256 * q))
def Blocks (test : Arx → Bool → Mats → Bool) : Prop := ∀ P M cv y f, test P f.add (M f.add) → RowsMats M y f → Sat ⟨P.cmp, cv⟩ y f
end PrimeDesign.CircuitLink
