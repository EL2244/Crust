import EKEM.Background.Forms

/-! # The square of four codes and its three distributions (Section 12)

The paper leaves the blocks of `C⁰⁰` alone. Here every row and every column of the square has an isometry of its own.
The distributions are the same, since the code and its pads are uniform. -/

noncomputable section
namespace EKEM

/-- A uniform self-dual code. -/
def randomSelfDual (V : Type) [AddCommGroup V] [Module F V] [QuadraticSpace F V] [Finite V] : Law (Submodule F V) :=
  (unif (Submodule F V)).cond Submodule.SelfDual

/-- Four padded codes `Cⁱʲ`. The row `i = false` is a public key, and the other row is the source of the ciphertexts. -/
abbrev Square : Type := Bool → Bool → Padded

/-- A mask for each code, an isometry of the first block for each row, and one of the second block for each column. -/
abbrev Scrambler : Type := (Bool → Bool → Mask n) × (Bool → Isometries Block) × (Bool → Isometries Block)

def scramble (s : Scrambler) (X : Square) : Square := fun i j => move (s.1 i j) (s.2.1 i) (s.2.2 j) (X i j)

/-- Which of the pads `t`, `t'` and `t''` the code `Cⁱʲ` has in the hybrid `l`. -/
def padIndex (l : Fin 3) (i j : Bool) : Fin 3 := if l = 0 then 0 else if j then 1 else if l = 2 ∧ i then 2 else 0

/-- The hybrid distribution `Hyb_l`: four scrambled copies of one uniform self-dual code, with one, two or three
independent uniform pads. -/
def hybrid (l : Fin 3) : Law Square :=
  (randomSelfDual Word).bind fun C => (unif (Fin 3 → Word)).bind fun θ =>
    law fun s => scramble s fun i j => withPad C (θ (padIndex l i j))

end EKEM
