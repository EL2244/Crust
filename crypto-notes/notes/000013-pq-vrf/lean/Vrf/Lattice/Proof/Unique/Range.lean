import Vrf.Lattice.Statement.Unique
import Vrf.Lattice.Statement.Moves
import Vrf.Lattice.Proof.Bytes.Coef
import Vrf.Lattice.Proof.Bytes.Table
/-! # What the decoder gives: |c| ≤ 8, and each z_j in [0, p] -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Digest

theorem decoder_range {P : Params} (hP : P.Sized) (K : Head P) (y j) :
    |(decoder P K y j).1| ≤ 8 ∧ ∀ l u, 0 ≤ (decoder P K y j).2 l u ∧ (decoder P K y j).2 l u ≤ P.p :=
  ⟨abs_decode_c K _ j, fun l u => fan_range hP K _ _ j l u⟩
end Vrf.Lattice
