import MaxCutOneWay.Cuts.Parameters
import MaxCutOneWay.Function.PolyTime
import Shared.Cryptography.Efficient

/-! # The function `f_N` takes polynomial time, since its five parameters are polynomial in `N` -/

noncomputable section
namespace MaxCutOneWay
open Complexity Cryptography

variable (σ : ℚ) (C : ℕ) [range : CutConstants σ C]

theorem cutParameters.computed {α : Type} {e : α → Tree} {N : α → ℕ} (hN : PTime e N) :
    Parameters.Computed e fun x => cutParameters σ C (N x) := by
  have ν : PTime e fun x => setSize C (N x) := by unfold setSize; ptime
  have k : PTime e fun x => (cutParameters σ C (N x)).k := by simp only [k_eq]; ptime
  have free : PTime e fun x => ⌊σ * setSize C (N x)⌋₊ := by simp only [floor_rat_mul range.nonneg]; ptime
  have copies : PTime e fun x => 2 * max (N x) 2 := by ptime
  -- The two powers of two are small enough to be written in unary.
  have B : PTime e fun x => 2 ^ setSize C (N x) :=
    (PTime.const 2).powNat ν ((copies.powConst C).pbound.of_le fun x => B_le_pow σ C (N x))
  have b : PTime e fun x => 2 ^ ⌊σ * setSize C (N x)⌋₊ := (PTime.const 2).powNat free
    (B.pbound.of_le fun x => Nat.le_of_dvd (Nat.two_pow_pos _) (Dvd.intro_left _ (a_mul_b σ C (N x))))
  exact ⟨k, B.divNat b, b, B, copies⟩

set_option synthInstance.maxSize 4096 in
open MerklePuzzles (BitString wires) in
/-- Read the input from its bits, evaluate the function, and write the bits of the output. -/
theorem efficient_cutFunction : ∃ onBits : ∀ N, BitString (cutParameters σ C N).inputLength → BitString _,
    Efficient onBits ∧ ∀ N z, onBits N (wires z) = wires (cutFunction σ C N z) :=
  have parameters := cutParameters.computed σ C PTime.self
  have given := parameters.weaken fun N => BitString (cutParameters σ C N).inputLength
  ⟨fun N s => wires (cutFunction σ C N (ofWires _ s)),
    efficient_iff.2 (given.write_output.bits.subst (f := fun _ y => wires y) (given.f parameters.read_input.element)),
    fun N z => congrArg (fun z => wires (cutFunction σ C N z)) (ofWires_wires z)⟩

end MaxCutOneWay
