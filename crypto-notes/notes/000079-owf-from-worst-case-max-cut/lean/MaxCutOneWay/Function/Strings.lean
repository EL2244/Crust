import MaxCutOneWay.Background.Resize
import MaxCutOneWay.Function.Lengths

/-! # The function on strings of any length -/

noncomputable section
namespace MaxCutOneWay.Parameters
open MerklePuzzles Cryptography

variable (P : Parameters)

/-- Indices and values have unique encodings. -/
theorem faithful_output : WrittenFaithfully (Fin P.copies → P.Puzzle) :=
  have vector := faithful_array (faithful_zmod P.q)
  have table := faithful_array (faithful_array (faithful_array (vector (P.D - 1 + (P.κ + 1))) P.b) P.b) (P.k.choose 2)
  have index := faithful_prod table (faithful_array table (P.D - 1))
  have value := faithful_option (vector (P.κ + 1))
  faithful_array (faithful_prod index value) P.copies

/-- Apply `f` to a prefix of a string of `L` bits, and pad the result to `L` bits. -/
def onStrings (L : ℕ) (z : Str L) : Str L := resize (Str L) (P.f (resize _ z))

theorem inversion_onStrings {L : ℕ} (input : P.inputLength ≤ L) (output : P.outputLength ≤ L)
    (A : Str L → Law (Str L)) :
    inversion (P.onStrings L) A = inversion P.f fun y => (A (resize (Str L) y)).map fun z => resize _ z :=
  inversion_resize P.f P.faithful_output (input.trans (length_str L).ge) (output.trans (length_str L).ge) A

end MaxCutOneWay.Parameters
