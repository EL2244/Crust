import Mathlib
import ThreeXors.Statements.GeneralTheorem
import ThreeXors.GeneralTheorem.ExplicitTree.PadsGivePublicKeys
import ThreeXors.StandardLpn.HardnessOfHintProblem
import ThreeXors.StandardLpn.InversePolynomialNoiseRate
import ThreeXors.StandardLpn.MajorityOfNoiseBits
import ThreeXors.StandardLpn.PadsByListingErrors
import ThreeXors.StandardLpn.RareErrorsByWalk
import ThreeXors.StandardLpn.SchemesFromConstantNoise
import ThreeXors.StandardLpn.ShallowWeakPseudorandomFunction

/-! # Low rank plus sparse noise: standard LPN

A matrix of LPN samples is already a sum of two kinds of products. The linear part has one product for each bit of the
secret, at the large scale. The noise has one product for each error in a subcube, at the small scale. So LPN gives
pads, and the rate n^(-1/2) plays no role: a higher rate costs only a larger constant. LPN also gives the other two
objects, and the general theorem (Theorem 29.11) does the rest.

The paper uses this picture in Section 4.2 to explain pads, but its theorems do not need this file. It serves the
companion notes, above all `io-from-lpn`. -/
open scoped Classical

namespace ThreeXors
open Pke.GeneralProof

/-- **LPN at any inverse-polynomial rate gives the conclusions of the main theorem.** -/
theorem lpn_at_inverse_polynomial_rate : StandardLpn.LowRate :=
  have general_theorem := eng
  have pads_by_listing_errors := listSt fitSt (rowsSt fitSt (formsSt fitSt))
  have matrix_with_rare_errors := lowPairSt
  have weak_function := padFnSt
  have hint_problem := hintLpnSt
  low_rate_of_steps general_theorem fixed_setting_gives_conclusions lpnIn pads_by_listing_errors matrix_with_rare_errors
    voteSt weak_function hint_problem

/-- **LPN at a constant rate**, with quasi-polynomially many samples and quasi-polynomial hardness. Only the way to a
matrix with rare errors changes, and the constants of the general theorem now grow with the dimension. -/
theorem lpn_at_constant_rate : StandardLpn.ConstantRate :=
  have general_theorem := eng
  have pads_by_listing_errors := listSt fitSt (rowsSt fitSt (formsSt fitSt))
  have matrix_with_rare_errors := rare_errors_by_walk
  have weak_function := padFnSt
  have hint_problem := hintLpnSt
  constant_rate_of_steps general_theorem families_run_on_machines alongSt lpnIn pads_by_listing_errors
    matrix_with_rare_errors voteSt weak_function hint_problem

end ThreeXors
