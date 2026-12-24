import ThreeXors.PuncturedKeys
import ThreeXors.PuncturedKeys.Explicit.Construction
import ThreeXors.PuncturedKeys.Explicit.HintProblem
import ThreeXors.ExplicitGeneralTheorem
import ThreeXors.Quantum.ExtraGates.LargerCircuits
import ThreeXors.Quantum.ExtraGates.Lift

/-! # The classical proofs, copied for attackers with extra gates

The copy of `X` is called `LP.m….X`, with a digit for each circuit in `X`, which is 1 if that circuit gets the gates.
`#print` shows a copy. The kernel checks each one as it is added. -/

lift_to_extra_gates LP :
  PuncturedKeys.from_local_generator
  PuncturedKeys.from_pseudorandomness
  PuncturedKeys.from_one_wayness
  Pke.GeneralProof.construction_with_punctured_keys
  Pke.GeneralProof.hint_is_universal
  ThreeXors.identity_gives_pads
  ThreeXors.forms_give_pads
