import WalkingOut.MainTheorem
import WalkingOut.Codes.Efficiency
import WalkingOut.SmallMemory
import WalkingOut.OneMask
import WalkingOut.Staircases.Codes
import WalkingOut.DiffieHellman
import WalkingOut.Oracle

/-!
# Walking Out of Minicrypt

Every statement of `WalkingOut.Statements`, with the theorem that proves it and the file where that proof is put
together. To see why the walk works, start with `Security`.
-/

namespace WalkingOut
open Statements

/-! `MainTheorem`, `SearchToDecision` and `Machines` -/
example : KeyAgreementFromCodeEquivalence := key_agreement_from_code_equivalence
example : OutOfMinicrypt := out_of_minicrypt
example : KeyAgreementByTheWalk := key_agreement_by_the_walk
example : SecurityUnderSearch := security_under_search
example : DecisionFromSearch := search_to_decision
example : WalkRunsInPolynomialTime := walk_runs_in_polynomial_time

/-! `Security`, `Codes/Efficiency`, `SmallMemory` and `OneMask` -/
example : SecurityUnderDecision := security_under_decision
example : RevealingTheMasks := revealing_the_masks
example : WalkIsEfficient := walk_is_efficient
example : SmallMemory := small_memory
example : NoStrongerThanOneMask := no_stronger_than_one_mask

/-! `Runs/Protocol`, `Staircases`, `Staircases/Codes` and `DiffieHellman` -/
example : WalksAreProtocols := walks_are_protocols
example : SignedCancellation := signed_cancellation
example : StaircaseTheorem := staircase_theorem
example : CodesFormAStaircase := codes_form_a_staircase
example : NonCommutativeDiffieHellman := non_commutative_diffie_hellman
example : OneStepIsElGamal := one_step_is_el_gamal

/-! `ComputationalWalks` and `Oracle` -/
example : ComputationalWalksGiveAgreement := computational_walks_give_agreement
example : NoConstantNumber := no_constant_number
example : OracleSeparation := oracle_separation

end WalkingOut
