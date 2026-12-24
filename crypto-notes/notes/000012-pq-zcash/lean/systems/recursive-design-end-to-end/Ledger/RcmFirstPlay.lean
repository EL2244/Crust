import Ledger.DistinctPairs
import Ledger.OneTreeBothSides
/-! The first game of the ledger hop, for the play that reads rcm* first. -/
namespace PrunedLedger
open Hide KeyedHops Finset Classical
open scoped BigOperators
variable {P : Params} {S : Scheme Nat} {U N Z : Nat} {H : Hash Nat} {b : Bool}
/-- The first game against A: Leak steers, values come from the hybrid, each pair is compared once -/
noncomputable def gameG (P : Params) (S : Scheme Nat) (H : Hash Nat) (Z : Nat) (A : Adv U) : G1 Tag (Nm Z) :=
  ((gameOne H (play' P S A) .init [] []).once []).named Z []
theorem gameG_stops (A : Adv U) :
    (gameG P S H Z A).stops N = ((gameOne H (play' P S A) .init [] []).named Z []).stops N :=
  (once_same (H := H) (b := true) _ _ _ met0).2.1
theorem gameG_only (A : Adv U) (d : (gameOne H (play' P S A) .init [] []).Disc [] [] []) {K T}
    (tn : K :: T <:+ keyList Z) (ρ) :
    (((gameG P S H Z A).pg b).red H keyPos T K ρ (vacant K.1)).Only (·.1 ∈ tagsOf K.1) :=
  red_only tn (once_disc _ _ _ _ _ _ d (fun _ h => h) fun _ h => h).tagged ρ
end PrunedLedger
