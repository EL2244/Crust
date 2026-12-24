import Vrf.Core.Proof.PinsSystem
import Vrf.Core.Proof.PinsScheme
import Vrf.Core.Proof.PinsGroup
import Vrf.Core.Proof.PinsKey
import Vrf.Core.Proof.PinsExact
import Vrf.Core.Proof.PinsArgs
import Vrf.Core.Witness.Bias
import Vrf.Core.Witness.Inhabitants
/-! # Pins, the witness and inhabitants: the theorems -/
namespace Vrf.Core
open Pins
theorem pinsTables : Pins.Tables := Pins.tables
theorem pinsSecrets : Predicts ∧ Foretells ∧ Serves ∧ Tests ∧ Shares ∧ Ideal ∧ Outer :=
  ⟨predicts, foretells, serves, tests, shares, ideal, outer_at⟩
theorem pinsAnyKey : AnyKey ∧ Late ∧ SharesKey := ⟨anyKey, late, sharesKey⟩
theorem pinsHonest : Opens ∧ Honest := ⟨opens, honest⟩
theorem pinsGrades : Limits ∧ Counts ∧ Locals := ⟨limits, counts, locals⟩
theorem pinsForms : Forms ∧ HashedTag := ⟨forms, hashedTag⟩
theorem pinsTags : Links ∧ Owners := ⟨links, owners⟩
theorem pinsRings : AnyRing ∧ Members ∧ Anonymous ∧ Functions := ⟨anyRing, members, anonymous, functions⟩
theorem pinsPrograms : AnyProgram ∧ Pins.Passes := ⟨anyProgram, passes⟩
theorem pinsCommittees : Quorums ∧ Committee := ⟨quorums, committee⟩
theorem pinsProblems : Pins.Problems := problems
theorem tableMeets : Table.Claim := Table.claim
theorem inhabited : Inhabitants := inhabitants
theorem pinsExact : Primitives ∧ Lattices ∧ Keyed ∧ OneWayShares := ⟨primitives, lattices, keyed, oneWayShares⟩
theorem requestsFree : FreeRequests := freeRequests
theorem pinsArguments : HashedKeys ∧ Measures ∧ GapsBlind ∧ Excuses ∧ Theft ∧ TagKeys ∧ Names ∧ Stills ∧ PlayedOne ∧ NeedsBoth :=
  ⟨hashedKeys, measures, gapsBlind, excuses, theft, tagKeys, names, stills, playedOne, needsBoth⟩
theorem tableRare : Table.Rare ∧ Table.Rigid := ⟨Table.rare, Table.rigid⟩
end Vrf.Core
