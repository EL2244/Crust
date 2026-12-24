import Vrf.Core.Proof.Hidden
import Vrf.Core.Proof.Plays
import Vrf.Hash.Secrecy.Main
import Vrf.Hash.Graph.Proof.Spread
import Vrf.Hash.Graph.Proof.Survives
import Vrf.Hash.Graph.Witness.Follow
import Vrf.Hash.Graph.Witness.ShapesProof
/-! # The trade-off for hash graphs: the theorems -/
namespace Vrf.Hash.Graph
theorem law : TradeOff ∧ AnyOrder ∧ InOrder ∧ SpyCost ∧ FromSecurity := ⟨tradeOff, anyOrder, inOrder, spyCost, fromSecurity⟩
theorem work : ProverBound ∧ KeyGeneration := ⟨proverBound, keyGeneration⟩
theorem state : Forward ∧ Follower := ⟨forward, follower⟩
theorem model : Schemes ∧ Computes := ⟨schemes, computes⟩
theorem trees : Forests ∧ ChainTreeIs ∧ TableIs ∧ Owners := ⟨forests, chainTreeIs, tableIs, owners⟩
theorem tight : Fewest ∧ WithinTwo ∧ LeastProofs := ⟨fewest, withinTwo, leastProofs⟩
theorem serves : Serves := serves_of Core.Proof.hiddenIsUnpredictable Core.Proof.plays Secrecy.chain Secrecy.merkle
theorem survives : Survives := survives_of Core.Proof.hiddenIsUnpredictable Core.Proof.plays Secrecy.erases
theorem layouts : EveryOrder ∧ Rows ∧ LaidOut ∧ Serves ∧ Survives ∧ Erasing :=
  ⟨everyOrder, rows, laidOut, serves, survives, erasing⟩
open Witness in
theorem controls : Secure ∧ Provers ∧ Thieves ∧ Followers ∧ Broken ∧ Pins :=
  ⟨secure serves, provers, thieves survives, followers serves, broken, pins⟩
theorem binding : Unique ∧ ChainsBind := ⟨unique, chainsBind⟩
theorem keys : Spread := spread_of serves
open Witness in
theorem shapes : Wide ∧ Near ∧ SeedOnly ∧ Deaf ∧ Unchecked ∧ Unkeyed ∧ Knows :=
  ⟨wide_holds, near, seedOnly, deaf_holds, unchecked, unkeyed, knows⟩
open Witness in
theorem histories : Keeper ∧ Held ∧ Orders := ⟨keeper serves, held_holds, orders⟩
end Vrf.Hash.Graph
