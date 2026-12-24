import ThreeXors.KinderWorld.Statements
import ThreeXors.KinderWorld.FromWorstCase
import ThreeXors.Paper.Main
import ThreeXors.Paper.OtherAssumptions
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.OneWay.Generator
import Shared.Cryptography.PublicKey.Notions

/-! # Goldreich's function gives the labels

One-wayness makes the hint problem hard in the worst case. The generator that lengthens the labels has only to exist, and we take
it from the one-way function that the conclusion of the main theorem implies. -/

namespace ThreeXors.KinderWorld
open Cryptography

theorem goldreich_gives_labels : GoldreichGivesLabels := fun k P m balanced stretch hard =>
  let ⟨_, _, _, _, gives⟩ := Paper.one_wayness_gives_other_assumptions balanced stretch
  labels_of_worst_case (gives 1 one_pos _ (.inl rfl) hard).2.2
    ((Paper.for_any_predicate k P m balanced stretch).1 hard).encryptionExists.oneWayFunctionExists.generatorExists

end ThreeXors.KinderWorld
