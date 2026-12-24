import Vrf.Qrom.Proof.Plant.Lucky
import Vrf.Qrom.Proof.Plant.Joins
import Vrf.Qrom.Proof.Plant.Tables
import Vrf.Qrom.Counted
/-! # The planting lemma and lucky answers hold -/
namespace Vrf.Qrom
theorem planting : Plant ∧ PlantFrom ∧ Family ∧ Joins := ⟨plant, plantFrom, family, joins⟩
theorem luckyAnswers : Lucky ∧ LuckyBeside ∧ LuckyPlants ∧ RandomTable := ⟨lucky, luckyBeside, luckyPlants, randomTable⟩
end Vrf.Qrom
