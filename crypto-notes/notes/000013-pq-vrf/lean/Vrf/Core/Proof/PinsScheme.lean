import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.PinsScheme
/-! # Pins on honest keys and links -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
set_option maxHeartbeats 4000000

theorem opens : Opens := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c => ?_⟩
  all_goals try cases c
  all_goals play []
theorem honest : Honest := by
  unfold Honest; refine_ands
  all_goals play [Scheme.gapAt, Scheme.fails, Scheme.gaps, Scheme.errs, Scheme.lies, Scheme.mauls]
  all_goals exact fun _ e => by cases e
theorem links : Links := by
  unfold Links; refine_ands
  all_goals play [Tag.forks, Tag.wrong, Tag.hits, Tag.judged, Tag.desk, moves, truth]
  all_goals first | omega | exact ⟨1, 3, .inr (by omega)⟩ | exact ⟨1, 3, _, .inl ⟨rfl, rfl, rfl⟩, _, .inr ⟨rfl, rfl, rfl⟩, by omega⟩
theorem owners : Owners := by
  unfold Owners; refine_ands
  all_goals play [Tag.gapAt]
end Vrf.Core.Pins
