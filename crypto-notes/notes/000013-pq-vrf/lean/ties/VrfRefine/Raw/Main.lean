import VrfRefine.Raw.Proof.Games
import VrfRefine.Raw.Proof.Systems
import VrfRefine.Raw.Proof.Lifts
import VrfRefine.Raw.Proof.Cells
import VrfRefine.Raw.Proof.Tables
import VrfRefine.Raw.Proof.Chain
import VrfRefine.Raw.Proof.Parts
import VrfRefine.Raw.Proof.Marked
import VrfRefine.Raw.Proof.Committees
import VrfRefine.Raw.Proof.Coded
/-! # One hash on strings: the claims hold -/
namespace VrfRefine.Raw
theorem anyGame : AnyGame ∧ AnyJudge ∧ Shapes := ⟨Proof.anyGame, Proof.anyJudge, Proof.shapes⟩
theorem games : Systems ∧ Verifiers ∧ Schemes ∧ Tags ∧ Rings := ⟨Proof.systems, Proof.verifiers, Proof.schemes, Proof.tags, Proof.rings⟩
theorem more : Thresholds ∧ Honest ∧ Ideals := ⟨Proof.thresholds, Proof.honest, Proof.ideals⟩
theorem finer : Losses ∧ Marked := ⟨Proof.losses, Proof.marked⟩
theorem coded : MeanAverages ∧ CodedVerifiers ∧ CodedSchemes ∧ CodedTags ∧ CodedRings :=
  ⟨Proof.meanAverages, Proof.codedVerifiers, Proof.codedSchemes, Proof.codedTags, Proof.codedRings⟩
theorem further : Beside := Proof.beside
theorem lifts : Counts := Proof.lifts
theorem reads : CellsExact ∧ Singles ∧ Parts := ⟨Proof.reads, Proof.singles, Proof.parts⟩
theorem tables : AtTables := Proof.tables
theorem near : CloseLaws := Proof.near
theorem chains : Chains := Proof.chains
end VrfRefine.Raw
