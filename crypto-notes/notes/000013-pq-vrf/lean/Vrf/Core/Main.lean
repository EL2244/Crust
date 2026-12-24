import Vrf.Core.Proof.Controls
import Vrf.Core.Proof.Work
import Vrf.Core.Proof.Plays
import Vrf.Core.Proof.Requests
import Vrf.Core.Proof.Unique
import Vrf.Core.Proof.Recode
import Vrf.Core.Proof.Delta
import Vrf.Core.Proof.Hidden
import Vrf.Core.Proof.Blind
import Vrf.Core.Proof.Further
import Vrf.Core.Proof.Many
import Vrf.Core.Proof.Lone
/-! # Laws of the shared games: the theorems -/
namespace Vrf.Core
theorem works : Laws.Works := Proof.works
theorem noQuery : Laws.NoQuery := Proof.noQuery
theorem tables : Laws.Tables := Proof.tables
theorem sides : Laws.Sides := Proof.sides
theorem means : Laws.Means := Proof.means
theorem plays : Laws.Plays := Proof.plays
theorem systemPlayed : Laws.SystemPlayed := Proof.systemPlayed
theorem anyKeyPlayed : Laws.AnyKeyPlayed := Proof.anyKeyPlayed
theorem realIsChance : Laws.RealIsChance := Proof.realIsChance
theorem deltaHides : Laws.DeltaHides := Proof.deltaHides
theorem hiddenIsUnpredictable : Laws.HiddenIsUnpredictable := Proof.hiddenIsUnpredictable
theorem predictsForetells : Laws.PredictsForetells := Proof.predictsForetells
theorem blindHides : Laws.BlindHides := Proof.blindHides
theorem asked : Laws.Asked := Proof.asked
theorem further : Laws.Further := Proof.further
theorem manyUsers : Laws.ManyUsers := Proof.manyUsers
theorem loneUser : Laws.LoneUser := Proof.loneUser
theorem forksAreWrong : Laws.ForksAreWrong := Proof.forksAreWrong
theorem singleCandidates : Laws.SingleCandidates := Proof.singleCandidates
theorem grades : Laws.Grades := Proof.grades
theorem agreeFixed : Laws.AgreeFixed := Proof.agreeFixed
theorem recodeSystem : Laws.RecodeSystem := Proof.recodeSystem
theorem recodeVerifier : Laws.RecodeVerifier := Proof.recodeVerifier
theorem recodeScheme : Laws.RecodeScheme := Proof.recodeScheme
theorem recodeTag : Laws.RecodeTag := Proof.recodeTag
theorem recodeRing : Laws.RecodeRing := Proof.recodeRing
theorem hashedSystems : Laws.HashedSystems := Proof.hashedSystems
theorem controls : Pins.Sided ∧ Pins.NeedsTables ∧ Pins.NeedsTerms ∧ Pins.Counting :=
  ⟨Pins.sided, Pins.needsTables, Pins.needsTerms, Pins.counting⟩
end Vrf.Core
