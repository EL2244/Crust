import EarlyWarning.Correctness
import EarlyWarning.Sanity.Assumption
import EarlyWarning.Sanity.Decoders
import EarlyWarning.Sanity.Hiding
import EarlyWarning.Sanity.HonestParties
import EarlyWarning.Sanity.Loops
import EarlyWarning.Sanity.OneWay
import EarlyWarning.Sanity.Reading
import EarlyWarning.Sanity.Recovery
import EarlyWarning.Sanity.Stern
import EarlyWarning.Sanity.TwoProperties
import EarlyWarning.Sanity.Winning

/-!
# Checks on the definitions

The files under `Sanity` prove the statements of `Statements.Sanity`. No result of the paper depends on them.
-/

namespace EarlyWarning

theorem game_can_be_won : GameCanBeWon := ⟨tryEverySecret, runs_tryEverySecret, advantage_tryEverySecret parties_agree⟩

end EarlyWarning
