import Vrf.Hash.Lottery.Proof.Shares
import Vrf.Hash.Lottery.Proof.Shared
import Vrf.Hash.Lottery.Proof.Hidden
import Vrf.Hash.Lottery.Proof.Seen
import Vrf.Hash.Lottery.Proof.Grind
import Vrf.Hash.Lottery.Proof.Thief
import Vrf.Hash.Lottery.Proof.Raid
import Vrf.Hash.Lottery.Proof.Joined
/-! # The spend-on-win lottery: the theorems -/
namespace Vrf.Hash.Lottery
theorem values : RealGap ∧ Exact ∧ Rounding ∧ Law ∧ Wins := ⟨realGap, exact, rounding, law, wins⟩
theorem table : Shares := shares
theorem tickets : Correct ∧ OneSchedule ∧ Unique ∧ Capped ∧ Steady ∧ Encoded := ⟨correct, oneSchedule, unique, capped, steady, encoded⟩
theorem games : NoFalse ∧ NoFork ∧ Unbiased := ⟨noFalse, noFork, unbiased law⟩
theorem secrecy : Secret ∧ Hidden ∧ Page := ⟨secret, hidden, page⟩
theorem variants : LoseBias ∧ Fair ∧ LoseShared ∧ Grinds ∧ LoseUnique ∧ LoseSecret :=
  ⟨loseBias, fair, loseShared, grinds, loseUnique, loseSecret⟩
theorem thief : Stolen ∧ Exposed ∧ Unexposed ∧ Tied := ⟨stolen, exposed, unexposed, tied⟩
theorem corruption : Raided ∧ RaidedPage := ⟨raided, raidedPage⟩
theorem inTurns : InTurn := inTurnBound law
end Vrf.Hash.Lottery
