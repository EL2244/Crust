import Shared.Probability.Basic
import SemiHonest.Definitions

/-! # The vote, for each kind of key -/

namespace SemiHonest.Vote

variable {κ : ℕ}

theorem vote_supplied (m : Document κ) (z : Key κ) (y : Ballot κ) :
    vote κ (m, some z) y = .pure (some (tally m z y, m, z), some (tally m z y, m, z)) := by
  simp [vote, outcome]

theorem vote_drawn (m : Document κ) (y : Ballot κ) : vote κ (m, none) y =
    (unif (Key κ)).map fun z => (outcome (m, none) z (tally m z y), outcome (m, none) z (tally m z y)) := rfl

end SemiHonest.Vote
