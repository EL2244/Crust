import Processor.Game
import Games.Rational.Game
/-! The games of the machine part of note 000001 have the form `play`, which `Games/Rational/Problems.lean` transfers to the programs of note 000005. -/
namespace Games.N000001
open Games.Rational Threshold

/-- The game on calls. -/
theorem wins_eq {C R W F : Type} (step : W → C → Orc (R × W)) (w won) (A : Prog C R F) :
    Processor.wins step w won A = chance (MM.univ E2E.Y) (play step w won A) := rfl

end Games.N000001
