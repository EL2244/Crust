import NashFromLpn.Assumptions
import NashFromLpn.GeneralTheorem
import NashFromLpn.HardGames
import PathHiding.FunctionalEncryption.Obfuscator
import PathHiding.FunctionalEncryption.OneWay

/-!
# Putting the pieces together

    LPN  ─Assumptions→  a one-way function and    ─Boxes→  hard boxes  ─HardLines→  a hard line  ─HardGames→  a hard game
                        a compressing obfuscator

Each arrow has the name of its file, and the two in the middle are joined in `GeneralTheorem`. The line is built in `Line`, and
the game in `Games`. The first arrow rests on the Lean proof of Three XORs, and the second on that of path hiding.
-/

namespace NashFromLpn
open Cryptography
open PathHiding (CompressingObfuscatorExists)

/-- **Theorem 5.6.** -/
theorem general_theorem : GeneralTheorem := ⟨hardLinesExist_of_primitives, hardLinesExist_of_primitives⟩

/-- The two primitives make boxes, the walk through the boxes is a hard line, and a line can be turned into a game. -/
theorem hard_lines_and_games {L : Level} [L.IsStandard] (primitives : OneWayFunctionExists L ∧ CompressingObfuscatorExists L) :
    HardLinesExist L ∧ HardGamesExist L :=
  have lines := hardLinesExist_of_primitives primitives.1 primitives.2
  ⟨lines, lines.hardGames⟩

/-- **Theorems 10.2 and 10.3.** -/
theorem from_each_assumption : FromEachAssumption :=
  assumptions_give_primitives.imp (hard_lines_and_games ∘ ·) (hard_lines_and_games ∘ ·)

/-- **Theorem 10.7.** That functional encryption gives the two primitives is proved in the paper on path hiding (note 000033). -/
theorem from_functional_encryption : FromFunctionalEncryption := fun scheme =>
  hard_lines_and_games ⟨scheme.oneWayFunctionExists, scheme.compressingObfuscatorExists⟩

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := fun δ pos below hard => (from_each_assumption.1 (.lpn δ pos below hard)).2

end NashFromLpn
