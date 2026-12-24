import ShortCollisions.Selection.Game
import ShortCollisions.MerkleDamgard.Theorem
import ShortCollisions.ShortMessages.Theorem
import ShortCollisions.CubeRoot.Cases
import ShortCollisions.Sponge.Theorems
import ShortCollisions.Inversion.Theorem
import ShortCollisions.Attack.Selection
import ShortCollisions.Attack.MerkleDamgard
import ShortCollisions.Attack.Sponge
import ShortCollisions.Attack.Inversion

/-! # Every statement of `Statements.lean`, with the theorem that proves it -/

namespace ShortCollisions

example : SelectionLemma := selection_lemma
example : SimpleSelectorsMatch := simple_selectors_match

example : MainBound := main_bound
example : ShortMessageBound := short_message_bound
example : CubeRootBound := cube_root_bound
example : ConjectureAboveSquareRoot := conjecture_above_square_root
example : ConjectureForShortMessages := conjecture_for_short_messages
example : ConjectureAboveCubeRoot := conjecture_above_cube_root
example : ConjectureAlmostAboveCubeRoot := conjecture_almost_above_cube_root
example : AttackMatches := attack_matches

example : SpongeTwoBlocks := sponge_two_blocks
example : SpongeBound := sponge_bound
example : SpongeConjectureCases := sponge_conjecture_cases
example : SpongeAttackMatches := sponge_attack_matches

example : InversionBound := inversion_bound
example : InversionAttacksMatch := inversion_attacks_match

end ShortCollisions
