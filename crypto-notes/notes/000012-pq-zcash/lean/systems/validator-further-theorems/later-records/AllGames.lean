import Hiding.Proofs.HideGamesProof
import UnprovedHeights.OtherGames
/-! The pseudorandomness terms as advantages in games, for the definitions of this folder. -/
namespace ByteValidator
theorem games (W : Warden) (B : Prover W.Files) (lax) : GapGames W ∧ GrabGames W ∧ HideGames B ∧ OtherGames W lax :=
  ⟨gap_games W, grab_games W, hide_games B, other_games W lax⟩
end ByteValidator
#print axioms ByteValidator.games
