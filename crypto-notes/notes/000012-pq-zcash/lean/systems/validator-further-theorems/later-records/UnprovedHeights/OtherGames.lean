import UnprovedHeights.OtherStatement
import ClearCoins.GrabGames
/-! The pseudorandomness terms of Other as advantages in the games of Authority/GapGames. -/
namespace ByteValidator
variable (W : Warden) (lax : Cfg → (ℕ → Bool) × W.Files → Coin → Log → List Str → Option Report)
def OtherGames : Prop := ∀ U (X : World (W.other lax) U), X.Games fun P ω => P.Thf ω ∧ P.Held True ω
theorem other_games : OtherGames W lax := fun U X => final_games _ U X _
  ⟨fun r Y o g M => let C := fun y m => ∃ u, y = Y u ∧ ∀ n, M n → n.u ≠ u ∨ n.m ≠ m; (∃ R, lax o.c o.files r g o.bs = some R) ∧
    (∀ ch ∈ parse o.c o.bs, o.N.Fits ∧ o.N.Thf o.c ch C) ∧ ∀ ch ∈ parse o.c o.bs, o.N.Held o.c ch o.files.1 fun y m => True ∧ C y m,
   fun _ _ => ⟨fun ⟨⟨o, R, ⟨a, b⟩, c⟩, _, _, ⟨d, _⟩, e⟩ => by cases a.symm.trans d; exact ⟨o, a, ⟨R, b⟩, c, e⟩,
    fun ⟨o, a, ⟨R, b⟩, c, e⟩ => ⟨⟨o, R, ⟨a, b⟩, c⟩, o, R, ⟨a, b⟩, e⟩⟩⟩
end ByteValidator
#print axioms ByteValidator.other_games
