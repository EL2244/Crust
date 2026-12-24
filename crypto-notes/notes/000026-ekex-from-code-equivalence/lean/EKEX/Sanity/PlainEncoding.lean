import EKEX.Statements.Sanity
import EKEX.Sessions.Existence
import EKEX.Cost.Codes

/-! # Eve may be given every bit of the messages

The bits of a batch determine its messages, so sending them as they are is admissible. -/

noncomputable section
namespace EKEX
open Complexity

theorem Schedule.faithful_past (S : Schedule) (p : ℕ) [Modulus p] : ∀ r, Faithful (S.Past p r)
  | 0 => (inferInstance : Faithful Unit)
  | r + 1 =>
    have := faithful_past S p r
    have : Faithful (S.Reply r p) := faithful_writtenAs fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa using h
    (inferInstance : Faithful (S.Past p r × S.Offer r p × S.Reply r p))

theorem Parameters.faithful_messages (P : Parameters) (swap : Bool) : Faithful (P.protocol swap).Messages :=
  have := P.schedule.faithful_past 37 P.last
  have : Faithful (Cosets (P.n P.last)) := faithful_writtenAs fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h
  (inferInstance : Faithful (Fin (P.V * 2) → P.View))

theorem plain_encoding_of_short (short : ∀ swap, len (eKEX.protocol swap).Messages ≤ 2 ^ 60) : PlainEncodingAdmissible := fun swap =>
  @exists_plain_implementation _ (eKEX.faithful_messages swap) (by decide : 304 * 2 ≤ 696) (short swap)

end EKEX
