import SemiHonest.Deterministic
import SemiHonest.Short

/-!
# The oracle is removed under the weaker hypothesis
-/

namespace SemiHonest
open Cryptography Shared

theorem interaction_does_not_help : InteractionDoesNotHelp := by
  refine ⟨fun _ _ _ _ _ _ _ _ => .of_secure, fun X Y OA OB => ⟨fun fA fB hX hY ⟨P, cost, secure⟩ => ?_, fun F hX hY ⟨P, cost, secure⟩ => ?_⟩⟩
  · refine never_if_deterministic X Y OA OB fA fB hX hY ⟨P, cost, fun T hT => ?_⟩
    obtain ⟨δ, small, secure⟩ := secure T hT
    exact ⟨fun κ => 3 * δ κ, by simpa using small.poly_mul (.const 3), fun κ => (secure κ).toSecure⟩
  · obtain ⟨Q, δ, small, h⟩ := Interactive.short_inputs hX hY cost secure
    exact ⟨Q, δ, cost.1.mono fun κ => (h κ).2.1.le, small, fun κ => ⟨(h κ).1, (h κ).2.2⟩⟩

end SemiHonest
