import Hiding.Code.GroupProver
import Hiding.Proofs.FastCore
import Hiding.Proofs.HidesJoin
import Hiding.Proofs.LaxParts
import Hiding.Proofs.BuiltProverRare
import Hiding.Proofs.ReleasePasses
import Hiding.Proofs.ApprovalPass
/-! Hides, for any closer. -/
namespace ByteValidator
theorem hides (cl) : Hides (W := theZ) (mkB cl) :=
  have b : Mk.Is (mkB cl) := ⟨Mk.coreF_eq, Mk.simF_eq, fun _ _ => id, rfl, rfl⟩
  have p : ∀ n, n = 1 ∨ n = 4 → Pass (W := theZ) (mkB cl) n := fun n h => ⟨fun c fl J L g y G _ => passG b (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by omega) c fl J L g y G,
    Mk.pass_a b (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) h⟩
  hides_of (lax_all (mkB cl) rfl) (Mk.rare_is b) (p 1 (.inl rfl)) (p 4 (.inr rfl)) (Mk.same23 b)
end ByteValidator
#print axioms ByteValidator.hides
