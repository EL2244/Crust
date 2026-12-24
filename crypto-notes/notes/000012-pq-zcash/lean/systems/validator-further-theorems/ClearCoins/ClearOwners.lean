import ClearCoins.Proofs.ByteParts
import ClearCoins.Proofs.GrabGame
import Authority.Main
import Acceptance.WalletRows.Payer
/-! Owners of clear coins: the theorem. -/
namespace ByteValidator
theorem owned : Owned theZ := (partsI theP).elim fun R => gameI ((mkZ theP).via Raws.of) (R.via _)
  (fun _ _ h c x r bs => RealCalls.allU (fun p _ o _ => by rw [h p o]) c (Raws.of x) r bs) devOf_Z
  (link_of _ fun c x r g bs _ e => let ⟨a, u, v⟩ := (plain theP).2 c x r g bs (Option.ne_none_iff_exists'.2 ⟨_, e⟩); ⟨_, a, rfl, u, v.symm⟩) fun _ _ _ _ _ => evenU
end ByteValidator
#print axioms ByteValidator.owned
