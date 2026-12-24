import Vrf.Symmetric.Sets.Proof.Hide
/-! # Pins for the joint system -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Classical Common Vole Vole.Cipher
/-- At the numbers of one set the error is that of Theorem C. A salt of any set marks its statement, and no other point does.
Two sets read one answer for the coins and one for a counter, and different answers for their salts. A plan answers the
counters under its own digest only. -/
def Pins : Prop := (∀ P ν q n, setsErr (keys P) (nvHide P) (faker P).stuck ν q n = hideErr₂ P ν q n) ∧ ∀ (F : Sets) (a b : F.I),
  (∀ s, F.wary.salted (spot a (.inl (.salt s))) = [s]) ∧ (∀ σ δ, F.wary.salted (spot a (.inl (.coins σ δ))) = []) ∧
  (∀ σ δ, spot a (.inl (.coins σ δ)) = spot b (.inl (.coins σ δ))) ∧ (∀ h i, spot a (.inl (.delta h i)) = spot b (.inl (.delta h i))) ∧
  (∀ c, spot a (.inr c) = spot b (.inr c)) ∧ (∀ s, a ≠ b → spot a (.inl (.salt s)) ≠ spot b (.inl (.salt s))) ∧
  ∀ (m : Kept a) h i, install m (.inl (.delta h i)) = if h = m.h then some (m.plan.2 i) else none
theorem pins : Pins := ⟨fun _ _ _ _ => rfl, fun _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
  fun _ n e => n (Pt.salt.inj (Sum.inl.inj e)).1, fun _ _ _ => rfl⟩⟩
end Vrf.Symmetric.Sets
