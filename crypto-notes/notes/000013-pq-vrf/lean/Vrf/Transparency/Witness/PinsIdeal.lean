import Vrf.Transparency.Main.IdealCipher
/-! # Pin of the ideal cipher -/
noncomputable section
namespace Vrf.Transparency
open Common Vrf.Core
/-- The ideal cipher is called under the named key, in both directions. -/
theorem Block.fixing_pin {B K : Type} (E : K → Equiv.Perm B) (k : K) (x : B) :
    Block.fixing (Q := Empty) (A := fun _ => Unit) E (call (Sum.inl (k, true, x))) = pure (E k x) ∧
    Block.fixing (Q := Empty) (A := fun _ => Unit) E (call (Sum.inl (k, false, x))) = pure ((E k).symm x) := ⟨rfl, rfl⟩
end Vrf.Transparency
