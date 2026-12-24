import Vrf.Vole.Aes.Proof.Numbers
import Vrf.Vole.Aes.Proof.InUse
import Vrf.Vole.Aes.Witness.Broken
/-! # The AES trees are sound for an ideal cipher: the theorems -/
namespace Vrf.Vole.Aes.Main
theorem count : Count := Aes.count
theorem crate : Crate := Aes.crate
theorem sets : Sets := Aes.sets
theorem quick : Quick := Aes.quick
theorem edge : Edge := Aes.edge
theorem inUse : InUse := Aes.inUse
theorem used : Used := fun P _ _ _ _ ok s c h => Aes.inUse P _ _ ok (h P.G s _ c)
theorem facts : Facts := fun _ A _ _ _ _ _ _ _ _ p _ _ H hq one => by
  have hp : 0 ≤ p := by_contra fun n => by nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card A)) (not_le.1 n).le]
  exact ⟨fun _ => fact1 H hq, fun _ _ => ⟨fun a => ⟨row_twig_three H hp a, row_twig_four H a⟩,
    fun a => ⟨row_two_two H a, row_two_three H hp a⟩, row_three_two H⟩, fun _ hπ _ d => ⟨fact3_uniform H hp one hπ _ d,
    fun _ n l => ⟨fact3_two H hp one hπ n l d, fact3_given H hp one hπ n l d, fun _ n₁ n₂ l' => fact3_three H hp one hπ n n₁ n₂ l l' d⟩⟩⟩
theorem lemmaB : LemmaB := fun _ _ _ _ _ _ _ _ => ⟨fun _ _ o a b c => Form.opens_le_usual o a c b, Form.opens_le_wide⟩
end Vrf.Vole.Aes.Main
