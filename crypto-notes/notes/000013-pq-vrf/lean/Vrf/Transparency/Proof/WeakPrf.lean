import Vrf.Transparency.Proof.Entries
/-! # Pairs under a key, as entries of the permutation -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {B K : Type} [Fintype B] [AddCommGroup B] [AddCommGroup K] (inn out : K →+ B)

/-- The entry that a pair fixes under the key `k`. -/
def point (k : K) (w : B × B) : B × B := (w.1 + inn k, w.2 - out k)
def Apart (a b : B × B) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2
theorem mean_range (f : K →+ B) (c : B) : mean (unif B) (fun a => ind (a - c ∈ f.range)) ≤ (Nat.card f.range : ℕ) / card B := by
  have : Nonempty B := ⟨0⟩
  rw [← mean_unif_equiv (Equiv.addRight c)]
  simpa using mean_unif_set (f.range : Set B) (Nat.card f.range) (Set.Finite.cast_ncard_eq (Set.toFinite _)).ge
omit [AddCommGroup B] in
theorem ideally_sub (f g : Equiv.Perm B → ℝ) : ideally (fun P => f P - g P) = ideally f - ideally g := by
  simp [ideally, sub_div]
end Vrf.Transparency.Ideal
