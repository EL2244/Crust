import Vrf.Transparency.Statement.Running
import Vrf.Transparency.Proof.Wrapper
import Vrf.Vole.Quantum.Main
import Vrf.Vole.Complete.Main
/-! The list proof on a running transcript. -/
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
theorem theorem1Running : Theorem1Running := fun F T R J W Wit _ _ z L U e G RG E a B q d h p f r tab cnt => by
  have dooms : U.outer.Dooms L.doom := fun s n _ m _ c x => L.doom_fails s c m x fun t => n (by
    have : ∀ i, ∃ b : F2, algebraMap F2 F.G.K b = (x ∘ .inl) i := fun i => by
      rcases eq_zero_or_one_of_sq_eq_self (f.bits s _ t.1 t.2.1 i) with e | e
      exacts [⟨0, (map_zero _).trans e.symm⟩, ⟨1, (map_one _).trans e.symm⟩]
    choose w hw using this
    obtain ⟨v, -, hv⟩ := r s w (by rwa [show inK _ w = x ∘ .inl from funext hw])
    exact ⟨v, hv⟩)
  refine ((toSystem _ _ _ _ _ _ _ _ _ U.outer False F.t _ L.doom _ G RG E a B q d h dooms tab cnt).2 _
    ((wholeQuantum.1 (wrap F L) _ L.doom p.exact.inj (f.graded p)).1 e)).trans ?_
  rw [mul_comm 3, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (max_le p.round ?_) (sq_nonneg _)
  have s : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast p.seed
  have c : (2 : ℝ) ^ 256 ≤ card F.Com := by exact_mod_cast p.com
  show (card F.Seed : ℝ) / (2 * card F.Com) ≤ _
  rw [s]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left c zero_le_two)).trans (by norm_num)
theorem runningComplete : RunningComplete := fun F _ _ _ _ _ _ _ _ L U e p f =>
  wholeComplete _ _ _ _ _ _ _ (wrap F L).z _ _ _ _ _ _ _ _ _ _ _ _ _ _ p.exact (f.graded p) (.inr ⟨e, rfl⟩) U.honest' U.carries
end Vrf.Transparency
