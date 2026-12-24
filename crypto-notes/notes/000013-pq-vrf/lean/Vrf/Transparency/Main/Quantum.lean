import Vrf.Transparency.Proof.Wrapper
import Vrf.Vole.Quantum.Main
/-! Soundness of the list proof against quantum queries. -/
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
theorem theorem1Quantum : Theorem1Quantum := fun F T R J W Wit _ _ z L U G RG E a B q d h p f r tab cnt => by
  have dooms : U.outer.Dooms L.doom := fun s n _ m _ c x => L.doom_fails s c m x fun t => n (by
    have : ∀ i, ∃ b : F2, algebraMap F2 F.G.K b = (x ∘ .inl) i := fun i => by
      have := f.bits s _ t.1 t.2.1 i
      rcases eq_zero_or_one_of_sq_eq_self this with e | e
      exacts [⟨0, (map_zero _).trans e.symm⟩, ⟨1, (map_one _).trans e.symm⟩]
    choose w hw using this
    obtain ⟨v, -, hv⟩ := r s w (by rwa [show inK _ w = x ∘ .inl from funext hw])
    exact ⟨v, hv⟩)
  have := (toSystem _ _ _ _ _ _ _ _ (wrap F L).faker U.outer (wrap F L).co.once F.t _ L.doom _ G RG E a B q d h dooms tab cnt).2 _
    ((wholeQuantum.1 (wrap F L) _ L.doom p.exact.inj (f.graded p)).2 (2 ^ 256) (by positivity) (.inl rfl) (by exact_mod_cast p.digest))
  refine this.trans (add_le_add ?_ ?_)
  · have s : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast p.seed
    have c : (2 : ℝ) ^ 256 ≤ card F.Com := by exact_mod_cast p.com
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    show (card F.Seed : ℝ) / (2 * card F.Com) ≤ _
    rw [s]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left c zero_le_two)).trans (by norm_num)
  · have := p.round (L := L)
    have w : 0 ≤ work (wrap F L).S L.rel q d h := sq_nonneg _
    unfold Select.chainBound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt this) _) 2) (by positivity)
theorem quantumFigure : QuantumFigure := fun W r h0 hr => by
  have J : ((r + 4 : ℕ) : ℝ) ≤ 1062 := by exact_mod_cast Nat.add_le_add_right hr 4
  have key : ∀ s : ℝ, 0 ≤ s → W ≤ s ^ 2 → W ≤ 2 ^ 117 → Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4) ≤
      1.003 * W * (1.7321 / 2 ^ 64 + 1062 * s / 2 ^ 128) ^ 2 := fun s hs a b => by
    have x : 8 * W ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 19 := by
      calc 8 * W ^ 2 / 2 ^ 256 ≤ 8 * (2 ^ 117) ^ 2 / 2 ^ 256 := by gcongr
        _ = _ := by norm_num
    have e : (1 + 8 * W ^ 2 / 2 ^ 256) ^ (r + 4) ≤ 1.003 := by
      calc (1 + 8 * W ^ 2 / 2 ^ 256) ^ (r + 4) ≤ Real.exp (1 / 2 ^ 19) ^ (r + 4) := by
            gcongr; linarith [Real.add_one_le_exp (1 / 2 ^ 19 : ℝ)]
        _ = Real.exp ((r + 4 : ℕ) * (1 / 2 ^ 19)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (1062 * (1 / 2 ^ 19)) := by gcongr
        _ ≤ 1 / (1 - 1062 * (1 / 2 ^ 19)) := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
        _ ≤ 1.003 := by norm_num
    have m : √(2 ^ 256 : ℝ) = 2 ^ 128 := by rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have u : √(3 / 2 ^ 128 : ℝ) ≤ 1.7321 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have v : √W ≤ s := Real.sqrt_le_iff.2 ⟨hs, a⟩
    unfold Select.chainBound
    rw [m]; gcongr
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key (1.4143 * 2 ^ 58) (by positivity) (h.trans (by norm_num)) h
    refine (add_le_add_right this _).trans ?_
    calc W / 2 ^ 129 + 1.003 * W * _ ≤ 2 ^ 117 / 2 ^ 129 + 1.003 * 2 ^ 117 * (1.7321 / 2 ^ 64 + 1062 * (1.4143 * 2 ^ 58) / 2 ^ 128) ^ 2 := by
          gcongr
      _ ≤ 1 / 2 := by norm_num
  · have := key (2 ^ 50) (by positivity) (h.trans (by norm_num)) (h.trans (by norm_num))
    refine (add_le_add_right this _).trans ?_
    have c : (1 / 2 ^ 129 + 1.003 * (1.7321 / 2 ^ 64 + 1062 * 2 ^ 50 / 2 ^ 128) ^ 2 : ℝ) ≤ 4 / 2 ^ 128 := by norm_num
    calc _ = W * (1 / 2 ^ 129 + 1.003 * (1.7321 / 2 ^ 64 + 1062 * 2 ^ 50 / 2 ^ 128) ^ 2) := by ring
      _ ≤ W * (4 / 2 ^ 128) := by gcongr
      _ = _ := by ring
end Vrf.Transparency
