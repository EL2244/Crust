import Shared.Probability.Entropy.Shearer
import Shared.Probability.Distance
import Shared.Probability.Duality.Minimax

/-!
# Flat sources

A law with no mass above `1 / K` is a mixture of uniform laws on sets of size `K`. Against any one test, the `K` points
on which the test is largest do at least as well as the law, and the minimax theorem turns this into a mixture.
-/

noncomputable section

namespace Law

variable {α : Type*} (μ : Law α) {K : ℕ}

theorem exists_flat_ex_le (pos : 0 < K) (h : ∀ a, μ.mass a ≤ 1 / K) (φ : α → ℝ) :
    ∃ (S : Finset α) (hS : S.Nonempty), S ⊆ μ.support ∧ S.card = K ∧ μ.ex φ ≤ (unifOn S hS).ex φ := by
  classical
  have large : K ≤ μ.support.card := by
    have := Finset.sum_le_card_nsmul μ.support μ.mass _ fun a _ => h a
    rwa [sum_support_mass, nsmul_eq_mul, mul_one_div, one_le_div (Nat.cast_pos.2 pos), Nat.cast_le] at this
  obtain ⟨S, sub, rfl, top⟩ := μ.support.exists_subset_largest φ large
  have hS := Finset.card_pos.1 pos
  obtain ⟨m, hm, least⟩ := S.exists_min_image φ hS
  refine ⟨S, hS, sub, rfl, ?_⟩
  suffices (μ.ex fun a => φ a - φ m) ≤ (unifOn S hS).ex fun a => φ a - φ m by
    simpa only [ex_sub, ex_const, sub_le_sub_iff_right] using this
  rw [μ.ex_eq_sum_support, (unifOn S hS).ex_eq_sum_of_subset (s := μ.support) (by rwa [support_unifOn])]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [mass_unifOn]
  split_ifs with mem
  · exact mul_le_mul_of_nonneg_right (h a) (sub_nonneg.2 (least a mem))
  · exact mul_le_mul_of_nonpos_right (μ.mass_nonneg a) (sub_nonpos.2 (top m hm a ha mem))

/-- The decomposition of Chor and Goldreich. -/
theorem exists_flat_mixture (pos : 0 < K) (h : ∀ a, μ.mass a ≤ 1 / K) :
    ∃ ρ : Law {S : Finset α // S.Nonempty ∧ S ⊆ μ.support ∧ S.card = K}, μ = ρ.bind fun S => unifOn S.1 S.2.1 := by
  let Flat := {S : Finset α // S.Nonempty ∧ S ⊆ μ.support ∧ S.card = K}
  have best (φ : α → ℝ) : ∃ S : Flat, μ.ex φ ≤ (unifOn S.1 S.2.1).ex φ := by
    obtain ⟨S, hS, sub, card, le⟩ := μ.exists_flat_ex_le pos h φ
    exact ⟨⟨S, hS, sub, card⟩, le⟩
  have : Nonempty Flat := ⟨(best 0).choose⟩
  have : Finite Flat := Finite.of_injective (fun S => (⟨S.1, Finset.mem_powerset.2 S.2.2.1⟩ : μ.support.powerset))
    fun _ _ e => Subtype.ext (Subtype.mk.inj e)
  have meet (ν ν' : Law α) : ν.ex ν'.mass = ν'.ex ν.mass := by
    refine (ν.ex_comm ν' _).trans (ν'.ex_congr fun a => ?_)
    exact ν.pr_congr (E := (a = ·)) fun _ => eq_comm
  obtain ⟨ρ, hρ⟩ := minimax_le (v := 0) (fun a (S : Flat) => (unifOn S.1 S.2.1).mass a - μ.mass a) fun ν =>
    (best ν.mass).imp fun S le => by rwa [ex_sub, sub_nonneg, meet ν, meet ν]
  refine ⟨ρ, statDist_eq_zero_iff.1 ?_⟩
  have none (a : α) : ¬(ρ.bind fun S => unifOn S.1 S.2.1).mass a < μ.mass a := by
    simpa only [ex_sub, ex_const, sub_nonneg, not_lt, mass_bind] using hρ a
  rw [statDist_eq_pr_sub_pr, pr_eq_zero _ none, pr_eq_zero _ none, sub_self]

end Law
