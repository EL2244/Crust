import ConstantDepthEncryption.Scheme.Bias
import Shared.LinearAlgebra.Estimates

/-!
# Shares that an OR puts together (Lemma 6.1)

To share a bit, the dealer draws a bias and tosses one coin with that bias for each share. The joint law of any `δ` coins depends
only on the first `δ` moments of the bias, and those do not depend on the bit. Yet the bias is nearly always zero for a 0 and
never zero for a 1, so the OR of all the shares is nearly always the bit.
-/

noncomputable section

namespace ConstantDepthEncryption

open Finset Polynomial

/-- The law `ϱ^σ` of the shares of the bit `σ`, one for each element of `ι`. The dealer draws a bias and tosses coins with it. -/
def orSharing (δ : ℕ) (α : ℝ) (ι : Type) [Finite ι] (σ : Bool) : Law (ι → Bool) :=
  (bias δ α σ).bind fun θ => (coin (θ / δ ^ 2)).iid ι

variable {δ : ℕ} {α : ℝ} {ι : Type} [Finite ι]

private theorem mass_orSharing {κ : Type} [Fintype κ] (pos : 0 < δ) (hα : α ∈ Set.Ioc 0 (1 / 2)) (σ : Bool) (s : κ → Bool) :
    (orSharing δ α κ σ).mass s = (bias δ α σ).ex fun θ => ∏ x, if s x then θ / δ ^ 2 else 1 - θ / δ ^ 2 := by
  rw [orSharing, Law.mass_bind]
  refine Law.ex_congr_support _ fun θ mem => ?_
  obtain ⟨nonneg, le⟩ : 0 ≤ θ ∧ θ ≤ δ ^ 2 := by
    rcases zero_or_mem_of_mem_bias hα pos mem with rfl | ⟨ge, le⟩
    exacts [⟨le_rfl, by positivity⟩, ⟨hα.1.le.trans ge, le⟩]
  rw [Law.mass_pi]
  exact prod_congr rfl fun x _ => mass_coin (by positivity) ((div_le_one (by positivity)).2 le) _

/-- **Lemma 6.1.** Any `δ` shares reveal nothing. -/
theorem orSharing_private (pos : 0 < δ) (hα : α ∈ Set.Ioc 0 (1 / 2)) {S : Finset ι} (few : S.card ≤ δ) (σ σ' : Bool) :
    ((orSharing δ α ι σ).map fun s (x : S) => s x) = (orSharing δ α ι σ').map fun s (x : S) => s x := by
  have marginal (σ : Bool) : ((orSharing δ α ι σ).map fun s (x : S) => s x) = orSharing δ α S σ := by
    rw [orSharing, Law.bind_map]
    exact Law.bind_congr _ fun θ => Law.pi_map_comp _ Subtype.val_injective
  rw [marginal, marginal]
  refine Law.ext_mass fun s => ?_
  -- The probability of `s` is a polynomial of degree at most `δ` in the bias.
  let heads : ℝ[X] := C ((δ : ℝ) ^ 2)⁻¹ * X
  have linear (b : Bool) : (if b then heads else 1 - heads).natDegree ≤ 1 := by
    have : heads.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    cases b
    exacts [(natDegree_sub_le _ _).trans (max_le (by simp) this), this]
  have degree : (∏ x, if s x then heads else 1 - heads).natDegree ≤ δ :=
    (natDegree_prod_le _ _).trans ((sum_le_sum fun x _ => linear (s x)).trans (by simpa using few))
  rw [mass_orSharing pos hα, mass_orSharing pos hα]
  simpa only [eval_prod, apply_ite (eval _), heads, eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_eq_div]
    using bias_moments hα degree σ σ'

/-- **Lemma 6.1.** A sharing of 0 seldom misfires. -/
theorem le_mass_orSharing_false (hα : α ∈ Set.Ioc 0 (1 / 2)) : 1 - 7 * α ≤ (orSharing δ α ι false).mass fun _ => false := by
  classical
  rw [orSharing, Law.mass_bind]
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.mass_nonneg _ _) 0)
  simpa [Law.iid, Law.mass_pure] using le_mass_bias_false (δ := δ) hα

/-- **Lemma 6.1.** If there are many shares, a sharing of 1 is seldom all zeros. -/
theorem mass_orSharing_true_le (pos : 0 < δ) (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    (orSharing δ α ι true).mass (fun _ => false) ≤ Real.exp (-(Nat.card ι * (α / δ ^ 2))) := by
  have := Fintype.ofFinite ι
  rw [mass_orSharing pos hα]
  refine Law.ex_le_const_support _ fun θ mem => ?_
  obtain rfl | ⟨ge, le⟩ := zero_or_mem_of_mem_bias hα pos mem
  · exact absurd (mass_bias_true hα) (Law.mem_support.1 mem)
  calc _ = (1 - θ / δ ^ 2) ^ Nat.card ι := by simp
    _ ≤ Real.exp (-(Nat.card ι * (θ / δ ^ 2))) := Real.one_sub_pow_le_exp_neg_mul ((div_le_one (by positivity)).2 le) _
    _ ≤ _ := by gcongr

end ConstantDepthEncryption
