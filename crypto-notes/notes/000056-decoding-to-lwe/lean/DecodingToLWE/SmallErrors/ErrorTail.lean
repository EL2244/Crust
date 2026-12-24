import DecodingToLWE.SmallErrors.BinaryErrors
import Shared.Probability.RandomSubsets

/-! # The errors of the new samples

A new sample will be the sum of `2 z` random equations, so its error is the number of wrong ones among them. This is usually 0,
and has a geometric tail. The paper includes each equation independently; a fixed number of summands does just as well. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Matrix
local prefix:max "#" => Fintype.card

section
variable {M : Type} [Fintype M] {n t : ℕ}

/-- A random set of `n` positions contains a given set at most as often as if they were chosen independently. -/
theorem pr_ones_cover (le : n ≤ #M) (T : Finset M) : ((ones M n).pr fun f => ∀ i ∈ T, f i ≠ 0) ≤ ((n : ℝ) / #M) ^ T.card := by
  obtain ⟨v, binary⟩ := exists_hasOnes le
  have shuffled : ones M n = (fun (π : Equiv.Perm M) i => v (π i)) <$> unif _ := ext_ex fun F => (binary.ex F).symm
  obtain ⟨S, rfl, mem⟩ : ∃ S : Finset M, S.card = n ∧ ∀ i, v i ≠ 0 → i ∈ S := ⟨_, binary.2, by simp⟩
  have sets : (Finset.univ.powersetCard S.card).Nonempty := ⟨S, Finset.mem_powersetCard.2 ⟨S.subset_univ, rfl⟩⟩
  have cover := pr_powersetCard_superset_le sets T.subset_univ
  rw [← law_perm_image, pr_law, ← pr_unif_comp law_inv] at cover
  rw [shuffled, pr_map]
  exact le_trans (pr_mono fun π h i hi => Finset.mem_image.2 ⟨π i, mem _ (h i hi), π.symm_apply_apply i⟩) cover

/-- So the size of its intersection with the support of `e` has a geometric tail. -/
theorem pr_ones_meet (le : n ≤ #M) (e : M → ℤ) (k : ℕ) :
    ((ones M n).pr fun f => k ≤ hammingNorm (f * e)) ≤ (hammingNorm e * ((n : ℝ) / #M)) ^ k := by
  obtain ⟨S, mem, weight⟩ : ∃ S : Finset M, (∀ i, e i ≠ 0 → i ∈ S) ∧ S.card = hammingNorm e := ⟨_, by simp, rfl⟩
  have union := (ones M n).pr_exists_mem_le_card_mul (S.powersetCard k) (p := ((n : ℝ) / #M) ^ k) fun T h =>
    (pr_ones_cover le T).trans_eq (by rw [(Finset.mem_powersetCard.1 h).2])
  refine (pr_mono fun f large => ?_).trans (union.trans ?_)
  · obtain ⟨T, common, size⟩ := Finset.exists_subset_card_eq large
    have both (i) (hi : i ∈ T) : f i ≠ 0 ∧ e i ≠ 0 := by simpa using common hi
    exact ⟨T, Finset.mem_powersetCard.2 ⟨fun i hi => mem i (both i hi).2, size⟩, fun i hi => (both i hi).1⟩
  · rw [mul_pow, Finset.card_powersetCard, weight]
    gcongr
    exact_mod_cast Nat.choose_le_pow _ _

theorem dotProduct_eq_weight {f e : M → ℤ} (hf : HasOnes n f) (he : HasOnes t e) : f ⬝ᵥ e = hammingNorm (f * e) := by
  rw [hammingNorm_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rcases hf.1 i with x | x <;> rcases he.1 i with y | y <;> simp [x, y]

end

namespace Sizes
variable (s : Sizes)

theorem exists_errorVector : ∃ e : s.Equation → ℤ, HasOnes s.weight e :=
  exists_hasOnes (by linarith [s.weight_le, s.maxOnes_le_k, s.k_pos, s.room 0])

/-- Any vector with the right number of errors. It does not matter which, since the equations are shuffled. -/
def errorVector : s.Equation → ℤ := s.exists_errorVector.choose

theorem hasOnes_errorVector : HasOnes s.weight s.errorVector := s.exists_errorVector.choose_spec

/-- **The paper's χ:** the number of errors in `2 z` random equations. -/
def errors : Law ℕ := (fun f => hammingNorm (f * s.errorVector)) <$> ones s.Equation (2 * s.z)

theorem summands_le : 2 * s.z ≤ #s.Equation := by linarith [s.two_z_le_k, s.k_pos, s.room 0]

theorem errors_tail (i : ℕ) : s.errors.pr (i ≤ ·) ≤ ((s.z : ℝ) ^ 17)⁻¹ ^ i :=
  (pr_ones_meet s.summands_le s.errorVector i).trans <|
    pow_le_pow_left₀ (by positivity) (s.few_small_errors (s.hasOnes_errorVector.2.trans_le s.weight_le)) i

theorem errors_eq_dotProduct :
    s.errors.map Nat.cast = inRing (ZMod s.Q) ((· ⬝ᵥ s.errorVector) <$> ones s.Equation (2 * s.z)) := ext_ex fun F => by
  simp only [errors, inRing, ex_map, Law.ex_map]
  exact ex_congr_supp fun f hf => by
    rw [dotProduct_eq_weight (always_hasOnes s.summands_le f hf) s.hasOnes_errorVector, Int.cast_natCast]

end Sizes
end DecodingToLWE.Lines
