import EarlyWarning.Background.RandomCode
import Shared.Probability.RandomSubsets

/-!
# The support of an error vector

The distribution `χ` does not change when positions are permuted and entries are scaled. So given its weight, the
support of a sample is a uniform set. The weight is a Markov chain as errors are added.
-/

noncomputable section
namespace EarlyWarning.Failure
open Finset

/-- The length of the code. -/
@[irreducible] def n : ℕ := 65536

theorem n_eq : n = 65536 := by unfold n; rfl

theorem card_position_eq : Fintype.card Position = n := card_position.trans n_eq.symm

theorem card_supp_le_n (f : ErrorVector) : #(supp f) ≤ n := card_position_eq ▸ card_le_univ _

theorem card_supp_le {v : ℕ} {f : ErrorVector} (h : f ∈ (χ v).support) : #(supp f) ≤ v :=
  (card_supp f).trans_le (hammingNorm_le_of_mem_support h)

theorem supp_smul {a : 𝔽} (ha : a ≠ 0) (f : ErrorVector) : supp (a • f) = supp f := by
  ext i
  simp [ha]

theorem ex_χ_smul {a : 𝔽} (ha : a ≠ 0) (v : ℕ) (φ : ErrorVector → ℝ) : ((χ v).ex fun f => φ (a • f)) = (χ v).ex φ :=
  congrArg (·.ex φ) (χ_map_monomial (.refl _) (fun _ => ha) v)

/-! ## The overlap with a given set -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of elements that `S` shares with a uniform set of the same size as `T`. -/
def overlap (S T : Finset ι) : Law ℕ := law fun σ : Equiv.Perm ι => #(S ∩ T.image σ)

/-- The overlap is hypergeometric. -/
theorem mass_overlap (S T : Finset ι) {o : ℕ} (le : o ≤ #T) :
    (overlap S T).mass o = (#S).choose o * (Fintype.card ι - #S).choose (#T - o) / (Fintype.card ι).choose #T := by
  have some : ((univ : Finset ι).powersetCard #T).Nonempty := powersetCard_nonempty.2 (card_le_univ T)
  rw [← card_univ, ← pr_powersetCard_inter_eq some (subset_univ S) le, ← law_perm_image]
  simp only [overlap, Law.mass_def, pr_law, inter_comm S]

end

theorem ex_overlap (v : ℕ) (S : Finset Position) (φ : ℕ → ℕ → ℝ) :
    ((χ v).ex fun f => φ #(supp f) #(S ∩ supp f)) = (χ v).ex fun f => (overlap S (supp f)).ex (φ #(supp f)) := by
  simp only [overlap, ex_law]
  rw [Law.ex_comm, ← (unif (Equiv.Perm Position)).ex_const ((χ v).ex fun f => φ #(supp f) #(S ∩ supp f))]
  refine Law.ex_congr _ fun σ => ?_
  conv_lhs => rw [← χ_map_monomial σ.symm (fun _ => one_ne_zero) v, Law.ex_map]
  refine Law.ex_congr _ fun f => ?_
  have : (supp fun i => 1 * f (σ.symm i)) = (supp f).image σ := by
    ext i
    rw [mem_supp, one_mul, mem_image]
    exact ⟨fun h => ⟨_, mem_supp.2 h, σ.apply_symm_apply i⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩
  rw [this, card_image_of_injective _ σ.injective]

/-! ## The weight -/

/-- An error at a new position adds one to the weight unless its value is zero. An error at an old position leaves the
weight as it is, unless it cancels the entry there. -/
theorem ex_weight_add_error (e : ErrorVector) (φ : ℕ → ℝ) {w : ℕ} (hw : #(supp e) = w) :
    n * q * ((unif Error).ex fun a => φ #(supp (Pi.single a.1 a.2 + e))) =
      (n - w) * (q - 1) * φ (w + 1) + (n - w + w * (q - 1)) * φ w + w * φ (w - 1) := by
  have changed (i : Position) (a : 𝔽) :
      supp (Pi.single i a + e) = if a = -e i then (supp e).erase i else insert i (supp e) := by
    ext j
    by_cases hj : j = i <;> split_ifs with h <;> simp [hj, h, add_eq_zero_iff_eq_neg]
  have at_position (i : Position) : ((unif 𝔽).ex fun a => φ #(supp (Pi.single i a + e))) =
      if i ∈ supp e then 1 / q * φ (w - 1) + (1 - 1 / q) * φ w else 1 / q * φ w + (1 - 1 / q) * φ (w + 1) := by
    simp only [changed, apply_ite fun S : Finset Position => φ #S]
    rw [Law.ex_ite, pr_unif_eq, card_field]
    split_ifs with h
    · rw [card_erase_of_mem h, insert_eq_of_mem h, hw]
    · rw [erase_eq_of_notMem h, card_insert_of_notMem h, hw]
  rw [ex_unif_pair]
  simp only [at_position]
  rw [Law.ex_ite, pr_unif_mem, hw, card_position_eq]
  simp only [n_eq, q_eq]
  push_cast
  ring

end EarlyWarning.Failure
