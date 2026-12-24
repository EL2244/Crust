import OneInstance.Counting.Multinomial
import OneInstance.Solver.SecretVectors
import OneInstance.Solver.Solver
import Shared.Probability.Concentration.Binomial

/-!
# Padding gives the right counts (Section 2.2, and Step 2 of the proof)

If no count of the secret and the noise is already too large, then one padding supplies exactly the missing entries. The
probability of this is a finite sum of multinomial probabilities, which the kernel evaluates exactly.
-/

namespace OneInstance
open Finset

/-- The absolute value of the entry `heads - η`, for a number of heads from `0` to `2η`. -/
def entrySize (η heads : ℕ) : Fin (η + 1) := ⟨min η (heads.dist η), by omega⟩

/-- How many of the `4 ^ η` outcomes of the coin tosses give an entry of absolute value `b`. -/
def sizeWeight (η : ℕ) (b : Fin (η + 1)) : ℕ :=
  ∑ heads ∈ range (2 * η + 1), if entrySize η heads = b then (2 * η).choose heads else 0

theorem entry_eq_signed_size {η heads : ℕ} (possible : heads ≤ 2 * η) :
    (heads : Zq) - η = ((entrySize η heads).val : Zq) ∨ (heads : Zq) - η = -((entrySize η heads).val : Zq) := by
  rcases le_total η heads with many | few
  · left
    rw [show (entrySize η heads).val = heads - η by simp only [entrySize, Nat.dist]; omega, Nat.cast_sub many]
  · right
    rw [show (entrySize η heads).val = η - heads by simp only [entrySize, Nat.dist]; omega, Nat.cast_sub few, neg_sub]

theorem mass_entrySize (η : ℕ) (b : Fin (η + 1)) :
    ((binomial (2 * η) (1 / 2)).map (entrySize η)).mass b = sizeWeight η b / (2 ^ (2 * η) : ℕ) := by
  rw [Law.mass_map, Law.pr_eq, ex_binomial (by norm_num) (by norm_num), sizeWeight, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun heads possible => ?_
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 possible))]
  split_ifs <;> simp [div_eq_mul_inv]

namespace Layout
variable {P : Parameters} (K : Layout P)

/-- If at most `t b` entries of the secret and the noise have absolute value `b`, for every `b`, then some padding fits. -/
theorem fits_of_counts_le (listed : P ∈ sets) (heads : Fin P.n₀ ⊕ Fin P.r₀ → ℕ) (possible : ∀ i, heads i ≤ 2 * P.η)
    (few : ∀ b, counts (fun i => entrySize P.η (heads i)) b ≤ P.t b) :
    K.Fits (fun j => (heads (.inl j) : Zq) - P.η) (fun i => (heads (.inr i) : Zq) - P.η) := by
  obtain ⟨f, -, nondecreasing, missing⟩ :=
    exists_nondecreasing (N := K.pad) (fun b => P.t b - counts (fun i => entrySize P.η (heads i)) b) (by
      rw [sum_tsub_distrib _ fun b _ => few b, Parameters.sum_t listed, sum_counts, K.columns_eq]
      simp)
  refine ⟨fun i => ((f i).val : Zq), ?_, Parameters.mem_Ω_of_counts listed
    (fun i => Sum.elim (fun i => entrySize P.η (heads i)) f (K.columns i)) (funext fun b => ?_) fun i => ?_⟩
  · simp only [paddings, mem_image, mem_filter]
    exact ⟨f, ⟨mem_univ _, nondecreasing⟩, rfl⟩
  · rw [counts_reorder (Sum.elim _ f), counts_append, missing]
    exact Nat.add_sub_cancel' (few b)
  · simp only [solution, Function.comp_apply]
    rcases K.columns i with (j | j) | j
    exacts [entry_eq_signed_size (possible _), entry_eq_signed_size (possible _), .inl rfl]

/-- So some padding fits with at least the probability that no count is too large. -/
theorem pr_counts_le_fitProb (listed : P ∈ sets) :
    ((((binomial (2 * P.η) (1 / 2)).map (entrySize P.η)).iid (Fin P.n₀ ⊕ Fin P.r₀)).pr fun x => ∀ b, counts x b ≤ P.t b)
      ≤ K.fitProb := by
  rw [Law.iid, Law.pi_map, Law.pr_map]
  refine (Law.pr_mono_support _ fun heads drawn =>
    K.fits_of_counts_le listed heads fun i => le_of_mem_support_binomial (Law.mem_support_pi.1 drawn i)).trans_eq ?_
  rw [Law.pi_sumElim]
  simp only [fitProb, Parameters.lwe, centredBinomial, Law.iid, Law.pi_map, Law.pr_prod, Law.pr_bind, Law.pr_map,
    Law.ex_map, Sum.elim_inl, Sum.elim_inr]

/-- The bound `θ / 10⁵` follows from one inequality between natural numbers. -/
theorem le_fitProb (listed : P ∈ sets) (θ : ℕ) (room : ∀ b, K.pad ≤ P.t b)
    (evaluated : θ * ((∏ b, (P.t b).factorial) * (2 ^ (2 * P.η)) ^ (P.n₀ + P.r₀))
      ≤ shortfallSum (sizeWeight P.η) P.t (P.n₀ + P.r₀) K.pad * 100000) : (θ : ℝ) / 100000 ≤ K.fitProb := by
  refine le_trans ?_ ((shortfallSum_le_pr (N := P.n₀ + P.r₀) _ (mass_entrySize P.η) (by simp)
    ((Parameters.sum_t listed).trans K.columns_eq) room).trans (K.pr_counts_le_fitProb listed))
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 (Nat.mul_pos (prod_pos fun b _ => Nat.factorial_pos _) (by positivity)))]
  exact_mod_cast evaluated

end Layout

set_option maxRecDepth 100000

theorem padding_fits₁ : 0.56736 ≤ layout₁.fitProb :=
  le_trans (by norm_num) (layout₁.le_fitProb (by simp [sets]) 56736 (by decide +kernel) (by decide +kernel))

theorem padding_fits₂ : 0.56543 ≤ layout₂.fitProb :=
  le_trans (by norm_num) (layout₂.le_fitProb (by simp [sets]) 56543 (by decide +kernel) (by decide +kernel))

theorem padding_fits₃ : 0.57297 ≤ layout₃.fitProb :=
  le_trans (by norm_num) (layout₃.le_fitProb (by simp [sets]) 57297 (by decide +kernel) (by decide +kernel))

end OneInstance
