import RandomLinearCodes.GeneralBound.Counting
import Shared.LinearAlgebra.Sums

/-!
# A union bound for each partition (Lemma 4.2)

Up to translation, there are about `q^(r k)` flag partitions of dimension `r` with at most `L + 1` points. So for a random
generator matrix, with high probability none has a total potential that exceeds its mean by much more than that factor. The
bounds hold for all these partitions at once, so they can be multiplied over the tree of a list, although the partitions of a
tree are not independent. Neither received words nor agreement patterns enter the union bound.
-/

noncomputable section

open Finset Matrix

namespace RandomLinearCodes

variable {F : Type} [Field F] {k n L : ℕ} {gain μ τ : ℝ}

/-- `Y_P`, the product of the potentials over the columns of the generator matrix. -/
def FlagPartition.totalPotential (P : FlagPartition F k) (gain : ℝ) (G : Matrix (Fin k) (Fin n) F) : ℝ :=
  ∏ i, P.potential gain (Gᵀ i)

theorem FlagPartition.totalPotential_pos (P : FlagPartition F k) (hgain : 0 ≤ gain) (G : Matrix (Fin k) (Fin n) F) :
    0 < P.totalPotential gain G :=
  prod_pos fun _ _ => one_pos.trans_le (P.one_le_potential hgain _)

/-- If the product over a tree is large, then so is one factor, because the dimensions add up to `|S| - 1`. -/
theorem exists_large_partition [Splitting F k] (hgain : 0 ≤ gain) {G : Matrix (Fin k) (Fin n) F} {S : Finset (Fin k → F)}
    (hS : 2 ≤ #S) (h : (τ ^ n) ^ (#S - 1) ≤ ∏ P ∈ tree S, P.totalPotential gain G) :
    ∃ P ∈ tree S, (τ ^ n) ^ P.dim ≤ P.totalPotential gain G := by
  contrapose! h
  rw [← sum_dim, ← prod_pow_eq_pow_sum]
  exact prod_lt_prod_of_nonempty₀ (fun P _ => P.totalPotential_pos hgain G) h
    (nonempty_of_sum_ne_zero ((sum_dim S).trans_ne (by omega)))

variable [Fintype F]

/-- Markov's inequality for one partition. The columns are independent. -/
theorem FlagPartition.pr_large_le (P : FlagPartition F k) (hgain : 0 ≤ gain) (hτ : 0 < τ)
    (mean : (unif (Fin k → F)).ex (P.potential gain) ≤ μ ^ P.dim) :
    ((unif (Matrix (Fin k) (Fin n) F)).pr fun G => (τ ^ n) ^ P.dim ≤ P.totalPotential gain G) ≤ ((μ / τ) ^ n) ^ P.dim := by
  let columns : Matrix (Fin k) (Fin n) F ≃ (Fin n → Fin k → F) := Equiv.piComm fun _ _ => F
  have total : (unif (Matrix (Fin k) (Fin n) F)).ex (P.totalPotential gain) ≤ (μ ^ n) ^ P.dim :=
    calc _ = (unif (Fin n → Fin k → F)).ex fun g => ∏ i, P.potential gain (g i) :=
          ex_unif_equiv columns fun g => ∏ i, P.potential gain (g i)
      _ = (unif (Fin k → F)).ex (P.potential gain) ^ n := by
          rw [ex_unif_prod fun _ => P.potential gain, prod_const, card_univ, Fintype.card_fin]
      _ ≤ (μ ^ P.dim) ^ n :=
          pow_le_pow_left₀ (Law.ex_nonneg _ _ fun g => zero_le_one.trans (P.one_le_potential hgain g)) mean n
      _ = _ := pow_right_comm _ _ _
  have pos := pow_pos (pow_pos hτ n) P.dim
  rw [div_pow, div_pow]
  exact (Law.pr_ge_le _ (fun G => (P.totalPotential_pos hgain G).le) pos).trans (div_le_div_of_nonneg_right total pos.le)

variable [DecidableEq F]

/-- **Lemma 4.2.** If every potential has mean at most `μ^dim`, then except with probability at most `q^(k+L) (μ/τ)ⁿ`,
every list `S` of between `2` and `L + 1` messages has `∏ Y_P < τ^((|S| - 1) n)`. -/
theorem union_bound [Splitting F k] (hL : 1 ≤ L) (hgain : 0 ≤ gain) (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (mean : ∀ P : FlagPartition F k, (unif (Fin k → F)).ex (P.potential gain) ≤ μ ^ P.dim) :
    ((unif (Matrix (Fin k) (Fin n) F)).pr fun G => ∃ S : Finset (Fin k → F), 2 ≤ #S ∧ #S ≤ L + 1 ∧
      (τ ^ n) ^ (#S - 1) ≤ ∏ P ∈ tree S, P.totalPotential gain G) ≤ (Fintype.card F : ℝ) ^ (k + L) * (μ / τ) ^ n := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have ratio : 0 ≤ (μ / τ) ^ n := by positivity
  let β := (Fintype.card F : ℝ) ^ (k + (L - 1)) * (μ / τ) ^ n
  have hβ : 0 ≤ β := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ratio
  suffices h : _ ≤ 2 * β by
    rw [show k + L = k + (L - 1) + 1 by omega, pow_succ', mul_assoc]
    exact le_trans h (mul_le_mul_of_nonneg_right hq hβ)
  obtain large | small := lt_or_ge (1 / 2) β
  · exact (Law.pr_le_one _ _).trans (by linarith)
  let Large (r : ℕ) (G : Matrix (Fin k) (Fin n) F) := ∃ P : Centered F k r L, (τ ^ n) ^ P.1.dim ≤ P.1.totalPotential gain G
  have each_dimension (r : ℕ) (hr : 1 ≤ r) : (unif _).pr (Large r) ≤ β ^ r :=
    calc _ ≤ Fintype.card (Centered F k r L) * ((μ / τ) ^ n) ^ r :=
          Law.pr_exists_le_card_mul_const _ fun P => (P.1.pr_large_le hgain hτ (mean P)).trans_eq (by rw [P.2.2.1])
      _ ≤ β ^ r := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_centered_le hr) (pow_nonneg ratio r)
  calc _ ≤ (unif _).pr fun G => ∃ r ∈ Icc 1 L, Large r G := Law.pr_mono _ fun G ⟨S, two, hS, large⟩ => by
        obtain ⟨P, hP, large⟩ := exists_large_partition hgain two large
        have size : #P.points ≤ L + 1 := (card_le_card (points_subset_of_mem_tree hP)).trans hS
        refine ⟨P.dim, mem_Icc.2 ⟨P.dim_pos, Nat.le_of_lt_succ (P.dim_lt_card.trans_le size)⟩,
          ⟨P.centered, sub_self _, rfl, card_image_le.trans size⟩, ?_⟩
        simpa only [FlagPartition.totalPotential, P.potential_centered] using large
    _ ≤ ∑ r ∈ Icc 1 L, β ^ r :=
        (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun r hr => each_dimension r (mem_Icc.1 hr).1)
    _ ≤ 2 * β := by simpa using Real.sum_pow_le_two_mul_pow (s := Icc 1 L) hβ small fun r hr => (mem_Icc.1 hr).1

end RandomLinearCodes
