import RandomWiring.RandomMatrix.Cipher
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.RankNormalForm

/-!
# Random linear combinations of secret words

Two short lists of random combinations of many uniform words are almost always independent and uniform. This lets one
secret matrix serve exponentially many trials.
-/

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography

variable {F T I : Type} [Words F] [Fintype T] [Fintype I]

/-- The linear combinations of the words `b` with the coefficients `χ`. -/
def combine (χ : T → I → F2) (b : I → F) (t : T) : F := ∑ i, χ t i • b i

omit [Fintype T] in
/-- Linearly independent combinations take all values. -/
theorem combine_surjective {χ : T → I → F2} (independent : LinearIndependent F2 χ) :
    Function.Surjective (combine (F := F) χ) := fun B => by
  classical
  obtain ⟨L, maps⟩ := independent.exists_linearMap_apply_eq B
  exact ⟨_, funext fun t => (L.pi_apply_eq_sum_univ (χ t)).symm.trans (maps t)⟩

/-- For most coefficients, the combinations of uniform words are uniform. -/
theorem pr_combine_not_uniform : ((unif (T → I → F2)).pr fun χ => law (combine (F := F) χ) ≠ unif _) ≤
    2 ^ Fintype.card T / 2 ^ Fintype.card I := by
  have dependent := pr_not_linearIndependent_le (K := F2) (V := I → F2) (ι := T)
  rw [ZMod.card, Nat.cast_ofNat, Module.finrank_pi] at dependent
  refine le_trans (Law.pr_mono _ fun χ => mt fun independent => ?_) dependent
  exact law_of_surjective (.mk' (combine χ) fun b b' => funext fun t => by simp [combine, Finset.sum_add_distrib])
    (combine_surjective independent)

/-- **One secret serves all trials.** For most secret words `b`, a test of random coefficients and the resulting
combinations of `b` has almost the mean that it would have on fresh uniform words. The reason is that two trials are
almost independent. -/
theorem pr_mean_le (test : (T → I → F2) → (T → F) → ℝ) (nonneg : ∀ χ B, 0 ≤ test χ B) (le_one : ∀ χ B, test χ B ≤ 1)
    {ε : ℝ} (pos : 0 < ε) :
    ((unif (I → F)).pr fun b =>
      ((unif _).ex fun χ => test χ (combine χ b)) ≤ ((unif _).ex fun χ => (unif _).ex (test χ)) - ε) ≤
      2 ^ (2 * Fintype.card T) / 2 ^ Fintype.card I / ε ^ 2 := by
  let deviation (χ : T → I → F2) (B : T → F) : ℝ := (unif _).ex (test χ) - test χ B
  have centred (χ) : (unif _).ex (deviation χ) = 0 := by simp [deviation, Law.ex_sub]
  have bounded (χ B) : |deviation χ B| ≤ 1 := abs_le.2
    ⟨by linarith [(unif _).const_le_ex (nonneg χ), le_one χ B, show deviation χ B = _ - _ from rfl],
      by linarith [(unif _).ex_le_const (le_one χ), nonneg χ B, show deviation χ B = _ - _ from rfl]⟩
  -- A list indexed by two copies of `T` is a pair of independent lists.
  have pair {A : Type} [Finite A] [Nonempty A] (φ ψ : (T → A) → ℝ) :
      ((unif (T ⊕ T → A)).ex fun x => φ (x ∘ .inl) * ψ (x ∘ .inr)) = (unif _).ex φ * (unif _).ex ψ := by
    rw [← Law.ex_prod_mul, unif_prod_unif]
    exact ex_unif_equiv (Equiv.sumArrowEquivProdArrow T T A) fun x => φ x.1 * ψ x.2
  have variance : ((unif (I → F)).ex fun b => ((unif _).ex fun χ => deviation χ (combine χ b)) ^ 2) ≤
      2 ^ (2 * Fintype.card T) / 2 ^ Fintype.card I := by
    simp only [sq, ← pair]
    rw [Law.ex_comm, two_mul, ← Fintype.card_sum]
    refine (Law.ex_le_add_pr _ le_rfl (fun χ => Law.ex_le_const _ fun b => ?_) fun χ uniform => ?_).trans
      ((zero_add _).trans_le (pr_combine_not_uniform (F := F)))
    · exact (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_one₀ (bounded ..) (abs_nonneg _) (bounded ..)))
    · refine ((ex_unif_comp (not_not.1 uniform) fun B =>
        deviation (χ ∘ .inl) (B ∘ .inl) * deviation (χ ∘ .inr) (B ∘ .inr)).trans ?_).le
      rw [pair, centred, zero_mul]
  refine le_trans (Law.pr_mono _ fun b low => ?_) ((Law.pr_ge_le _ (fun _ => sq_nonneg _) (pow_pos pos 2)).trans
    (div_le_div_of_nonneg_right variance (sq_nonneg ε)))
  refine pow_le_pow_left₀ pos.le ?_ 2
  simp only [deviation, Law.ex_sub]
  linarith

end RandomWiring.RandomMatrix
