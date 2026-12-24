import PartitionRank.Definitions
import PartitionRank.Background.FieldSize
import PartitionRank.Background.Uniform

/-!
# The bias of a form (equation (1.1))

With all arguments but one fixed, a form is linear, and so its value is either always zero or uniform.
-/

namespace PartitionRank

open Function Finset
open scoped BigOperators

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : Type} [Field K] [Fintype K]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)] (T : MultilinearMap K V K)

/-- The value of `T` is zero with some probability `β`, and uniform otherwise. -/
theorem ex_comp_eq (i : ι) (φ : K → ℝ) : ((unif _).ex fun x => φ (T x)) =
    let β := (unif _).pr fun x => ∀ v, T (update x i v) = 0
    β * φ 0 + (1 - β) * (unif K).ex φ := by
  classical
  refine Eq.trans ?_ (Law.ex_ite ..)
  rw [unif_pi, Law.ex_pi_update _ i]
  refine Law.ex_congr _ fun x => ?_
  split_ifs with h
  · simp [h]
  · have onto : Surjective (T.toLinearMap x i) := LinearMap.surjective fun zero => h (LinearMap.congr_fun zero)
    exact ex_unif_comp (law_of_surjective (T.toLinearMap x i).toAddMonoidHom onto) φ

theorem bias_eq_pr (i : ι) : bias T = (unif _).pr fun x => ∀ v, T (update x i v) = 0 := by
  classical
  rw [bias, dens_eq_pr_unif, dens_eq_pr_unif, Law.pr_eq _ (T · = 0), Law.pr_eq _ (T · = 1),
    ex_comp_eq T i fun a => if a = 0 then 1 else 0, ex_comp_eq T i fun a => if a = 1 then 1 else 0]
  simp [ex_unif]

theorem bias_eq_expect [Nonempty ι] {χ : AddChar K ℂ} (hχ : χ ≠ 1) : bias T = 𝔼 x, χ (T x) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have balanced : 𝔼 a, χ a = 0 := AddChar.expect_eq_zero_iff_ne_zero.2 hχ
  simp only [Complex.ext_iff, Complex.re_expect, Complex.im_expect, expect_eq_ex_unif] at balanced ⊢
  rw [ex_comp_eq T i fun a => (χ a).re, ex_comp_eq T i fun a => (χ a).im, balanced.1, balanced.2, bias_eq_pr T i]
  simp

variable (K) in
/-- Every finite field has a nontrivial additive character. -/
theorem exists_character : ∃ χ : AddChar K ℂ, χ ≠ 1 :=
  (AddChar.exists_apply_ne_zero.2 (one_ne_zero (α := K))).imp fun _ h => AddChar.ne_one_iff.2 ⟨1, h⟩

theorem bias_pos [Nontrivial ι] : 0 < bias T := by
  obtain ⟨i, j, ne⟩ := exists_pair_ne ι
  rw [bias_eq_pr T j]
  exact pr_unif_pos ⟨0, fun v => T.map_coord_zero i (update_of_ne ne ..)⟩

theorem rpow_neg_arank [Nontrivial ι] : (Fintype.card K : ℝ) ^ (-arank T) = bias T := by
  rw [arank, neg_neg, Real.rpow_logb (card_pos K) (one_lt_card K).ne' (bias_pos T)]

end PartitionRank
