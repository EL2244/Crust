import SuperlinearShares.Basic.Averages
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# Samples replace written equations

This is Step 5 of Lemma 10.8: two nested expectations of a bounded function are replaced by averages over samples.
-/

noncomputable section

namespace SuperlinearShares

open Finset Real
open scoped BigOperators

variable {ι α β L : Type} [Fintype L] [Nonempty L] {B η : ℝ}

/-- The mean of `B² / η²` samples is off by at most `η` on average. -/
theorem ex_abs_sub_sampleMean_le (μ : Law α) {ψ : α → ℝ} (bounded : ∀ a, |ψ a| ≤ B) (hη : 0 ≤ η)
    (enough : B ^ 2 ≤ η ^ 2 * Fintype.card L) :
    ((μ.iid L).ex fun x => |μ.ex ψ - 𝔼 l : L, ψ (x l)|) ≤ η := by
  have pos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.2 Fintype.card_pos
  have one : μ.variance ψ ≤ B ^ 2 := by
    have := μ.ex_le_const fun a => (sq_abs (ψ a)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (bounded a) 2)
    linarith [μ.variance_eq ψ, sq_nonneg (μ.ex ψ)]
  have sum := Law.variance_pi_sum (fun _ : L => μ) univ fun _ => ψ
  rw [Law.variance, Law.ex_pi_sum (fun _ : L => μ) univ fun _ => ψ] at sum
  simp only [sum_const, card_univ, nsmul_eq_mul] at sum
  have mean : ((μ.iid L).ex fun x => (μ.ex ψ - 𝔼 l : L, ψ (x l)) ^ 2) =
      Fintype.card L * μ.variance ψ / Fintype.card L ^ 2 := by
    rw [← sum, ← Law.ex_div_const]
    refine Law.ex_congr _ fun x => ?_
    rw [Fintype.expect_eq_sum_div_card]
    field_simp
    ring
  refine (Law.ex_abs_le_sqrt_ex_sq _ _).trans ((sqrt_le_sqrt ?_).trans (sqrt_sq hη).le)
  rw [mean, div_le_iff₀ (pow_pos pos 2)]
  linarith [mul_le_mul_of_nonneg_left (one.trans enough) pos.le]

/-- **Sampling.** One list of samples of `z` and one of `w` estimate `E_z |E_w ψ i z w|` for most `i` at once. -/
theorem exists_samples (I : Law ι) (Z : Law α) (W : Law β) {ψ : ι → α → β → ℝ} (bounded : ∀ i z w, |ψ i z w| ≤ B)
    (hη : 0 ≤ η) (enough : B ^ 2 ≤ η ^ 2 * Fintype.card L) :
    ∃ (z : L → α) (w : L → β),
      (I.ex fun i => |(Z.ex fun z => abs (W.ex (ψ i z))) - 𝔼 a : L, abs (𝔼 b : L, ψ i (z a) (w b))|) ≤ 2 * η := by
  let error (i : ι) (z : L → α) (w : L → β) : ℝ :=
    |(Z.ex fun z => abs (W.ex (ψ i z))) - 𝔼 a : L, abs (𝔼 b : L, ψ i (z a) (w b))|
  have small (i : ι) : ((Z.iid L).ex fun z => (W.iid L).ex (error i z)) ≤ 2 * η := by
    have outer := ex_abs_sub_sampleMean_le (L := L) Z (ψ := fun z => |W.ex (ψ i z)|)
      (fun z => (abs_abs _).trans_le (W.abs_ex_le_const (bounded i z))) hη enough
    have inner (z : L → α) :
        ((W.iid L).ex fun w => 𝔼 a : L, |W.ex (ψ i (z a)) - 𝔼 b : L, ψ i (z a) (w b)|) ≤ η := by
      rw [ex_expect]
      exact expect_le univ_nonempty fun a _ => ex_abs_sub_sampleMean_le W (bounded i (z a)) hη enough
    have triangle (z : L → α) (w : L → β) : error i z w ≤
        |(Z.ex fun z => abs (W.ex (ψ i z))) - 𝔼 a : L, abs (W.ex (ψ i (z a)))| +
          𝔼 a : L, |W.ex (ψ i (z a)) - 𝔼 b : L, ψ i (z a) (w b)| := by
      refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
      rw [← expect_sub_distrib]
      exact (abs_expect_le _ _).trans (expect_le_expect fun a _ => abs_abs_sub_abs_le_abs_sub _ _)
    refine (Law.ex_mono _ fun z => Law.ex_mono _ (triangle z)).trans ?_
    simp only [Law.ex_add, Law.ex_const]
    linarith [(Z.iid L).ex_le_const inner]
  obtain ⟨⟨z, w⟩, typical⟩ := ((Z.iid L).prod (W.iid L)).exists_le_ex fun s => I.ex fun i => error i s.1 s.2
  rw [Law.ex_comm] at typical
  exact ⟨z, w, typical.trans (I.ex_le_const small)⟩

end SuperlinearShares
