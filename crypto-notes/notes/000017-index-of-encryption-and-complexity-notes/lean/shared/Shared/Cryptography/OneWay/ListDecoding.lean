import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.OneWay.Sampling

/-!
# The Goldreich–Levin decoder

`P` is any function that predicts the inner product of its argument with a hidden `x` a little better than by chance. The
decoder guesses the inner products of `x` with a few random vectors, which gives those with all the points `r` that the
vectors span. Each point then votes on the bit `x i`, by comparing `r ⬝ᵥ x` with the prediction at `r` with bit `i` flipped.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ℕ}

/-- The probability that `P` predicts the inner product of `x` with a uniform vector. -/
def agreement (P : (ι → F2) → F2) (x : ι → F2) : ℝ := (unif (ι → F2)).pr fun r => P r = r ⬝ᵥ x

/-- The candidate for `x` that results from the vectors `ω` and the guesses `g` of their inner products with `x`. It calls
`P` at `2 ^ ν` points for each bit. -/
def glDecode (P : (ι → F2) → F2) (ω : (ι → F2) × (Fin ν → ι → F2)) (g : F2 × (Fin ν → F2)) : ι → F2 :=
  fun i => majority fun c : Fin ν → F2 => P (affinePoint c ω + Pi.single i 1) + affinePoint c g

variable {P : (ι → F2) → F2} {x : ι → F2} {δ : ℝ}

/-- With the right guesses, the decoder rarely errs on a given bit. -/
theorem pr_glDecode_ne_le {b : F2} (hδ : 0 < δ) (h : 1 / 2 + δ ≤ (unif (ι → F2)).pr fun r => P r = r ⬝ᵥ x + b) (i : ι) :
    ((unif ((ι → F2) × (Fin ν → ι → F2))).pr fun ω => glDecode P ω (ω.1 ⬝ᵥ x + b, fun l => ω.2 l ⬝ᵥ x) i ≠ x i) ≤
      1 / (4 * δ ^ 2 * 2 ^ ν) := by
  let right (r : ι → F2) : Prop := P (r + Pi.single i 1) = (r + Pi.single i 1) ⬝ᵥ x + b
  have often : 1 / 2 + δ ≤ (unif (ι → F2)).pr right :=
    h.trans_eq (pr_unif_comp (law_add_right (Pi.single i 1)) fun r => P r = r ⬝ᵥ x + b).symm
  have far := pr_count_far_le (law_affinePoint_pair (K := F2) (V := ι → F2) (ν := ν)) law_affinePoint right hδ
  have points : Fintype.card (Fin ν → F2) = 2 ^ ν := by simp
  simp only [points, Nat.cast_pow, Nat.cast_ofNat] at far
  refine (Law.pr_mono _ fun ω wrong => ?_).trans far
  have vote (c : Fin ν → F2) : P (affinePoint c ω + Pi.single i 1) + affinePoint c (ω.1 ⬝ᵥ x + b, fun l => ω.2 l ⬝ᵥ x) = x i ↔
      right (affinePoint c ω) := by
    have solve : ∀ p u b v y : F2, p + (u + b + v) = y ↔ p = u + v + y + b := by decide
    simp only [right, add_dotProduct, single_dotProduct, one_mul, affinePoint_dotProduct]
    exact solve ..
  have few := two_mul_card_le_of_majority_ne wrong
  simp only [vote, points] at few
  have few : 2 * (#{c : Fin ν → F2 | right (affinePoint c ω)} : ℝ) ≤ 2 ^ ν := by exact_mod_cast few
  have := mul_le_mul_of_nonneg_left often (by positivity : (0 : ℝ) ≤ 2 ^ ν)
  exact le_abs.2 (.inr (by linarith))

/-- **Goldreich–Levin, as list decoding.** If `P` is right, or wrong, with probability at least `1 / 2 + δ`, then `x` is
usually among the `2 ^ (ν + 1)` candidates. -/
theorem pr_not_mem_glDecode_le (hδ : 0 < δ) (h : δ ≤ |agreement P x - 1 / 2|) :
    ((unif ((ι → F2) × (Fin ν → ι → F2))).pr fun ω => ¬∃ g, glDecode P ω g = x) ≤
      Fintype.card ι / (4 * δ ^ 2 * 2 ^ ν) := by
  obtain ⟨b, hb⟩ : ∃ b, 1 / 2 + δ ≤ (unif (ι → F2)).pr fun r => P r = r ⬝ᵥ x + b := by
    rcases le_abs.1 h with h | h
    · exact ⟨0, by simp only [add_zero]; unfold agreement at h; linarith⟩
    · have flip : ∀ p u : F2, p = u + 1 ↔ ¬p = u := by decide
      exact ⟨1, by simp only [flip, Law.pr_not]; unfold agreement at h; linarith⟩
  rw [← mul_one_div]
  refine (Law.pr_mono _ fun ω none => ?_).trans (Law.pr_exists_le_card_mul_const _ (pr_glDecode_ne_le hδ hb))
  exact Function.ne_iff.1 fun e => none ⟨_, e⟩

/-- With uniform vectors and uniform guesses, the decoder outputs `x` with noticeable probability. -/
theorem le_pr_glDecode (hδ : 0 < δ) (h : δ ≤ |agreement P x - 1 / 2|) (enough : Fintype.card ι ≤ 2 * δ ^ 2 * 2 ^ ν) :
    1 / (4 * 2 ^ ν) ≤ (unif (((ι → F2) × (Fin ν → ι → F2)) × F2 × (Fin ν → F2))).pr fun a => glDecode P a.1 a.2 = x := by
  classical
  have listed := (pr_not_mem_glDecode_le (ν := ν) hδ h).trans
    (show _ ≤ (1 / 2 : ℝ) by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [Law.pr_not] at listed
  have guess (ω : (ι → F2) × (Fin ν → ι → F2)) : (if ∃ g, glDecode P ω g = x then 1 / (2 * 2 ^ ν) else 0) ≤
      (unif (F2 × (Fin ν → F2))).pr fun g => glDecode P ω g = x := by
    split_ifs with hg
    · obtain ⟨g, hg⟩ := hg
      exact le_trans (by simp [mass_unif]) (Law.mass_le_pr _ (a := g) hg)
    · exact Law.pr_nonneg _ _
  rw [pr_unif_prod]
  refine le_trans ?_ (Law.ex_mono _ guess)
  rw [Law.ex_ite, mul_zero, add_zero, show (1 / (4 * 2 ^ ν) : ℝ) = 1 / 2 * (1 / (2 * 2 ^ ν)) by field_simp; norm_num]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Cryptography
