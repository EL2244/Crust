import Shared.Cryptography.Basic
import Shared.Cryptography.OneWay.HardCore

/-!
# A mildly hard function looks random on a part of its domain

This is Impagliazzo's hard-core lemma, in the form that Healy, Vadhan and Viola use. If every small circuit errs on a
fraction `δ` of the inputs of `f`, then small circuits cannot tell `f` from a function that is truly random on a fraction
`δ` of its inputs.
-/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Cryptography Finset

variable {n : ℕ}

/-- A uniform input, together with the value there of a function that is drawn from `μ`. -/
def graph (μ : Law (Str n → F2)) : Law (Str n × F2) := μ.bind fun g => law fun y => (y, g y)

/-- `μ` is `f` with its value at each input `y` replaced by a random bit with probability `w y`. -/
structure IsBlur (f : Str n → F2) (w : Str n → ℝ) (μ : Law (Str n → F2)) : Prop where
  nonneg : ∀ y, 0 ≤ w y
  le_one : ∀ y, w y ≤ 1
  mean : ∀ y (φ : F2 → ℝ), (μ.ex fun g => φ (g y)) = (1 - w y) * φ (f y) + w y * ((φ 0 + φ 1) / 2)

theorem exists_isBlur (f : Str n → F2) {w : Str n → ℝ} (range : ∀ y, 0 ≤ w y ∧ w y ≤ 1) : ∃ μ, IsBlur f w μ := by
  refine ⟨Law.pi fun y => (bernoulliBit (w y / 2)).map (f y + ·), fun y => (range y).1, fun y => (range y).2, fun y φ => ?_⟩
  rw [Law.ex_pi_apply (A := fun _ => F2) _ y φ, Law.ex_map,
    ex_bernoulliBit (by linarith [(range y).1]) (by linarith [(range y).2])]
  rcases F2.eq_zero_or_one (f y) with h | h <;>
    simp only [h, zero_add, add_zero, CharTwo.add_self_eq_zero (1 : F2)] <;> ring

/-- A test that notices the blur gives a circuit that is correlated with `f` where the blur is. -/
theorem IsBlur.indist {f : Str n → F2} {w : Str n → ℝ} {μ : Law (Str n → F2)} (blur : IsBlur f w μ) {s : ℕ} {γ : ℝ}
    (uncorrelated : ∀ C, HasCirc C s → |(unif (Str n)).ex fun y => w y * bitSign (C y + f y)| ≤ γ) :
    graph (.pure f) ≈[s, γ] graph μ := by
  intro D hD
  have fixed (b : F2) := abs_le.1 (uncorrelated (fun y => D (y, b)) (hD.comp_proj (by fun_prop)))
  have advantage : ((graph (.pure f)).pr fun p => D p = 1) - ((graph μ).pr fun p => D p = 1) =
      (((unif (Str n)).ex fun y => w y * bitSign (D (y, 1) + f y)) -
        (unif (Str n)).ex fun y => w y * bitSign (D (y, 0) + f y)) / 4 := by
    simp only [graph, Law.pr_eq, Law.ex_bind, Law.ex_pure, ex_law]
    rw [μ.ex_comm, ← Law.ex_sub, ← Law.ex_sub, ← Law.ex_div_const]
    refine Law.ex_congr _ fun y => ?_
    have indicator (b : F2) : (if b = 1 then 1 else 0 : ℝ) = (1 - bitSign b) / 2 := by
      rw [bitSign_zmod]
      split_ifs <;> norm_num
    rw [blur.mean y fun b => if D (y, b) = 1 then 1 else 0]
    rcases F2.eq_zero_or_one (f y) with h | h <;>
      simp only [h, indicator, bitSign_add, bitSign_zero, bitSign_one] <;> ring
  rw [advantage, abs_le]
  constructor <;> linarith [(fixed 0).1, (fixed 0).2, (fixed 1).1, (fixed 1).2]

/-- The size of a majority vote among `q² + 1` circuits of size `s + 1`. -/
def voteSize (s q : ℕ) : ℕ := (q ^ 2 + 1) * (s + 1) + (q ^ 2 + 1 + 2) ^ 3

/-- **The hard-core lemma.** -/
theorem exists_unnoticed_blur {f : Str n → F2} {s q : ℕ} {δ : ℝ} (pos : 0 < q)
    (hard : ∀ C, HasCirc C (voteSize s q) → δ ≤ (unif (Str n)).pr fun y => C y ≠ f y) :
    ∃ w μ, IsBlur f w μ ∧ δ ≤ (unif (Str n)).ex w ∧ graph (.pure f) ≈[s, 1 / q] graph μ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 pos
  obtain ⟨w, range, dense, fools⟩ := exists_hard_weights (Test := {C : Str n → F2 // HasCirc C (s + 1)}) (unif (Str n))
    (fun C y => bitSign (C.1 y + f y)) (fun _ _ => (bitSign_sq _).le) (T := q ^ 2 + 1) (γ := 1 / q) (δ := δ) (by positivity)
    (by rw [div_pow, one_pow, mul_one_div, one_lt_div (by positivity)]; push_cast; linarith) fun r hr C => by
      -- The majority of a few small circuits is itself a small circuit, so it often differs from `f`.
      refine (hard _ (hasCirc_majority_of (fun j => (C j).2) ((Fintype.card_fin r).trans_le hr))).trans
        (Law.pr_mono _ fun y wrong => ?_)
      have few := two_mul_card_le_of_majority_ne wrong
      have total := card_filter_add_card_filter_not (s := univ) fun j => (C j).1 y = f y
      rw [card_univ] at total
      simp only [sum_bitSign_eq, F2.add_eq_one_iff, sub_nonpos]
      exact_mod_cast (by omega : Fintype.card (Fin r) ≤ 2 * #{j | ¬(C j).1 y = f y})
  obtain ⟨μ, blur⟩ := exists_isBlur f range
  refine ⟨w, μ, blur, dense, blur.indist fun C hC => abs_le.2 ⟨?_, fools ⟨C, hC.mono s.le_succ⟩⟩⟩
  have negated := fools ⟨fun y => C y + 1, hC.op (· + ·) (IsProj.const 1).hasCirc (t := 0)⟩
  rw [neg_le, ← Law.ex_neg]
  exact (Law.ex_congr _ fun y => by simp [bitSign_add]).trans_le negated

end PerfectCorrectness.Generator
