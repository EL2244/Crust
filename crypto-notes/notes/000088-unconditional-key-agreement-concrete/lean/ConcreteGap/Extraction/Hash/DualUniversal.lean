import ConcreteGap.Extraction.Excess
import Shared.Probability.Fourier.Binary

/-!
# A leftover hash lemma with a short seed

Take a random linear map for which no parity of the input is likely to be a parity of the output. By Parseval's identity
it sends a source with little excess to a nearly uniform string.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset

/-- The mean of `(p - s')₊` over `0 ≤ s' ≤ s`. -/
def softExcess (p s : ℝ) : ℝ := p - min p s + min p s ^ 2 / (2 * s)

/-- Bound the mean by the values at `s / 2`, `s / 4`, and so on. -/
theorem softExcess_le {p s : ℝ} (p0 : 0 ≤ p) (s0 : 0 < s) (n : ℕ) :
    softExcess p s ≤ ∑ k ∈ range n, max (p - s / 2 ^ (k + 1)) 0 / 2 ^ (k + 1) + p / 2 ^ n := by
  have halve {s : ℝ} (s0 : 0 < s) : softExcess p s ≤ max (p - s / 2) 0 / 2 + softExcess p (s / 2) / 2 := by
    unfold softExcess
    rcases le_total p (s / 2) with low | high
    · rw [min_eq_left low, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact le_of_eq (by field_simp; ring)
    · rw [min_eq_right high, max_eq_left (by linarith), show (s / 2) ^ 2 / (2 * (s / 2)) = s / 4 by field_simp; ring]
      have : min p s ^ 2 / (2 * s) ≤ min p s - 3 * s / 8 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [min_le_right p s, le_min high (show s / 2 ≤ s by linarith)]
      linarith
  have repeated : softExcess p s ≤
      ∑ k ∈ range n, max (p - s / 2 ^ (k + 1)) 0 / 2 ^ (k + 1) + softExcess p (s / 2 ^ n) / 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := div_le_div_of_nonneg_right (halve (show 0 < s / 2 ^ n by positivity)) (show (0 : ℝ) ≤ 2 ^ n by positivity)
      simp only [add_div, div_div, ← pow_succ, ← pow_succ'] at this
      rw [sum_range_succ]
      linarith
  have last {s : ℝ} (s0 : 0 < s) : softExcess p s ≤ p := by
    have : min p s ^ 2 / (2 * s) ≤ min p s := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [min_le_right p s, le_min p0 s0.le]
    unfold softExcess
    linarith
  exact repeated.trans (by gcongr; exact last (by positivity))

variable {n ℓ : ℕ}

/-- Parseval's identity for the image of a weight `p` under a linear map `h` with the transpose `h'`. -/
theorem sum_sq_deviation (p : (Fin n → F2) → ℝ) {h : (Fin n → F2) → Fin ℓ → F2} {h' : (Fin ℓ → F2) → Fin n → F2}
    (transpose : ∀ a x, a ⬝ᵥ h x = h' a ⬝ᵥ x) :
    2 ^ ℓ * ∑ y, (∑ x with h x = y, p x - (∑ x, p x) / 2 ^ ℓ) ^ 2 =
      ∑ a, if a = 0 then 0 else (∑ x, p x * bitSign (h' a ⬝ᵥ x)) ^ 2 := by
  have parseval := Cube.parseval_sum fun y => ∑ x with h x = y, p x - (∑ x, p x) / 2 ^ ℓ
  rw [Fintype.card_fin] at parseval
  rw [← parseval]
  refine sum_congr rfl fun a _ => ?_
  have pulled : ∑ y, (∑ x with h x = y, p x) * bitSign (a ⬝ᵥ y) = ∑ x, p x * bitSign (a ⬝ᵥ h x) := by
    simp only [sum_filter, sum_mul]
    rw [sum_comm]
    simp
  simp only [sub_mul, sum_sub_distrib, pulled, ← mul_sum, Cube.sum_bitSign_dotProduct]
  by_cases zero : a = 0
  · simp [zero]
  · simp [zero, transpose]

/-- **The leftover hash lemma for an almost dual universal family.** Each parity `w` of the input is a nonzero parity of the
output in at most `d` ways. -/
theorem ex_excess_le_of_dualUniversal {Z : Type} [Fintype Z] [Nonempty Z] {h : Z → (Fin n → F2) → Fin ℓ → F2}
    {h' : Z → (Fin ℓ → F2) → Fin n → F2} (transpose : ∀ ζ a x, a ⬝ᵥ h ζ x = h' ζ a ⬝ᵥ x) {d : ℕ}
    (few : ∀ w, #{c : Z × (Fin ℓ → F2) | c.2 ≠ 0 ∧ h' c.1 c.2 = w} ≤ d) (μ : Law (Fin n → F2)) {s ι : ℝ} (s0 : 0 < s)
    (ι0 : 0 < ι) (small : d * 2 ^ n * s ≤ 2 * ι * Fintype.card Z) (levels : ℕ) :
    (unif Z).ex (fun ζ => excess (μ.map (h ζ)) ((1 + ι) / 2 ^ ℓ)) ≤
      ∑ k ∈ range levels, excess μ (s / 2 ^ (k + 1)) / 2 ^ (k + 1) + 1 / 2 ^ levels := by
  obtain ⟨p, hp⟩ : ∃ p : (Fin n → F2) → ℝ, ∀ x, p x = min (μ.mass x) s := ⟨_, fun _ => rfl⟩
  have below (x) : p x ≤ μ.mass x := hp x ▸ min_le_left _ _
  have total : ∑ x, p x ≤ 1 := μ.sum_mass ▸ sum_le_sum fun x _ => below x
  -- The part of `μ` below `s` contributes at most its squared deviation from uniform.
  have oneMap (ζ : Z) : excess (μ.map (h ζ)) ((1 + ι) / 2 ^ ℓ) ≤
      ∑ x, (μ.mass x - p x) + (∑ a, if a = 0 then 0 else (∑ x, p x * bitSign (h' ζ a ⬝ᵥ x)) ^ 2) / (4 * ι) := by
    rw [← sum_sq_deviation p (transpose ζ), ← sum_fiberwise univ (h ζ) fun x => μ.mass x - p x, mul_sum, sum_div,
      ← sum_add_distrib]
    refine sum_le_sum fun y _ => max_le ?_ (add_nonneg (sum_nonneg fun x _ => sub_nonneg.2 (below x)) (by positivity))
    have quadratic (u : ℝ) : u - ι / 2 ^ ℓ ≤ 2 ^ ℓ * u ^ 2 / (4 * ι) := by
      rw [← sub_nonneg, show 2 ^ ℓ * u ^ 2 / (4 * ι) - (u - ι / 2 ^ ℓ) = (2 ^ ℓ * u - 2 * ι) ^ 2 / (4 * ι * 2 ^ ℓ) by
        field_simp; ring]
      positivity
    rw [Law.mass_map, μ.pr_eq_sum, sum_sub_distrib, add_div]
    linarith [quadratic (∑ x with h ζ x = y, p x - (∑ x, p x) / 2 ^ ℓ),
      div_le_div_of_nonneg_right total (show (0 : ℝ) ≤ 2 ^ ℓ by positivity)]
  -- Each Fourier coefficient occurs at most `d` times.
  have allMaps : (∑ ζ, ∑ a, if a = 0 then 0 else (∑ x, p x * bitSign (h' ζ a ⬝ᵥ x)) ^ 2) ≤ d * (2 ^ n * ∑ x, p x ^ 2) := by
    have parseval := Cube.parseval_sum p
    rw [Fintype.card_fin] at parseval
    calc (∑ ζ, ∑ a, if a = 0 then 0 else (∑ x, p x * bitSign (h' ζ a ⬝ᵥ x)) ^ 2)
        = ∑ w, ∑ c : Z × (Fin ℓ → F2) with c.2 ≠ 0 ∧ h' c.1 c.2 = w, (∑ x, p x * bitSign (w ⬝ᵥ x)) ^ 2 := by
          simp only [sum_filter]
          rw [sum_comm (t := (univ : Finset (Z × _))), Fintype.sum_prod_type]
          exact sum_congr rfl fun ζ _ => sum_congr rfl fun a _ => by by_cases zero : a = 0 <;> simp [zero]
      _ ≤ d * (2 ^ n * ∑ x, p x ^ 2) := by
          rw [← parseval, mul_sum]
          refine sum_le_sum fun w _ => ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast few w) (sq_nonneg _)
  have Z0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  calc (unif Z).ex (fun ζ => excess (μ.map (h ζ)) ((1 + ι) / 2 ^ ℓ))
      ≤ ∑ x, (μ.mass x - p x) + (∑ x, p x ^ 2) / (2 * s) := by
        refine ((unif Z).ex_mono oneMap).trans ?_
        rw [Law.ex_add, Law.ex_const, Law.ex_div_const, ex_unif, add_le_add_iff_left, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_right allMaps s0.le,
          mul_le_mul_of_nonneg_right small (sum_nonneg (s := univ) fun x _ => sq_nonneg (p x))]
    _ = ∑ x, softExcess (μ.mass x) s := by simp only [sum_div, ← sum_add_distrib, softExcess, hp]
    _ ≤ _ := by
        refine (sum_le_sum fun x _ => softExcess_le (μ.mass_nonneg x) s0 levels).trans_eq ?_
        rw [sum_add_distrib, sum_comm]
        simp only [← sum_div, excess, μ.sum_mass]

end ConcreteGap
