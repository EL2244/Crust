import AffineExtractors.Ladder.Rung
import AffineExtractors.Pattern

/-!
# A ladder of extractors

This is Section 3.2. The polynomials `P` for different `R` are extractors of increasing degree, and each of them ignores
everything of lower degree. The two theorems below are all that the constructions for small dimension need to know
about `P`.
-/

namespace AffineExtractors

open Module

variable {n l m T R s : ℕ}

theorem rung_degree (pos : 0 < R) : MapDegreeLE (rung (l := l) m T R) (2 * R + 3) :=
  ((primeField l).degree_bitsP pos (resize m)).comp_linear (resize _)

/-- A rung ignores every polynomial in `x` of lower degree than its own, if it reads a linear image `A x` in which the
source fills a `6/T` part of the length. The correlation is `2⁻ˢ` if the length has room for `7s` copies. -/
theorem rung_ignores (hT : 3 ≤ T) (hR : 7 * T * (T + 1) ≤ R) (hm : m ≤ l)
    (room : 7 * s * (3 * T * (R + 12) * leaves R) ≤ l) (A : BitString n →ₗ[𝔽₂] BitString l)
    {U : Submodule 𝔽₂ (BitString n)} (rank : 6 * l ≤ T * finrank 𝔽₂ (U.map A)) (x₀ : BitString n) :
    Ignores (affineSource x₀ U) (2 * R + 2) (2⁻¹ ^ s) fun x => rung m T R (A x) := fun c hc => by
  obtain rfl | pos := s.eq_zero_or_pos
  · exact fun _ _ => (bias_le_one ..).trans (pow_zero _).ge
  have padded := le_nextPrime l
  have l_pos : 0 < l := room.trans_lt' (by have := leaves_pos R; positivity)
  have dim : 3 * nextPrime l ≤ T * finrank 𝔽₂ (U.map (resize (nextPrime l) ∘ₗ A)) := by
    rw [Submodule.map_comp, Submodule.finrank_map_of_injective (resize_injective padded)]
    exact le_trans (by have := nextPrime_le l_pos; omega) rank
  have many : 7 * s ≤ copies (nextPrime l) T R := by
    rw [copies, Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (leaves_pos R)), Nat.le_div_iff_mul_le (by omega)]
    linarith
  have admissible := Admissible.of_prime (prime_nextPrime l) hT hR (by omega)
  refine (Uncorrelated.comp_linear (resize _ ∘ₗ A) (fun y =>
    ((primeField l).bitsP_ignores admissible dim y (resize_surjective (hm.trans padded))).1 c hc) x₀).mono le_rfl ?_
  calc (0.9 : ℝ) ^ copies (nextPrime l) T R ≤ 0.9 ^ (7 * s) := pow_le_pow_of_le_one (by norm_num) (by norm_num) many
    _ ≤ 2⁻¹ ^ s := pow_mul (0.9 : ℝ) 7 s ▸ pow_le_pow_left₀ (by norm_num) (by norm_num) s

end AffineExtractors
