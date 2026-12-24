import Mod2Mod3.CircularSecurity
import Mod2Mod3.LowDepth
import Mod2Mod3.Prediction.FromConjecture

/-! # Public-key encryption from the mod-2/mod-3 function

The scheme is the general construction of Three XORs, and it is secure if two objects exist (`long_keys`).

* Pseudorandom bits that are secretly short sums of products. These come from any function that has low depth and is mildly
  unpredictable, as ours is (`hardLayeredFunction_darkMatter`). See the folder `Scheme`.
* A secret that can safely be encrypted under itself (`circularSecurity_darkMatter`). This is the idea of the paper. The
  secret lists the answers of the chosen-input attack, which give away the function (`reconstruction`, in `Cubes`). Each
  answer can be encrypted from examples alone, although we do not know it (`one_corner_is_enough`, in `Labels`), because it
  changes the entropy of a bit that we hold (`entropy_gap`) and a code makes this change sharp (`polarization`). The folder
  `Hints` amplifies the result. -/

namespace Mod2Mod3
open Cryptography BlockCiphers.Standard Filter

/-- **Theorem 7.2.** -/
theorem from_unpredictability : FromUnpredictability := by
  obtain ⟨r, c, lowDepth⟩ := hardLayeredFunction_darkMatter
  obtain ⟨s₀, s₀_ge, s₀_lt, scheme⟩ := long_keys r c
  refine ⟨s₀, s₀_ge, s₀_lt, fun s m above s_lt rows hard β β_lt => ?_⟩
  have pos : 0 < s₀ := by linarith
  -- Choose γ between max(1, β) and s/s₀.
  obtain ⟨γ, γ_gt, γ_lt⟩ := exists_between (max_lt ((one_lt_div pos).2 above) β_lt)
  obtain ⟨one_lt, β_lt⟩ := max_lt_iff.1 γ_gt
  rw [lt_div_iff₀ pos] at γ_lt
  have square : ∀ᶠ n : ℕ in atTop, m n ≤ n ^ 2 := by
    filter_upwards [rows, show ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (11 / 6 : ℝ) ≤ n ^ 2 by growth] with n rows le
    exact_mod_cast rows.trans le
  obtain ⟨q, sumsOfProducts⟩ := lowDepth (s' := γ * s₀) (by nlinarith) γ_lt square hard
  have circular : CircularSecurity γ := circularSecurity_darkMatter s_lt (by norm_num) one_lt (by nlinarith) rows hard
  exact scheme (by nlinarith) one_lt ((lt_div_iff₀ pos).2 (by nlinarith)) β_lt sumsOfProducts circular

/-- The conjecture gives encryption, also if it is assumed for a size Z above 2^(l/c). -/
theorem pke_of_weakPRF : ∃ β > 1, ∀ (c : ℕ) (L : Set ℕ) (m n : ℕ → ℕ), HasNoLongGaps L →
    (∀ᶠ l : ℕ in atTop, l ∈ L → l ≤ c * n l ∧ n l ≤ c * l ∧ m l ≤ c * l) →
    (∀ᶠ l : ℕ in atTop, l ∈ L → ∃ Z ≥ 2 ^ (l / c), WeakPRF (darkMatter (m l) (n l)) Z Z (1 / 2)) → PKE β := by
  obtain ⟨s₀, s₀_ge, s₀_lt, encryption⟩ := from_unpredictability
  obtain ⟨s, above, s_lt⟩ := exists_between s₀_lt
  obtain ⟨β, one_lt, β_lt⟩ := exists_between ((one_lt_div (by linarith)).2 above)
  refine ⟨β, one_lt, fun c L m n dense lengths secure => ?_⟩
  obtain ⟨m', rows, hard⟩ := hardToPredict_of_weakPRF (by linarith) s_lt dense lengths secure
  refine encryption s m' above s_lt ?_ hard β β_lt
  filter_upwards [rows, show ∀ᶠ n : ℕ in atTop, n ≤ (n : ℝ) ^ (11 / 6 : ℝ) by growth] with n rows le
  exact (Nat.cast_le.2 rows).trans le

/-- **Corollary 7.3.** -/
theorem from_the_conjecture : FromTheConjecture :=
  let ⟨β, one_lt, encryption⟩ := pke_of_weakPRF
  ⟨β, one_lt, fun c L m n dense lengths secure =>
    encryption c L m n dense lengths (secure.mono fun _ prf mem => ⟨_, le_rfl, prf mem⟩)⟩

/-- **Theorem 1.2.** -/
theorem main_theorem : MainTheorem := by
  intro m C ε pos rows secure
  obtain ⟨β, one_lt, encryption⟩ := pke_of_weakPRF
  obtain ⟨c, large⟩ := exists_nat_gt (max (1 / ε) C)
  obtain ⟨inverse_lt, C_lt⟩ := max_lt_iff.1 large
  replace C_lt : C < c := Nat.cast_lt.1 C_lt
  rw [div_lt_iff₀ pos] at inverse_lt
  refine ⟨β, one_lt, encryption c Set.univ m id (.of_forall fun y => ⟨y, trivial, le_rfl, by omega⟩)
    (rows.mono fun n rows _ => ?_) (secure.mono fun n prf _ => ⟨_, Nat.le_floor ?_, prf⟩)⟩
  · have le : n ≤ c * n := Nat.le_mul_of_pos_left n (by omega)
    exact ⟨le, le, rows.trans (Nat.mul_le_mul_right n C_lt.le)⟩
  · have le : (c : ℝ) * (n / c : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n c
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) (n / c)])

end Mod2Mod3
