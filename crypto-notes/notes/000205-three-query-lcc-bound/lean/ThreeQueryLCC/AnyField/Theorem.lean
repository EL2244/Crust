import Shared.LinearAlgebra.Logb
import ThreeQueryLCC.AnyField.Monomials
import ThreeQueryLCC.Coins

/-!
# Linear codes over any field (Theorems 11.1 and 1.4)

Rainbow cycles show that every set of more than `s = O(δ⁻¹ log n log log n)` columns contains a reducible set
(`exists_reducible`). Counting polynomials then gives `k = O(s log² n)` (`dim_le_of_reducible`).
-/

namespace ThreeQueryLCC

open Finset Real

namespace AnyField

variable {n : ℕ}

theorem two_le_log₂ (four : 4 ≤ n) : 2 ≤ log₂ n :=
  mod_cast (le_logb_iff_pow_le (k := 2) (x := n) one_lt_two (by positivity)).2 (mod_cast four)

theorem log₂_le_of_le_pow {x y : ℝ} (j : ℕ) (hx : 0 < x) (h : x ≤ y ^ j) : log₂ x ≤ j * log₂ y :=
  (logb_le_logb_of_le one_lt_two hx h).trans_eq (logb_pow ..)

theorem rainbowDegree_le (four : 4 ≤ n) : rainbowDegree n ≤ 16 * (log₂ n * log₂ (log₂ n)) := by
  have two := two_le_log₂ four
  have one := one_le_logb one_lt_two two
  have hn : (4 : ℝ) ≤ n := mod_cast four
  have pos : 0 < log n := log_pos (by linarith)
  have inner : log n ≤ log₂ n := log_le_logb_two (by linarith)
  have outer : log (5 * log n) ≤ 4 * log₂ (log₂ n) := calc
    _ ≤ log (5 * log₂ n) := by gcongr
    _ ≤ log₂ (5 * log₂ n) := log_le_logb_two (by linarith)
    _ ≤ _ := log₂_le_of_le_pow 4 (by linarith) (by nlinarith [pow_le_pow_left₀ zero_le_two two 3])
  rw [rainbowDegree]
  linarith [mul_le_mul outer inner pos.le (by linarith)]

/-- **Theorem 11.1.** A list of `n` vectors in `δ`-normal form, over any field, spans a space of dimension
`O(δ⁻¹ log³ n log log n)`. -/
theorem dim_le_of_hasTriples {F : Type} [Field F] {k m : ℕ} {δ : ℝ} {Λ : Subgroup Fˣ} {v : Fin n → Fin k → F}
    (span : Submodule.span F (Set.range v) = ⊤) (triples : HasTriples Λ v m) (four : 4 ≤ n) (hδ : 0 < δ)
    (hm : δ * n ≤ m) : k ≤ 4020 / δ * log₂ n ^ 3 * log₂ (log₂ n) := by
  have two := two_le_log₂ four
  have one : 1 ≤ log₂ n * log₂ (log₂ n) := by nlinarith [one_le_logb one_lt_two two]
  have hn : (4 : ℝ) ≤ n := mod_cast four
  let s : ℝ := 67 * (log₂ n * log₂ (log₂ n)) / δ
  have hs : 0 ≤ s := div_nonneg (by linarith) hδ.le
  have reducible (S : Finset (Fin n)) (large : ⌊s⌋₊ < #S) : ∃ T ⊆ S, Reducible F v T := by
    rw [Nat.floor_lt hs, div_lt_iff₀ hδ] at large
    refine exists_reducible triples (by omega) ?_
    calc (4 * rainbowDegree n + 3) * n < #S * δ * n :=
          mul_lt_mul_of_pos_right (by linarith [rainbowDegree_le four]) (by linarith)
      _ ≤ #S * m := by rw [mul_assoc]; gcongr
  have nonneg : 0 ≤ log (1 + n) := log_nonneg (by linarith)
  have length : log (1 + n) ≤ 2 * log₂ n :=
    (log_le_logb_two (by linarith)).trans (log₂_le_of_le_pow 2 (by linarith) (by nlinarith))
  calc (k : ℝ) ≤ 12 * ⌊s⌋₊ * (log (1 + n) + log (1 + n) ^ 2) := by simpa using dim_le_of_reducible span reducible
    _ ≤ 12 * s * (5 * log₂ n ^ 2) :=
      mul_le_mul (by linarith [Nat.floor_le hs]) (by nlinarith) (by positivity) (by positivity)
    _ = _ := by simp only [s]; ring

end AnyField

open AnyField in
/-- Theorem 1.4 needs only a corrector that succeeds on average. -/
theorem IsCorrectableOnAverage.dim_le {F : Type} [Field F] [DecidableEq F] {n : ℕ} {ρ ε : ℝ}
    {C : LinearCode F (Fin n)} (h : IsCorrectableOnAverage 3 ρ ε (C : Set (Fin n → F))) (hε : BeatsGuessing F ε)
    (four : 4 ≤ n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : C.dim ≤ 321600 / ρ * log₂ n ^ 3 * log₂ (log₂ n) := by
  obtain ⟨N, m, v, longer, shorter, hm, span, triples⟩ := h.exists_normal_form hε hρ hρ1
  have two := two_le_log₂ four
  have two' := two_le_log₂ (four.trans longer)
  have one' := one_le_logb one_lt_two two'
  have inner : log₂ N ≤ 2 * log₂ n := log₂_le_of_le_pow 2 (Nat.cast_pos.2 (by omega)) (by norm_cast; nlinarith)
  have outer : log₂ (log₂ N) ≤ 2 * log₂ (log₂ n) := log₂_le_of_le_pow 2 (by linarith) (by nlinarith)
  calc (C.dim : ℝ) ≤ 4020 / (ρ / 5) * log₂ N ^ 3 * log₂ (log₂ N) :=
        dim_le_of_hasTriples span triples (four.trans longer) (by positivity) hm
    _ ≤ 4020 / (ρ / 5) * (2 * log₂ n) ^ 3 * (2 * log₂ (log₂ n)) := by gcongr
    _ = _ := by field_simp; ring

/-- **Theorem 1.4.** -/
theorem anyFieldBound : AnyFieldBound :=
  ⟨321600, fun _ _ _ _ _ _ _ four hρ hρ1 hε h =>
    let ⟨_, larger, beats⟩ := exists_between (lt_sub_comm.1 hε)
    (h.onAverage larger).dim_le (lt_sub_comm.1 beats) four hρ hρ1⟩

end ThreeQueryLCC
