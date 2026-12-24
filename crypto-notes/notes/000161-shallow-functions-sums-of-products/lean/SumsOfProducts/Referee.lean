import SumsOfProducts.Referee.Bilinear
import SumsOfProducts.Referee.Division
import SumsOfProducts.Referee.Fraction
import SumsOfProducts.Referee.ShortMaps
import SumsOfProducts.Tools.Counting

/-!
# A referee and a team (Section 7)

Any function can be divided between a referee, who sees only a digest, and a small team. There are three steps.

* `exists_short_exposing`: a nearly linear number of masked bilinear forms let the referee lower the degree by one.
* `Exposing.fraction`: with an error-correcting code, the same forms lower the degree by a fraction.
* `divides_of_exposing`: this step and its mirror image deal out every monomial before the team is used up.
-/

noncomputable section

namespace SumsOfProducts

open Filter

/-- **Lemma 7.8.** A team of at most `u` members can share any function of strings of `n ≤ u ^ A` bits with a referee,
and the masked strings are only `u` times as long. -/
theorem exists_division (A : ℕ) : ∀ᶠ u : ℕ in atTop, ∃ k, 0 < k ∧ k ≤ u ∧ ∀ n, 0 < n → n ≤ u ^ A →
    ∃ (O O' : Type) (_ : Fintype O) (_ : Fintype O') (B : O → Fin n → Fin k × Fin n → 𝔽₂)
      (B' : O' → Fin n → Fin n ⊕ O → 𝔽₂), Fintype.card O ≤ n * u ∧ Fintype.card O' ≤ n * u ∧ Divides B B' := by
  filter_upwards [eventually_exists_root (κ := 8) (by omega) ((Referee.exists_short_exposing (2 * 8 * A + 7)).and
    ((Referee.eventually_pow_lt_two_pow (2 * 8 * A + 7)).and (eventually_ge_atTop 12288)))] with u root
  obtain ⟨t, ⟨maps, logarithm, large⟩, -, lower, upper⟩ := root
  have t_pos : 0 < t := by omega
  have power {i j : ℕ} (h : i ≤ j := by omega) : t ^ i ≤ t ^ j := Nat.pow_le_pow_right t_pos h
  refine ⟨t ^ 5, by positivity, le_trans power lower, fun n pos short => ?_⟩
  have longest : n * t ^ 7 ≤ t ^ (2 * 8 * A + 7) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (short.trans (Nat.pow_le_pow_left upper A))
  have length_x (i : ℕ) : Fintype.card (Fin n) ≤ n * t ^ i :=
    (Fintype.card_fin n).trans_le (Nat.le_mul_of_pos_right n (by positivity))
  have length_y : Fintype.card (Fin (t ^ 5) × Fin n) ≤ n * t ^ 5 := by simp [mul_comm]
  have short_y : n * t ^ 5 ≤ t ^ (2 * 8 * A + 7) := le_trans (Nat.mul_le_mul_left n power) longest
  obtain ⟨O, _, B, outputs, exposing⟩ := maps (n * t ^ 5) _ _ (by positivity) short_y (length_x 5) length_y
  have length_v : Fintype.card (Fin n ⊕ O) ≤ n * t ^ 7 :=
    calc _ ≤ n * t ^ 6 + n * t ^ 5 * t := Fintype.card_sum.trans_le (Nat.add_le_add (length_x 6) outputs)
      _ = n * t ^ 6 * 2 := by ring
      _ ≤ n * t ^ 6 * t := Nat.mul_le_mul_left _ (by omega)
      _ = n * t ^ 7 := by ring
  obtain ⟨O', _, B', outputs', exposing'⟩ := maps (n * t ^ 7) _ _ (by positivity) longest (length_x 7) length_v
  have team : 3 * (32 * t) ^ 2 + (3 * (32 * t) * t) ^ 2 ≤ t ^ 5 :=
    calc _ = 3072 * t ^ 2 + 9216 * t ^ 4 := by ring
      _ ≤ 12288 * t ^ 4 := by have : t ^ 2 ≤ t ^ 4 := power; omega
      _ ≤ t ^ 5 := (Nat.mul_le_mul_right _ large).trans_eq (pow_succ' t 4).symm
  have fits {i : ℕ} (h : i < 8) : n * t ^ i * t ≤ n * u := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left n ((power h).trans lower)
  exact ⟨O, O', inferInstance, inferInstance, B, B', outputs.trans (fits (by omega)), outputs'.trans (fits (by omega)),
    Referee.divides_of_exposing (exposing.fraction t_pos) (exposing'.fraction t_pos) (by omega) team
      ((length_y.trans short_y).trans_lt logarithm) ((length_v.trans longest).trans_lt logarithm)⟩

end SumsOfProducts
