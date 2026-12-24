import KRW.Elementary.Design
import KRW.Formulas.Counting

/-! # Some table makes the function hard (Lemma B.5) -/

noncomputable section

namespace KRW.Elementary

open Complexity Filter

/-- **Lemma B.5.** Suppose that the function `g T` can be asked whether a given codeword is a given row of `T`. Then it determines
the table, which holds `Ω(n²)` bits. So for some table, it needs `Ω(n² / log n)` leaves over the full binary basis. -/
theorem exists_hard_table {q : ℕ} (hq : 0 < q) : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ {K ι : Type} [Fintype K] [Fintype ι] {r : ℕ} (S : Design K q r) (g : (K → K → F2) → BoolFn ι),
      n ≤ 6 * Fintype.card K → Fintype.card ι ≤ n → (∀ i w, S.IsCodeword w → ∃ x, ∀ T, g T x = true ↔ w ≠ T i) →
      ∃ T, (∀ i, S.IsCodeword (T i)) ∧ ∀ F : BinaryFormula ι, F.eval = g T → c * n ^ 2 / lg n ≤ F.size := by
  classical
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨c, hc, value⟩ : ∃ c > (0 : ℝ), q * c = 1 / 864 := ⟨1 / (864 * q), by positivity, by field_simp⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 16, eventually_lg_le one_pos (108 * q)] with n large log
  intro K ι _ _ r S g hK hι asks
  by_contra! easy
  have one := one_le_lg (show 2 ≤ n by omega)
  set s := ⌊c * n ^ 2 / lg n⌋₊
  have hs : s * lg n ≤ c * n ^ 2 := (le_div_iff₀ (by linarith)).1 (Nat.floor_le (by positivity))
  have base : 4 * (Fintype.card ι + 2 + 2 * s) ≤ n ^ 3 := by
    have : (s : ℝ) ≤ n ^ 2 :=
      (le_mul_of_one_le_right s.cast_nonneg one).trans (hs.trans (mul_le_of_le_one_left (by positivity) (by nlinarith)))
    have : s ≤ n ^ 2 := by exact_mod_cast this
    linarith [Nat.mul_le_mul_left n large, Nat.mul_le_mul_left (n ^ 2) large]
  -- Different tables give different functions, and all of these have formulas of size `s`.
  have distinct : Function.Injective fun T : K → {w // S.IsCodeword w} => g fun i => T i := fun T T' same => funext fun i => by
    obtain ⟨x, hx⟩ := asks i (T i) (T i).2
    have := congrArg (· x = true) same
    simpa [hx, Subtype.ext_iff] using this
  have count := BinaryFormula.card_le (A := .univ) (s := s) distinct fun T _ =>
    (easy _ fun i => (T i).2).imp fun F hF => ⟨hF.1, Nat.le_floor hF.2.le⟩
  replace count := lg_mono (count.trans (Nat.pow_le_pow_left base _))
  rw [Finset.card_univ, Fintype.card_fun, ← Nat.card_eq_fintype_card, lg_pow, lg_pow, lg_pow] at count
  push_cast at count
  have hK : (n : ℝ) ≤ 6 * Fintype.card K := by exact_mod_cast hK
  have large : (16 : ℝ) ≤ n := by exact_mod_cast large
  have : (n : ℝ) * n ≤ 36 * q * (12 * (c * n ^ 2) + 3 * lg n) :=
    calc (n : ℝ) * n ≤ 6 * Fintype.card K * (6 * (q * lg (Nat.card {w // S.IsCodeword w}))) :=
          mul_le_mul hK (by linarith [S.rate]) n.cast_nonneg (by positivity)
      _ = 36 * q * (Fintype.card K * lg (Nat.card {w // S.IsCodeword w})) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [congrArg (· * (n : ℝ) ^ 2) value, mul_le_mul_of_nonneg_left large n.cast_nonneg]

end KRW.Elementary
