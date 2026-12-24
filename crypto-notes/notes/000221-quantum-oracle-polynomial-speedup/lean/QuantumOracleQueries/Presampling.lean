import QuantumOracleQueries.Presampling.Mixture
import QuantumOracleQueries.Presampling.OnePiece
import QuantumOracleQueries.Statements.PartII
import Shared.LinearAlgebra.Logb

/-!
# Section 9: presampling

Theorem 9.1 is put together from three steps, which are in the folder `Presampling`:

* `exists_decomposition`: the oracles with a given advice split into pieces, each of which is fixed on at most `P` positions
  and looks nearly uniform on the others;
* `IsPiece.fools`: quantum queries cannot tell such a piece from the source that fixes the same positions;
* `Decomposition.advantage_le`: so they cannot tell the real oracle from the mixture of these sources.

What is left for this file is the choice of parameters, and the arithmetic that leads to the conjecture.
-/

noncomputable section
namespace QuantumOracleQueries
open Real (logb)

/-! ## Theorem 9.1 -/

/-- There is nothing to prove if the algorithm makes no query, if there is only one oracle, or if the bound is at least one. -/
theorem CanBePresampled.of_nontrivial {N M S P : ℕ} [NeZero M] {ζ : (Fin N → Fin M) → BitString S} {bound : ℕ → ℝ}
    {source : BitString S → Law (Fin N → Fin M)} (mixture : ∀ z, IsBitFixingMixture P (source z)) (nonneg : ∀ T, 0 ≤ bound T)
    (h : ∀ T A, (∀ z, (A z).queries ≤ T) → 1 ≤ T → 2 ≤ M → bound T < 1 → presamplingAdvantage ζ source A ≤ bound T) :
    CanBePresampled ζ P bound := by
  refine ⟨source, mixture, fun T A few => ?_⟩
  have blind (same : ∀ z H G, (A z).run G = (A z).run H) : presamplingAdvantage ζ source A ≤ bound T := by
    have ignore (H) : (source (ζ H)).bind (A (ζ H)).run = (A (ζ H)).run H :=
      (Law.bind_congr _ (same _ H)).trans (Law.bind_const _ _)
    simpa only [presamplingAdvantage, ignore, sub_self, abs_zero] using nonneg T
  obtain rfl | hT := T.eq_zero_or_pos
  · exact blind fun z _ _ => by unfold QuantumQueryAlgorithm.run; rw [Nat.le_zero.1 (few z)]; rfl
  obtain hM | hM := lt_or_ge M 2
  · exact blind fun z H G => congrArg _ (funext fun i => Fin.ext (by omega))
  obtain small | large := lt_or_ge (bound T) 1
  exacts [h T A few hT hM small, (close_one _ _ _).trans large]

/-- With `B = S + ⌈log P⌉`, at most a fraction `1 / P` of the oracles is left over. -/
theorem exists_density_exponent (S : ℕ) {P : ℕ} (hP : 2 ≤ P) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2 * (S + logb 2 P) ∧ (2 ^ S / 2 ^ B : ℝ) ≤ 1 / P := by
  have real : (2 : ℝ) ≤ P := by exact_mod_cast hP
  refine ⟨S + Nat.clog 2 P, Nat.add_pos_right _ (Nat.clog_pos one_lt_two hP), ?_, ?_⟩
  · push_cast
    linarith [Real.clog_two_lt_logb_add_one P, Real.one_le_logb one_lt_two real, S.cast_nonneg (α := ℝ)]
  · rw [pow_add, ← div_div, div_self (by positivity)]
    exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast Nat.le_pow_clog one_lt_two P)

/-- **Theorem 9.1.** The pieces have density `2⁻ᴮ`, and the trees have error `ε = B x` for `x = (T⁵ / P)^(1/4)`. -/
theorem presampling : Presampling := by
  refine ⟨2 ^ 31, fun N M S P _ ζ hP => ?_⟩
  have P_pos : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have log_P := Real.logb_natCast_nonneg one_le_two P
  obtain ⟨B, hB, B_le, rare⟩ := exists_density_exponent S hP
  obtain ⟨D⟩ := exists_decomposition (P := P) hB (by omega) ζ
  refine .of_nontrivial D.isBitFixingMixture (fun T => by positivity) fun T A few hT _ small => ?_
  have fourth : ((T ^ 5 / P : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = T ^ 5 / P := by
    simpa using Real.rpow_inv_natCast_pow (n := 4) (by positivity : (0 : ℝ) ≤ T ^ 5 / P)
  have pos : 0 < (T ^ 5 / P : ℝ) ^ (1 / 4 : ℝ) := by positivity
  generalize (T ^ 5 / P : ℝ) ^ (1 / 4 : ℝ) = x at *
  -- The bound is below one, so `1 / P ≤ x ≤ ε ≤ 1`, and every term of the advantage is `O(ε)`.
  have ε_le := mul_le_mul_of_nonneg_right B_le pos.le
  have le_ε : x ≤ B * x := le_mul_of_one_le_left pos.le (Nat.one_le_cast.2 hB)
  have inverse : 1 / P ≤ x := calc
    (1 / P : ℝ) ≤ T ^ 5 / P := by gcongr; exact one_le_pow₀ (Nat.one_le_cast.2 hT)
    _ ≤ x := fourth ▸ pow_le_of_le_one pos.le (by linarith) four_ne_zero
  have rarer : (1 / 2 ^ B : ℝ) ≤ 2 ^ S / 2 ^ B := by gcongr; exact one_le_pow₀ one_le_two
  calc presamplingAdvantage ζ D.source A
      ≤ 2 * (B * x) + 6 / 2 ^ B + 2 ^ 29 * B ^ 4 * (T ^ 5 / P) / (B * x) ^ 3 + Fintype.card (BitString S) / 2 ^ B :=
        D.advantage_le (by positivity) fun z _ _ piece => piece.fools (A z) hB hT (few z) (by positivity) (by linarith)
    _ = (2 + 2 ^ 29) * (B * x) + 6 * (1 / 2 ^ B) + 2 ^ S / 2 ^ B := by
        rw [← fourth, show (Fintype.card (BitString S) : ℝ) = 2 ^ S by simp]; field_simp; ring
    _ ≤ _ := by linarith

/-! ## The conjecture -/

/-- Any decrease of the exponent absorbs a logarithm. -/
theorem exists_absorb_logarithm {C C' : ℝ} (lt : C < C') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S P : ℝ, 0 ≤ S → 1 ≤ P → (S + 1 + logb 2 P) / P ^ C' ≤ K * (S + 1) * (1 / P) ^ C := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ C' = d + C := ⟨C' - C, sub_pos.2 lt, by ring⟩
  have log_two := Real.log_pos one_lt_two
  refine ⟨1 + 1 / d / Real.log 2, by positivity, fun S P hS hP => ?_⟩
  have pos : 0 < P := by linarith
  have power := Real.one_le_rpow hP hd.le
  have log : Real.log P ≤ (S + 1) * P ^ d / d :=
    (Real.log_le_rpow_div pos.le hd).trans (by gcongr; exact le_mul_of_one_le_left (by positivity) (by linarith))
  calc _ = ((S + 1) * 1 + Real.log P / Real.log 2) / P ^ (d + C) := by rw [mul_one, logb]
    _ ≤ ((S + 1) * P ^ d + (S + 1) * P ^ d / d / Real.log 2) / P ^ (d + C) := by gcongr
    _ = _ := by rw [Real.rpow_add pos, Real.div_rpow zero_le_one pos.le, Real.one_rpow]; field_simp

/-- **The conjecture of Guo, Li, Liu and Zhang.** Whenever its bound is below one, so is `T / P^(1/5)`, which is then at least
`(T⁵ / P)^(1/4)`. -/
theorem presampling_conjecture : PresamplingConjecture := by
  intro C hC lt
  obtain ⟨K₁, presample⟩ := presampling
  obtain ⟨K₂, hK₂, absorb⟩ := exists_absorb_logarithm lt
  obtain ⟨K, one_le, le_K⟩ : ∃ K, 1 ≤ K ∧ K₁ ≤ K := ⟨max 1 K₁, le_max_left _ _, le_max_right _ _⟩
  refine ⟨K * K₂, fun N M S P _ ζ hP => ?_⟩
  have log_M := Real.logb_natCast_nonneg one_le_two M
  have log_P := Real.logb_natCast_nonneg one_le_two P
  have factor : 1 ≤ K * (S + 1 + logb 2 P) :=
    one_le_mul_of_one_le_of_one_le one_le (by linarith [S.cast_nonneg (α := ℝ)])
  -- The conjectured bound is at least `K (S + 1 + log P) T / P^(1/5)`.
  have weaker (T : ℕ) (hM : 2 ≤ M) :
      K * (S + 1 + logb 2 P) * (T / (P : ℝ) ^ (1 / 5 : ℝ)) ≤ K * K₂ * (S + 1) * T * (logb 2 M / P) ^ C := calc
    _ = K * T * ((S + 1 + logb 2 P) / (P : ℝ) ^ (1 / 5 : ℝ)) := by ring
    _ ≤ K * T * (K₂ * (S + 1) * (1 / P : ℝ) ^ C) :=
      mul_le_mul_of_nonneg_left (absorb S P S.cast_nonneg (Nat.one_le_cast.2 hP)) (by positivity)
    _ ≤ K * T * (K₂ * (S + 1) * (logb 2 M / P) ^ C) := by gcongr; exact Real.one_le_logb one_lt_two (by exact_mod_cast hM)
    _ = _ := by ring
  have root (T : ℕ) (hM : 2 ≤ M) := (le_mul_of_one_le_left (by positivity) factor).trans (weaker T hM)
  obtain rfl | hP := hP.eq_or_lt
  · -- For `P = 1` it is at least one.
    refine .of_nontrivial (source := fun _ => fake []) (fun _ => ⟨.pure [], by simp, rfl⟩) (fun T => by positivity)
      fun T _ _ hT hM small => absurd ((root T hM).trans_lt small) ?_
    rw [Nat.cast_one, Real.one_rpow, div_one]
    exact not_lt.2 (Nat.one_le_cast.2 hT)
  obtain ⟨source, mixture, close⟩ := presample N M S P ζ hP
  refine .of_nontrivial mixture (fun T => by positivity) fun T A few _ hM small =>
    (close T A few).trans ((weaker T hM).trans' ?_)
  have fifth : (T ^ 5 / P : ℝ) = (T / (P : ℝ) ^ (1 / 5 : ℝ)) ^ 5 := by
    rw [div_pow, ← Real.rpow_natCast (_ ^ (1 / 5 : ℝ)), ← Real.rpow_mul P.cast_nonneg]; norm_num
  have smaller : (T ^ 5 / P : ℝ) ^ (1 / 4 : ℝ) ≤ T / (P : ℝ) ^ (1 / 5 : ℝ) := by
    rw [fifth, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_self_of_le_one (by positivity) ((root T hM).trans small.le) (by norm_num)
  exact mul_le_mul (mul_le_mul le_K (by linarith) (by positivity) (by positivity)) smaller (by positivity) (by positivity)

end QuantumOracleQueries
