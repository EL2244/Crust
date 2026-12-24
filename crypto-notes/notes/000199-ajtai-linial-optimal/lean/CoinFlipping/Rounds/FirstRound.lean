import CoinFlipping.Background.Averaging
import CoinFlipping.LongMessages
import CoinFlipping.ManyValues
import CoinFlipping.Rounds.Power
import Shared.LinearAlgebra.Numerical

/-!
# Steering one round of a protocol

A round is a product of countable spaces, so Theorems 1.2 and 10.1 apply to it.
-/

namespace CoinFlipping

open MeasureTheory Real

variable {n N : ℕ} {Msg V : Type}

theorem forceProb_toMeasure (ν : Fin n → PMF ℕ) (Q : Finset (Fin n)) (g : (Fin n → ℕ) → V) (b : V) :
    forceProb (fun i => (ν i).toMeasure) Q g b = prob (independent ν) (CanForce Q g b) := by
  have product : (Measure.pi fun i => (ν i).toMeasure) = (independent ν).toMeasure :=
    Measure.ext_of_singleton fun x => by simp [PMF.toMeasure_apply_singleton, independent_apply]
  rw [forceProb, product, Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure, ← prob, prob_not, sub_sub_cancel]

/-- Numbering the possible messages turns a function of a round into a function on a product space. -/
theorem exists_product_space (μ : Fin n → PMF Msg) (f : (Fin n → Msg) → V) :
    ∃ (ν : Fin n → PMF ℕ) (g : (Fin n → ℕ) → V), ∀ Q b,
      forceProb (fun i => (ν i).toMeasure) Q g b ≤ prob (independent μ) (CanSteer μ Q (f · = b)) := by
  choose e range using fun i => (μ i).support_countable.exists_eq_range (μ i).support_nonempty
  refine ⟨fun i => (μ i).map (Function.invFun (e i)), fun z => f fun i => e i (z i), fun Q b => ?_⟩
  rw [forceProb_toMeasure, ← independent_map, prob_map]
  refine prob_mono fun x hx ⟨z, hz, hb⟩ => ⟨fun i => e i (z i), fun i hi => ?_, fun i => (range i).ge ⟨_, rfl⟩, hb⟩
  exact (congrArg (e i) (hz i hi)).trans (Function.invFun_eq ((range i).le (mem_support_independent.1 hx i)))

/-- Theorem 1.2, for a round. -/
theorem steer_two_values {η : ℝ} (hn : 2 ≤ n) (hη : 0 < η) (hη' : η < 1 / 2) (μ : Fin n → PMF Msg)
    (f : (Fin n → Msg) → Bool) : ∃ (b : Bool) (Q : Finset (Fin n)), Q.card ≤ 10 ^ 8 / η ^ 4 * (n / logb 2 n ^ 2) ∧
      1 - η ≤ prob (independent μ) (CanSteer μ Q (f · = b)) := by
  obtain ⟨ν, g, le⟩ := exists_product_space μ f
  obtain ⟨b, Q, small, forces⟩ := longMessages n η hn hη hη' _ (fun i => (ν i).toMeasure) g .of_discrete
  exact ⟨b, Q, small, forces.trans (le Q b)⟩

/-- With `β = η = 1 / N` and at most `2 ^ (2N - 1)` values, Theorem 10.1 chooses at most `2 ^ N⁴ / N` players. -/
theorem chosen_players_le {M : ℕ} (hN : 512 ≤ N) (M0 : 0 < M) (hM : 2 * M ≤ 2 ^ (2 * N)) :
    (40 / (1 / N : ℝ)) ^ ⌈24 * log (2 * M) / (1 / N * (1 / N))⌉₊ * N ≤ 2 ^ N ^ 4 := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have exponent : ⌈24 * log (2 * M) / (1 / N * (1 / N))⌉₊ ≤ 34 * N ^ 3 := by
    have : log (2 * M) ≤ log (2 ^ (2 * N)) := log_le_log (by positivity) (by exact_mod_cast hM)
    rw [log_pow] at this
    rw [Nat.ceil_le, div_le_iff₀ (by positivity), show ((34 * N ^ 3 : ℕ) : ℝ) * (1 / N * (1 / N)) = 34 * N by
      push_cast; field_simp]
    push_cast at this
    linarith [mul_lt_mul_of_pos_left log_two_lt_d9 N0]
  have base : (40 * N) ^ 34 * 2 ≤ 2 ^ N := by
    clear * - hN
    induction N, hN using Nat.le_induction with
    | base => decide +kernel
    | succ N hN ih =>
      have : (512 * (40 * (N + 1))) ^ 34 ≤ (513 * (40 * N)) ^ 34 := Nat.pow_le_pow_left (by omega) 34
      rw [mul_pow 512, mul_pow 513] at this
      generalize (40 * N) ^ 34 = a, (40 * (N + 1)) ^ 34 = b at *
      omega
  rw [show 40 / (1 / N : ℝ) = 40 * N by field_simp]
  generalize ⌈24 * log (2 * M) / (1 / N * (1 / N))⌉₊ = s at exponent
  exact_mod_cast calc
    (40 * N) ^ s * N ≤ (40 * N) ^ (34 * N ^ 3) * 2 ^ N ^ 3 := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) exponent) ((Nat.le_self_pow (by omega) N).trans Nat.lt_two_pow_self.le)
    _ = ((40 * N) ^ 34 * 2) ^ N ^ 3 := by rw [pow_mul, ← mul_pow]
    _ ≤ (2 ^ N) ^ N ^ 3 := Nat.pow_le_pow_left base _
    _ = 2 ^ N ^ 4 := by rw [← pow_mul, ← pow_succ']

/-- Among `2 ^ N⁴` players or more, a fraction `3 / N` can force one of `2 ^ (2N - 1)` values. -/
theorem steer_many_values [Fintype V] (hN : 512 ≤ N) (hn : 2 ^ N ^ 4 ≤ n) (hV : 2 * Fintype.card V ≤ 2 ^ (2 * N))
    (μ : Fin n → PMF Msg) (f : (Fin n → Msg) → V) : ∃ (b : V) (Q : Finset (Fin n)), (Q.card : ℝ) ≤ 3 / N * n ∧
      1 - 2 / N ≤ prob (independent μ) (CanSteer μ Q (f · = b)) := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have pos : (0 : ℝ) < 1 / N := by positivity
  have le_one : (1 / N : ℝ) ≤ 1 := (div_le_one N0).2 (Nat.one_le_cast.2 (by omega))
  let e := Fintype.equivFin V
  obtain ⟨ν, g, le⟩ := exists_product_space μ fun x => e (f x)
  obtain ⟨b, H, small, forces⟩ :=
    manyValues n _ _ _ pos le_one pos le_one _ (fun i => (ν i).toMeasure) g .of_discrete
  obtain ⟨R, hR, forces⟩ := exists_fixed_subset ((Nat.two_pow_pos _).trans_le hn) pos le_one pos
    (fun _ => prob_le_one _ _) (forces.trans (Law.ex_mono _ fun R => le (H ∪ R) b))
  have hH : (H.card : ℝ) ≤ n / N := (le_div_iff₀ N0).2 <|
    (mul_le_mul_of_nonneg_right small N0.le).trans ((chosen_players_le hN b.pos hV).trans (by exact_mod_cast hn))
  refine ⟨e.symm b, H ∪ R, ?_, by simpa only [Equiv.eq_symm_apply, mul_one_div] using forces⟩
  calc ((H ∪ R).card : ℝ) ≤ H.card + R.card := by exact_mod_cast Finset.card_union_le H R
    _ ≤ n / N + 2 * (1 / N) * n := add_le_add hH hR
    _ = 3 / N * n := by ring

end CoinFlipping
