import ThreeQueryLCC.Basic
import ThreeQueryLCC.Correctors.CodeBound
import ThreeQueryLCC.Correctors.Degrees
import ThreeQueryLCC.Correctors.TreeWeights

/-!
# The bound for smooth correctors (Theorem 8.3), given the fixed vectors

This file states Theorem 8.3, reduces it to finding fixed vectors, and deduces the bound for all correctors from it.
The fixed vectors are found in `Odd` and `Even`.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Real
open Finset hiding card
open Fintype (card)

variable {q : ℕ} {ε₀ : ℝ}

/-- The conclusion of **Theorem 8.3**, for `q` queries and error at most `ε₀`. Here `card A / δ` is the paper's `ν`. -/
def SmoothBound (q : ℕ) (ε₀ : ℝ) : Prop :=
  ∃ K : ℕ, ∀ {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ} {δ ε : ℝ} {C : Set (Fin n → A)},
    2 ≤ n → 0 < δ → δ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → IsSmooth q δ ε C →
    bits C ≤ (card A / δ * exp (ε * (card A / δ))) ^ K * (n : ℝ) ^ (1 - 2 / (q - 1) : ℝ) * log₂ n ^ 2

section Scales

variable {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] {δ B u : ℝ}

theorem SmoothMap.scales [Nonempty ι] [Nontrivial A] (T : SmoothMap q δ ι A) (hq : 3 ≤ q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    T.Scales ((card A / δ) ^ (5 * q)) ((card ι : ℝ) ^ ((q - 1 : ℕ) : ℝ)⁻¹) := by
  have hn : (1 : ℝ) ≤ card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hν := two_le_card_div (A := A) hδ hδ1
  have hA : card A ≤ card A / δ := le_div_self (Nat.cast_nonneg _) hδ hδ1
  have hδν : 1 / δ ≤ card A / δ := by gcongr; exact Nat.one_le_cast.2 Fintype.card_pos
  generalize card A / δ = ν at *
  have power {k : ℕ} (hk : k ≤ 5 * q) : ν ^ k ≤ ν ^ (5 * q) := pow_le_pow_right₀ (by linarith) hk
  have ones (_ : Fin q) : SizeLE (fun _ : ι × A => 1) ν := SizeLE.one.mono hA
  refine ⟨hq, one_le_rpow hn (by positivity), rpow_inv_natCast_pow (by positivity) (by omega), ?_,
    hA.trans (by simpa using power (k := 1) (by omega)), fun i => ?_, fun i h j => ?_⟩
  · rw [pow_mul]
    gcongr
    grw [← hν]
    norm_num
  · refine (le_abs_self _).trans (le_trans ?_ (power (k := q) (by omega)))
    simpa [SmoothMap.eval] using (T.sizeLE_eval ones).abs_le i
  · calc _ ≤ ν ^ (q - 1) / (δ * card ι) := (le_abs_self _).trans (by
          simpa [SmoothMap.slot] using
            SizeLE.abs_le (Y := fun i => T.slot h (fun _ _ => 1) i j) ((T.isTame_slot h ones).column · j) i)
      _ = ν ^ (q - 1) * (1 / δ) / card ι := by field_simp
      _ ≤ _ := by grw [hδν, ← pow_succ, power (k := q - 1 + 1) (by omega)]

theorem SmoothMap.Scales.cost_le {T : SmoothMap q δ ι A} (S : T.Scales B u) (hn : (2 : ℝ) ≤ card ι) (k : ℕ) :
    log (card ι) + B ^ k * cost B u (card ι) ≤ B ^ (k + 7) * (card ι / u ^ 2) * log (card ι) := by
  have hB : 1 ≤ B := by linarith [S.two_le]
  have hu := S.one_le
  have hlog := half_le_log hn
  have copies : 1 ≤ card ι / u ^ 2 := (one_le_div (by positivity)).2 (S.pow_le_length (by have := S.three_le; omega))
  generalize (card ι : ℝ) = n at *
  have dimension : log (3 * (B ^ 3 * n / u ^ 2) * n) ≤ 7 * B ^ 3 * log n := by
    have cube : 1 ≤ B ^ 3 := one_le_pow₀ hB
    have : log (3 * (B ^ 3 * n / u ^ 2)) ≤ log (3 * B ^ 3 * n) := by
      rw [mul_assoc]
      gcongr
      exact div_le_self (by positivity) (one_le_pow₀ hu)
    rw [log_mul (by positivity) (by positivity)]
    nlinarith [log_mul_le (c := 3 * B ^ 3) (by linarith) hn]
  calc _ ≤ B ^ (k + 6) * (n / u ^ 2) * log n + B ^ k * (3 * (B ^ 3 * n / u ^ 2) * (7 * B ^ 3 * log n)) := by
        rw [cost, readCost]
        gcongr ?_ + _ * (_ * ?_)
        exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) copies)
    _ = B ^ (k + 6) * 22 * (n / u ^ 2) * log n := by ring
    _ ≤ _ := by rw [pow_succ B (k + 6)]; gcongr; linarith [S.large]

end Scales

/-- It remains to find the fixed vectors, with matrices that can be applied with `≲ n / u ^ 2` copies. -/
theorem SmoothBound.of_fixedVectors (hq : 3 ≤ q) (hε₀ : ε₀ ≤ 1 / 4) (k : ℕ)
    (fixed : ∀ {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] [Nonempty ι] {δ ε B u : ℝ}
      {T : SmoothMap q δ ι A} {C : Set (ι → A)}, 0 < δ → 0 ≤ ε → ε ≤ ε₀ → T.Scales B u → (∀ x ∈ C, T.Corrects ε x) →
      HasFixedVectors δ ε (B ^ k * cost B u (card ι)) C) : SmoothBound q ε₀ := by
  obtain ⟨K, bound⟩ := HasFixedVectors.bits_le
  refine ⟨2 * (K + 5 * q * (k + 7)), fun {A _ _ _ n δ ε C} hn hδ hδ1 hε hε' smooth => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hlog := half_le_log hn'
  obtain ⟨T, corrects⟩ := smooth.exists_smoothMap hδ hδ1
  have S := T.scales hq (half_pos hδ) (by linarith)
  have main := bound hn (half_pos hδ) (by linarith) hε (hε'.trans hε₀)
    (by simpa using smooth.distance hδ (hε'.trans hε₀)) (fixed (half_pos hδ) hε hε' S corrects)
  have cheap := S.cost_le (by simpa using hn) k
  have copies : n / ((n : ℝ) ^ ((q - 1 : ℕ) : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (1 - 2 / (q - 1) : ℝ) := by
    rw [rpow_sub (by positivity), rpow_one, ← rpow_natCast, ← rpow_mul n.cast_nonneg, Nat.cast_sub (by omega)]
    simp [div_eq_inv_mul]
  rw [Fintype.card_fin] at main cheap
  rw [copies] at cheap
  grw [main, cheap]
  have hν := two_le_card_div (A := A) hδ hδ1
  rw [show card A / (δ / 2) = 2 * (card A / δ) by field_simp]
  generalize card A / δ = ν at hν
  have halved : 2 * ν * exp (ε * (2 * ν)) ≤ (ν * exp (ε * ν)) ^ 2 := by
    rw [mul_pow, ← exp_nat_mul, sq]
    gcongr ?_ * _ * exp ?_
    push_cast
    linarith
  have base := (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))).trans halved
  generalize (ν * exp (ε * ν)) = W at halved base
  calc _ ≤ (W ^ 2) ^ K * (log₂ n * (((W ^ 2) ^ (5 * q)) ^ (k + 7) * (n : ℝ) ^ (1 - 2 / (q - 1) : ℝ) * log₂ n)) := by
        have le := log_le_logb_two (x := n) (by linarith)
        have : 0 ≤ log₂ n := by linarith
        gcongr
    _ = _ := by ring

/-- Smoothing a corrector (Lemma 8.2) turns Theorem 8.3 into a bound for all locally correctable codes. -/
theorem SmoothBound.bits_le (h : SmoothBound q ε₀) (hq : 1 ≤ q) (h0 : 0 ≤ ε₀) (h1 : ε₀ ≤ 1) : ∃ K : ℝ,
    ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (ρ ε : ℝ) (C : Set (Fin n → A)),
      2 ≤ n → 0 < ρ → ρ ≤ 1 → ε ≤ ε₀ → IsLCC q ρ ε C →
      bits C ≤ exp (K * card A ^ q / ρ) * (n : ℝ) ^ (1 - 2 / (q - 1) : ℝ) * log₂ n ^ 2 := by
  obtain ⟨K, bound⟩ := h
  refine ⟨4 * K, fun A _ _ _ n ρ ε C hn hρ hρ1 hε lcc => ?_⟩
  have hA : (1 : ℝ) ≤ card A := Nat.one_le_cast.2 Fintype.card_pos
  refine (bound hn (by positivity) ?_ h0 le_rfl (isSmooth_of_isLCC (lcc.mono hε) hρ)).trans ?_
  · rw [div_le_one (by positivity)]
    nlinarith [le_self_pow₀ hA (show q ≠ 0 by omega)]
  gcongr ?_ * _ * _
  have hν : 0 ≤ 2 * (card A : ℝ) ^ q / ρ := by positivity
  rw [show card A / (ρ * card A / (2 * card A ^ q)) = 2 * card A ^ q / ρ by field_simp,
    show 4 * K * card A ^ q / ρ = K * (2 * card A ^ q / ρ + 2 * card A ^ q / ρ) by ring, exp_nat_mul, exp_add]
  generalize 2 * (card A : ℝ) ^ q / ρ = ν at hν
  gcongr
  exacts [by linarith [add_one_le_exp ν], mul_le_of_le_one_left hν h1]

end ThreeQueryLCC.Correctors
