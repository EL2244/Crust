import PermutedCodes.ListTest
import PermutedCodes.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# All AG codes of linear designed distance (Theorem 8.1(a))

The divisor need not be effective, so the polynomials are homogeneous. The constants are chosen in the paper's order: the
ratio `1 + 1 / u` of degree to multiplicity, small enough for Lemma 6.4; the noise rate `1 / (2 r)`, small enough that the
lists are short; and the number `k log N` of rows, large enough for the union bounds. Part (b) chooses in the same way.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Filter

variable {K : Type} [Field K] [Fintype K] {N T u : ℕ} {κ : ℝ}

/-! ## The degree -/

theorem exists_slack (hκ : κ < 1) : ∃ u : ℕ, 6 ≤ u ∧ κ * u ≤ u - 6 := by
  obtain ⟨u, hu⟩ := exists_nat_ge (6 / (1 - κ))
  exact ⟨u + 6, by omega, by push_cast; linarith [(div_le_iff₀ (sub_pos.2 hκ)).1 hu]⟩

/-- Estimate (ii). All but a fraction `1 / u` of the true points force the rest. -/
theorem IsAGCode.forces {C : LinearCode K (Fin N)} (hC : IsAGCode κ C) (hu : 6 ≤ u) (hκ : κ * u ≤ u - 6) (hN : u ≤ N)
    (hT : 0 < T) {c : Fin T → Fin N → K} (hc : ∀ t, c t ∈ C) :
    Forces (forms K T (T + T / u)) T ((T + T / u) / Fintype.card K + 1) c (N - 1 / u * N - 1) := fun Ψ hΨ S hS zeros => by
  obtain ⟨X, degree, code⟩ := hC
  refine X.vanishes_along (fun t => code (hc t)) (.inr hΨ) S zeros fun k hk le => ?_
  have u0 : (0 : ℝ) < u := Nat.cast_pos.2 (by omega)
  have poles : u * deg X.G ≤ (u - 6) * N := Int.cast_le (R := ℝ).1 <| by
    push_cast
    linarith [mul_le_mul_of_nonneg_left degree u0.le, mul_le_mul_of_nonneg_right hκ N.cast_nonneg]
  have points : ((u - 2) * N : ℤ) ≤ u * #S := Int.cast_le (R := ℝ).1 <| by
    have := mul_le_mul_of_nonneg_left hS u0.le
    rw [show (u * (N - 1 / u * N - 1) : ℝ) = u * N - N - u by field_simp] at this
    push_cast
    linarith [Nat.cast_le (α := ℝ).2 hN]
  have half : k ≤ (T + T / u) / 2 := (Nat.le_of_lt_succ hk).trans (Nat.div_le_div_left Fintype.one_lt_card two_pos)
  have small : T / u ≤ T / 6 := Nat.div_le_div_left hu (by norm_num)
  have floor := Nat.mul_div_le T u
  generalize T / u = v at *
  have left : (0 : ℤ) < T - k := by omega
  have ratio : (u * ((T + v : ℕ) - k) : ℤ) ≤ (u + 4) * (T - k) := by
    have : (4 * k : ℤ) ≤ 3 * T := by omega
    have : (u * v : ℤ) ≤ T := mod_cast floor
    push_cast
    linarith
  refine lt_of_mul_lt_mul_left ?_ (sq_nonneg (u : ℤ))
  linarith [mul_le_mul_of_nonneg_left poles (show (0 : ℤ) ≤ u * ((T + v : ℕ) - k) from mul_nonneg (by omega) (by omega)),
    mul_le_mul_of_nonneg_right ratio (show (0 : ℤ) ≤ (u - 6) * N from mul_nonneg (by omega) (by omega)),
    mul_le_mul_of_nonneg_left points (mul_nonneg (Int.natCast_nonneg u) left.le), mul_pos left (show (0 : ℤ) < N by omega)]

/-- One candidate's share of the dimension is at most `(share u) ^ T`. -/
def share (u : ℕ) : ℝ := 4 * u / (4 * u + 1)

theorem share_pos (hu : 0 < u) : 0 < share u := by have := Nat.cast_pos (α := ℝ).2 hu; unfold share; positivity

/-- Estimate (iii). -/
theorem fewZeros_share (hu : 0 < u) (hT : u ≤ T) : FewZeros (forms K T (T + T / u)) T ((T + T / u) / Fintype.card K + 1)
    (4 * (T * Real.log (Fintype.card K) + 1) * share u ^ T) := by
  have one : 0 < T / u := Nat.div_pos hT hu
  have floor : (T : ℝ) ≤ 2 * (u * (T / u : ℕ)) := by
    exact_mod_cast (by linarith [Nat.lt_mul_div_succ T hu, Nat.le_mul_of_pos_right u one] : T ≤ 2 * (u * (T / u)))
  refine fewZeros_forms (by omega) (Nat.le_add_right ..) (by linarith [Nat.div_le_self T u])
    (Nat.lt_mul_div_succ _ Fintype.card_pos) (Nat.div_lt_self (by omega) Fintype.one_lt_card) ?_ ?_
  · rw [share, div_mul_eq_mul_div, le_div_iff₀ (by positivity), Nat.cast_add]
    linarith
  · rw [share, le_div_iff₀ (by positivity)]
    linarith [Nat.one_le_cast (α := ℝ).2 hu]

/-! ## The noise rate and the number of rows -/

/-- Estimate (iv). For errors in one entry out of `r`, and `k log₂ N` rows, the error patterns and the columns each number at
most `ξ ^ T`. Here `ξ` is so close to 1 that a candidate's share pays for `n` such factors. -/
theorem exists_noise_rate (K : Type) [Field K] [Fintype K] (hu : 0 < u) {n : ℕ} (hn : n ≠ 0) :
    ∃ (ξ : ℝ) (r k : ℕ), 1 ≤ ξ ∧ 0 < r ∧ 0 < k ∧ ξ ^ n * share u < 1 ∧ (∀ N : ℕ, N ≤ ξ ^ height k N) ∧
      ∀ (ι : Type) [Fintype ι], #(errors K ι (Fintype.card ι / r)) ≤ ξ ^ Fintype.card ι := by
  obtain ⟨x, one, small⟩ :=
    _root_.exists_between ((one_lt_div (share_pos hu)).2 ((div_lt_one (by positivity)).2 (lt_add_one _)))
  obtain ⟨ξ, hξ, rfl⟩ : ∃ ξ, 1 < ξ ∧ ξ ^ n = x :=
    ⟨x ^ (n⁻¹ : ℝ), Real.one_lt_rpow one (by positivity), Real.rpow_inv_natCast_pow (by linarith) hn⟩
  obtain ⟨s, hs, lt⟩ := _root_.exists_between hξ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 2 hξ
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((Fintype.card K - 1 : ℕ) * s / (ξ - s)) hs
  refine ⟨ξ, r + 1, k + 1, hξ.le, r.succ_pos, k.succ_pos, (lt_div_iff₀ (share_pos hu)).1 small,
    le_pow_height (by linarith) (hk.le.trans (pow_le_pow_right₀ hξ.le k.le_succ)), fun ι _ => card_errors_le K ι _ hs.le ?_⟩
  have := hr.le.trans (pow_le_pow_right₀ hs.le (r.le_add_right 1))
  rw [div_le_iff₀ (sub_pos.2 lt), ← div_le_iff₀' (pow_pos (by linarith) _), div_eq_mul_inv] at this
  linarith

/-- An error of `O(1 / T)` plus an exponentially small one, for all large `N`, is `O(1 / log N)` for all `N`. -/
theorem exists_error_constant (K : Type) [Field K] [Fintype K] (a : ℝ) {b θ : ℝ} (hb : 0 < b) (θ0 : 0 < θ) (θ1 : θ < 1)
    (n : ℕ) : ∃ c : ℝ, ∀ {N T : ℕ} {x : ℝ}, 2 ≤ N → N ≤ 2 ^ T → -1 ≤ x →
      (n ≤ N → n ≤ T → 1 - a / T - b * (T * Real.log (Fintype.card K) + 1) * θ ^ T ≤ x) → 1 - c / Real.logb 2 N ≤ x := by
  have L0 : 0 < Real.log (Fintype.card K) := Real.log_pos (mod_cast Fintype.one_lt_card)
  generalize Real.log (Fintype.card K) = L at *
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ T ≥ m, b * (T * L + 1) * θ ^ T ≤ 1 / T := by growth
  refine ⟨max (a + 1) (2 * (max m n : ℕ)), fun {N T x} two hT trivial bound => ?_⟩
  have pos : 0 < Real.logb 2 N := Real.logb_pos one_lt_two (mod_cast two)
  obtain small | large := le_total (Real.logb 2 N) (max m n : ℕ)
  · linarith [(le_div_iff₀ pos).2 (le_max_of_le_right (b := a + 1) (mul_le_mul_of_nonneg_left small zero_le_two))]
  have logT : Real.logb 2 N ≤ T := (Real.logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 (by omega))).2 (mod_cast hT)
  have largeT : max m n ≤ T := mod_cast large.trans logT
  have largeN : max m n ≤ N := mod_cast large.trans (Real.logb_two_le_self N.cast_nonneg)
  have := div_le_div₀ (le_max_of_le_right (by positivity)) (le_max_left (a + 1) (2 * (max m n : ℕ))) pos logT
  linarith [hm T (by omega), bound (by omega) (by omega), add_div a 1 T]

/-- **Theorem 8.1(a).** -/
theorem all_AG_codes : AllAGCodes := fun K _ _ _ κ hκ => by
  obtain ⟨u, six, slack⟩ := exists_slack hκ.2
  have hu : 0 < u := by omega
  obtain ⟨ξ, r, k, hξ, hr, hk, small, columns, patterns⟩ := exists_noise_rate K hu (n := 3) (by norm_num)
  have relabelings : (1 : ℝ) ≤ (Fintype.card K).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
  have γ0 := share_pos hu
  obtain ⟨c, hc⟩ := exists_error_constant K ((1 + u) * r ^ 2) (b := 4 * (Fintype.card K).factorial ^ 2)
    (by linarith [one_le_pow₀ (n := 2) relabelings]) (mul_pos (pow_pos (by linarith) _) γ0) small u
  refine ⟨1 / (2 * r), by positivity, k, c, ListTest.test K true k u r, ListTest.polyTime_test ..,
    fun N two C hC η hη Q hQ => (and_iff_right_of_imp le_adv_permutedCode).2 fun σ π w hw => ?_⟩
  refine hc two (le_two_pow_height hk N) (neg_one_le_adv ..) fun hN hT => ?_
  have lists : #(ListTest.guesses K (height k N) r) ≤ (Fintype.card K).factorial * ξ ^ height k N := by
    rw [ListTest.card_guesses, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using patterns (Fin (height k N))) (Nat.cast_nonneg _)
  have few := fewZeros_share (K := K) hu hT
  have bound := ListTest.le_adv (A := ListTest.test K true k u r) (fun Y => by simp [ListTest.test]) (height_le hQ)
    (hC.forces six slack hN (by omega) fun t => hw _) few (one_le_mul_of_one_le_of_one_le relabelings (one_le_pow₀ hξ)) lists
    (by omega) (by positivity) hr hη.1 hη.2 σ π
  have product := mul_le_mul_of_nonneg_right (columns N)
    (mul_nonneg (mul_self_nonneg ((Fintype.card K).factorial * ξ ^ height k N)) few.nonneg)
  rw [one_div_one_div, ← mul_div_assoc] at bound
  rw [mul_pow, pow_right_comm]
  linarith

end PermutedCodes
