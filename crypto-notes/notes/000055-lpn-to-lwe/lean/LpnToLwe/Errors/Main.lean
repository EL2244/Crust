import LpnToLwe.Errors.Hypothesis
import LpnToLwe.Statements
import LpnToLwe.Errors.Gaussian
import LpnToLwe.Errors.Independent
import LpnToLwe.Errors.Rounding
import Shared.LinearAlgebra.Logb

/-!
# From small errors to Gaussian errors and to rounding

Section 11. Both propositions start from independent errors that are rare and small (`SmallErrorsAreHard.independent`).
Further noise makes them Gaussian (`RareError.exists_gaussian`), or uniform on an interval (`HardLWE.uniform_error`),
which is as good as rounding (`HardLWE.rounding`).
-/

noncomputable section
namespace LpnToLwe
open Cryptography Filter Real

variable {Q : ℕ → ℕ} [∀ n, NeZero (Q n)]

/-- Back to ordinary attackers, since systems with a small modulus can be added by small circuits. -/
private theorem polynomially_of_rows {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {μ : ∀ n m, Law (Matrix (Fin m) (Fin n) (ZMod (Q n)) × (Fin m → ZMod (p n)))}
    (small : ∀ᶠ n in atTop, Q n ≤ n ∧ p n ≤ n)
    (h : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n ^ c, (μ n m).map rows ≋[n ^ c, 4 * (1 / (n : ℝ) ^ c)] unif _) :
    Polynomially fun n S ε => ∀ m ≤ S, μ n m ≈[S, ε] unif _ := fun c => by
  filter_upwards [h (c + 5), small, eventually_ge_atTop 8] with n h small hn m hm
  have larger : n ^ c ≤ n ^ (c + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine (AffIndist.indist ((h m (hm.trans larger)).map_equiv rows.symm) (Complexity.HasCirc.mono
    ((((addsIn_zmod small.1).vector n).vector m).prod ((addsIn_zmod small.2).vector m)) ?_)).mono larger ?_
  · calc _ = m * n ^ 3 * (4 * n + 4) := by ring
      _ ≤ n ^ c * n ^ 3 * (n * n) := by gcongr; nlinarith
      _ = _ := by ring
  · have : (4 : ℝ) ≤ n := by norm_cast; omega
    calc _ ≤ (n : ℝ) ^ 5 * (1 / n ^ (c + 5)) := by gcongr; exact this.trans (le_self_pow₀ (by linarith) (by omega))
      _ = _ := by push_cast; field_simp; ring

/-- A distance that is small enough for one equation is small enough for `m ≤ n ^ c` of them. -/
private theorem mul_le_inv_pow {n m c : ℕ} {δ : ℝ} (hn : 0 < n) (hm : m ≤ n ^ c) (hδ : δ ≤ 1 / (n : ℝ) ^ (2 * c)) :
    m * δ ≤ 1 / (n : ℝ) ^ c :=
  calc _ ≤ m * (1 / (n : ℝ) ^ (2 * c)) := by gcongr
    _ ≤ (n ^ c : ℕ) * (1 / (n : ℝ) ^ (2 * c)) := by gcongr
    _ = _ := by push_cast; field_simp; ring

/-- **Proposition 11.1.** LWE is hard for every width `s ≥ 1`. -/
theorem SmallErrorsAreHard.lweHard (h : SmallErrorsAreHard Q) (hQ : ∀ᶠ n in atTop, Q n ≤ n) {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) : LWEHard Q s := by
  obtain ⟨α, hα, independent⟩ := h.independent
  simp only [LWEHard, NoisyEquations.DecisionHard, show ∀ q [NeZero q] k m χ, (lwe q k m χ).matrix = unif _ from
    fun _ _ _ _ _ => rfl, unif_prod_unif]
  refine polynomially_of_rows (hQ.and hQ) fun c => ?_
  -- A constant number `t` of terms of the geometric series is enough against attackers of size `n ^ c`.
  obtain ⟨t, ht⟩ := exists_pow_le_inv hα zero_le_four (2 * c + 1)
  filter_upwards [independent (2 * (t + 1) ^ 4) c, ht, hs, eventually_gt_atTop 0]
    with n ⟨R, hR, independent⟩ ht hs hn m hm
  obtain ⟨χ, rare, hard⟩ := independent n (Nat.sub_le n 1) m hm
  obtain ⟨more, close⟩ := rare.exists_gaussian (by linarith) hs t
  have gaussian := (hard.add_noise more).of_close close
  refine (AffIndist.congr gaussian (lwe_map_rows _ _ _).symm rfl).le ?_
  have tails : exp (2 * (t + 1) ^ 4 * R ^ 2) ≤ n := (le_log_iff_exp_le (by positivity)).1 (by exact_mod_cast hR)
  have distance := mul_le_inv_pow hn hm
    ((mul_le_mul ht.2 tails (exp_pos _).le (by positivity)).trans_eq (by field_simp; ring))
  linarith

/-- Rounding from `Q` to `Q' ≤ Q / √(log n)` drops a factor `Δ = 2 ^ i` with `Δ² ≥ log n`. -/
private theorem exists_rounding_factor {n J J' : ℕ} (large : 1 ≤ log n) (h : (2 : ℝ) ^ J' ≤ 2 ^ J / √(logb 2 n)) :
    ∃ i, J = J' + i ∧ log n ≤ ((2 : ℝ) ^ i) ^ 2 := by
  have base : log n ≤ logb 2 n := log_le_logb_two ((log_pos_iff n.cast_nonneg).1 (by linarith)).le
  have root : 1 ≤ √(logb 2 n) := one_le_sqrt.2 (large.trans base)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le
    ((pow_le_pow_iff_right₀ one_lt_two).1 (h.trans (div_le_self (by positivity) root)))
  rw [le_div_iff₀ (by linarith), hi, pow_add] at h
  exact ⟨i, hi, base.trans (sqrt_le_iff.1 (le_of_mul_le_mul_left h (by positivity))).2⟩

/-- **Proposition 11.3.** Learning with rounding to any power of two `Q' ≤ Q / √(log n)` is hard. -/
theorem SmallErrorsAreHard.lwrHard {J J' : ℕ → ℕ} (h : SmallErrorsAreHard fun n => 2 ^ J n)
    (hQ : ∀ᶠ n in atTop, 2 ^ J n ≤ n) (hJ' : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ J' n ≤ (2 : ℝ) ^ J n / √(logb 2 n)) :
    LWRHard (fun n => 2 ^ J n) fun n => 2 ^ J' n := by
  obtain ⟨α, hα, independent⟩ := h.independent
  have factor := (Eventually.and (show ∀ᶠ n : ℕ in atTop, 1 ≤ log n by growth) hJ').mono fun _ h =>
    exists_rounding_factor h.1 h.2
  refine polynomially_of_rows ((hQ.and factor).mono fun n ⟨hQ, i, hi, _⟩ =>
    ⟨hQ, (Nat.pow_le_pow_right two_pos (by omega)).trans hQ⟩) fun c => ?_
  obtain ⟨t, ht⟩ := exists_pow_le_inv hα zero_le_three (2 * c)
  filter_upwards [independent 4 c, ht, factor, eventually_gt_atTop 0,
    show ∀ᶠ n : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ n ≤ 1 / (n : ℝ) ^ c by growth]
    with n ⟨R, hR, independent⟩ ht ⟨i, hi, wide⟩ hn secret m hm
  have distance := mul_le_inv_pow hn hm ht.2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have fits : (2 * R : ℝ) ≤ 2 ^ i :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by push_cast at hR wide; linarith)
  -- The errors are first rare and small, then uniform on an interval of length `2 ^ i`, and then rounded away.
  obtain ⟨χ, rare, hard⟩ := independent k le_rfl m hm
  have uniform := hard.uniform_error (Δ := 2 ^ i) rare ht.1 (by exact_mod_cast fits)
    (Nat.pow_le_pow_right two_pos (by omega)) t
  refine (uniform.rounding (by rw [← pow_add, ← hi]) (pr_not_isUnit _)).le ?_
  rw [pow_succ] at secret
  linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ c by positivity]

variable {bound : ℕ → ℝ}

/-- Proposition 11.1, for all powers of two up to a bound. -/
theorem SmallErrorsAreHardUpTo.lwe (h : SmallErrorsAreHardUpTo bound) : LWEHardUpTo bound := fun J _ range =>
  let ⟨modulus, width⟩ := eventually_and.1 range
  (h J modulus).1.lweHard (h J modulus).2 width

/-- Proposition 11.3, for all powers of two up to a bound. -/
theorem SmallErrorsAreHardUpTo.lwr (h : SmallErrorsAreHardUpTo bound) : LWRHardUpTo bound := fun J _ range =>
  let ⟨modulus, ratio⟩ := eventually_and.1 range
  (h J modulus).1.lwrHard (h J modulus).2 ratio

end LpnToLwe
