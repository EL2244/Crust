import Shared.Complexity.Definitions.Bits

/-! # The bits of one track (Section 14.1)

A track runs each round of the staircase twice. Alice offers different secrets in the two copies, and Bob's bit is his choice
of the copy in which he makes the real request.

The steps are numbered upward from the bottom. Alice uses her fresh bits `κ` at the steps of parity `a`, and Bob uses his
fresh bits `χ` at the steps whose parity is not `b`. At the other steps each adds a known bit to a bit of the other party.
The sums are chosen so that, if Alice accepts, her secrets are a fixed function of Bob's choices, whatever `a` and `b` are. -/

noncomputable section
namespace AnyHardCode.Track
open Complexity PowerSeries
open Finset hiding mk

/-! ## The series Φ = T + T³ + T⁷ + ⋯ -/

/-- The coefficient of `Tⁿ`. It is `1` if `n + 1` is one of 2, 4, 8, …, that is, if the logarithm jumps there. -/
def φ (n : ℕ) : F2 := if Nat.log 2 n = Nat.log 2 (n + 1) then 0 else 1

theorem φ_even {n : ℕ} (h : n % 2 = 0) : φ n = 0 := by
  obtain rfl | pos := n.eq_zero_or_pos
  · rfl
  · grind [φ, Nat.log_of_one_lt_of_le (b := 2) (n := n), Nat.log_of_one_lt_of_le (b := 2) (n := n + 1)]

theorem φ_odd {n : ℕ} (h : n ≠ 0) : φ (2 * n + 1) = φ n := by
  grind [φ, Nat.log_of_one_lt_of_le (b := 2) (n := 2 * n + 1), Nat.log_of_one_lt_of_le (b := 2) (n := 2 * n + 2)]

/-- The equation Φ = T (1 + Φ²). It holds because squaring is additive in characteristic two. -/
theorem series_eq : mk φ = X * (1 + mk φ ^ 2) := by
  have square : mk φ ^ 2 = expand 2 two_ne_zero (mk φ) := by
    rw [← MvPowerSeries.map_frobenius_expand 2 two_ne_zero, ZMod.frobenius_zmod]
    rfl
  ext (_ | n)
  · simp [φ_even]
  rw [coeff_succ_X_mul, map_add, square, coeff_expand, coeff_one, coeff_mk, coeff_mk]
  obtain rfl | pos := eq_or_ne n 0
  · rfl
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · simp [φ_odd (n := k) (by omega), pos]
  · simp [φ_even (n := 2 * k + 1 + 1) (by omega)]

/-- Multiplication by Φ, on the sequence of coefficients. -/
def Φ (z : ℕ → F2) (i : ℕ) : F2 := ∑ k ∈ range i, φ (i - k) * z k

theorem mk_Φ (z : ℕ → F2) : mk (Φ z) = mk z * mk φ := by
  ext i
  simp [Φ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, φ_even, mul_comm]

theorem Φ_zero (z : ℕ → F2) : Φ z 0 = 0 := rfl

theorem Φ_add (y z : ℕ → F2) (i : ℕ) : Φ (fun k => y k + z k) i = Φ y i + Φ z i := by
  simp only [Φ, mul_add, sum_add_distrib]

/-- An entry of `Φ z` depends only on the lower entries of `z` of the other parity. -/
theorem Φ_congr {y z : ℕ → F2} {i : ℕ} (h : ∀ k < i, k % 2 ≠ i % 2 → y k = z k) : Φ y i = Φ z i :=
  sum_congr rfl fun k hk => by
    have lt := mem_range.1 hk
    by_cases parity : k % 2 = i % 2
    · rw [φ_even (by omega), zero_mul, zero_mul]
    · rw [h k lt parity]

theorem Φ_tail (z : ℕ → F2) (i : ℕ) : Φ z (i + 1) = Φ (fun k => z (k + 1)) i + φ (i + 1) * z 0 := by
  simp only [Φ, sum_range_succ', Nat.add_sub_add_right, Nat.sub_zero]

theorem Φ_succ (z : ℕ → F2) (i : ℕ) : Φ z (i + 1) = z i + Φ (Φ z) i := by
  have : mk (Φ z) = X * (mk z + mk (Φ (Φ z))) := by
    simp only [mk_Φ]
    linear_combination mk z * series_eq
  simpa using congr(coeff (i + 1) $this)

/-! ## Secrets and choices -/

variable (a b : ℕ) (κ χ : ℕ → F2)

/-- The secret `sᵢ` that Alice offers in the copy `γ`. -/
def secret (i : ℕ) (γ : F2) : F2 := if i % 2 = a % 2 then κ i else γ + κ (i + 1) + Φ κ i

/-- The copy `cᵢ` in which Bob's request is real. -/
def choice (i : ℕ) : F2 := if i % 2 = b % 2 then secret a κ i (χ (i + 1)) + Φ χ i else χ i

theorem choice_add (κ' χ' : ℕ → F2) (i : ℕ) :
    choice a b (fun k => κ k + κ' k) (fun k => χ k + χ' k) i = choice a b κ χ i + choice a b κ' χ' i := by
  simp only [choice, secret, Φ_add]
  split_ifs <;> ring

variable {a b κ χ}

/-- **Lemma 14.4, the relation.** If Alice accepts, then `s = c + Φ c`. -/
theorem secret_eq (accepts : a % 2 = 0 → choice a b κ χ 0 = κ 0) (i : ℕ) :
    secret a κ i (choice a b κ χ (i + 1)) = choice a b κ χ i + Φ (choice a b κ χ) i := by
  -- In each case we write out the choices of the other parity, which are the ones that `Φ` reads.
  have other (z : ℕ → F2) (h : ∀ k, k % 2 ≠ i % 2 → choice a b κ χ k = z k) := Φ_congr (i := i) fun k _ => h k
  by_cases relays : i % 2 = b % 2
  · rw [other χ (by grind [choice])]
    grind [choice]
  by_cases fresh : i % 2 = a % 2
  · have check : φ (i + 1) * χ 0 = φ (i + 1) * κ 0 := by grind [choice, φ_even (n := i + 1)]
    rw [other (fun k => χ (k + 1) + κ (k + 1) + Φ κ k + Φ χ k) (by grind [choice, secret]), Φ_add, Φ_add, Φ_add]
    grind [choice, secret, Φ_tail χ i, Φ_tail κ i, Φ_succ χ i, Φ_succ κ i]
  · rw [other (fun k => κ k + Φ χ k) (by grind [choice, secret]), Φ_add]
    grind [choice, secret, Φ_succ χ i]

/-- Every vector `c` of choices occurs, for `χ = c` and `κ = c + Φ c`. -/
theorem choice_eq {c : ℕ → F2} {i : ℕ} (hκ : ∀ k ≤ i + 1, κ k = c k + Φ c k) (hχ : ∀ k ≤ i + 1, χ k = c k) :
    choice a b κ χ i = c i := by
  rw [choice, secret, Φ_congr fun k _ _ => hκ k (by omega), Φ_congr fun k _ _ => hχ k (by omega), Φ_add, hκ i (by omega),
    hκ _ le_rfl, hχ i (by omega), hχ _ le_rfl, Φ_succ]
  grind

end AnyHardCode.Track
