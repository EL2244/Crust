import OneHardCode.Stretch.SparsePads
import OneHardCode.Stretch.Sums
import OneHardCode.Degree.Merging
import Shared.LinearAlgebra.GrowthTactic

/-!
# The sparse pad of one link (Lemma 16.8)

Let `L = log g`. The pad of a link has `2 ^ O(g)` secret bits. Up to low rank, they are polynomials of degree `O(g / L)` in the
errors of the given code. Because that code is exponentially hard, it needs only `O(g L⁹)` errors to be secure enough. So only
`L ^ O(g / L)` of the monomials are nonzero.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Filter

local notation "lg" => Nat.log 2

variable {C : ℕ}

/-- A bound on the logarithm of the number of errors in a link. -/
def errorBits (g : ℕ) : ℕ := g * lg (lg g) ^ 2 / lg g

theorem few_monomials (K c : ℕ) :
    ∀ᶠ g : ℕ in atTop, (K * lg g ^ 9 * lg (g * lg g ^ 9)) ^ (K * (c * g) / lg (g * lg g ^ 9)) ≤ 2 ^ errorBits g := by
  have base : ∀ᶠ g : ℕ in atTop, K * lg g ^ 9 * lg (g * lg g ^ 9) ≤ lg g ^ 11 := by growth
  have exponent : ∀ᶠ g : ℕ in atTop, (lg (lg g) + 1) * 11 * (K * (c * g) / lg (g * lg g ^ 9)) ≤ errorBits g := by
    unfold errorBits; growth
  filter_upwards [base, exponent] with g base exponent
  refine (Nat.pow_le_pow_left (base.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _).le 11)) _).trans ?_
  rw [← pow_mul 2, ← pow_mul 2]
  exact Nat.pow_le_pow_right two_pos exponent

theorem security_grows : Tendsto (fun g : ℕ => g * lg g ^ 9) atTop atTop := by growth

/-- Halving the degree, with the code that has `g L⁹` bits of security. -/
theorem link_merging (code : MaskFamily C) {c : ℕ} (pos : 0 < c) : ∃ K : ℕ, ∀ᶠ g : ℕ in atTop,
    ∀ r, (4 * r) ^ C ≤ (g * lg g ^ 9) ^ (C + 1) → ∃ (M : Type) (_ : Fintype M) (𝒮 : Set (M → F2)), card M ≤ 2 ^ (K * g) ∧
      Mergeable 𝒮 r (K * g) (c * g) (1 / 2 ^ (2 * (g * lg g ^ 8))) ∧
      Sparsifiable 𝒮 (2 ^ (K * g)) (2 ^ errorBits g) (1 / 2 ^ (2 * (g * lg g ^ 8))) := by
  obtain ⟨K, merging⟩ := code.exists_mergeable
  have sizes : ∀ᶠ g : ℕ in atTop, K * (c * g) + 2 * (g * lg g ^ 8) ≤ g * lg g ^ 9 ∧ c * g ≤ g * lg g ^ 9 ∧
      (lg g ^ 9) ^ K ≤ g * lg g ^ 9 := by growth
  refine ⟨K * c, ?_⟩
  filter_upwards [security_grows.eventually merging, sizes, few_monomials K c] with g merging ⟨loss, short, ratio⟩ few r fits
  obtain ⟨M, _, 𝒮, size, ⟨linear, merge⟩, N, _, length, sparse⟩ := merging (c * g) (lg g ^ 9) r short
    ((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left g pos))) ratio fits
  have error : (2 : ℝ) ^ (K * (c * g)) / 2 ^ (g * lg g ^ 9) ≤ 1 / 2 ^ (2 * (g * lg g ^ 8)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ one_le_two loss
  rw [mul_assoc K c g]
  exact ⟨M, _, 𝒮, size, ⟨linear, merge.mono error⟩, N, _, length, (sparse.mono error).imp fun _ _ h => SumOf.mono h few⟩

/-- The secret bits of a link are sparse, with remainders that have low rank even if they are all added up. -/
theorem link_bits (code : MaskFamily C) (χ : ℕ) : ∃ K : ℕ, ∀ᶠ g : ℕ in atTop, ∀ l, g * lg g ^ 2 ≤ l →
    SparseBits (2 ^ (χ * g)) l (2 ^ (K * g)) (2 ^ errorBits g) (1 / 2 ^ (χ * g + g)) (1 / 2 ^ (g * lg g ^ 8)) := by
  obtain ⟨t, q, q0, shortening⟩ := exists_shortening code code.constant_pos
  obtain ⟨j, degree⟩ : ∃ j, 2 ^ t = j + 1 := ⟨2 ^ t - 1, by have := Nat.two_pow_pos t; omega⟩
  rw [degree] at shortening
  obtain ⟨K, merging⟩ := link_merging code (c := (q + 1) * (j + 1) * χ + χ + 1) (Nat.succ_pos _)
  have sizes : ∀ᶠ g : ℕ in atTop, K * g ≤ g * lg g ^ 2 ∧ χ * g * (j + 1) ≤ g * lg g ^ 2 ∧
      q * (χ + (lg g + 1)) * (j * (K * g)) ≤ g * lg g ^ 2 := by growth
  have errors : ∀ᶠ g : ℕ in atTop, 2 * (g * lg g ^ 8) ≤ g * lg g ^ 9 ∧
      (g * lg g ^ 2 + 1) * 20 * (q * (χ + (lg g + 1)) * (2 * j + 1) + 1) ≤ g * lg g ^ 8 := by growth
  refine ⟨K, ?_⟩
  filter_upwards [merging, security_grows.eventually shortening, sizes, errors]
    with g merging ⟨σ₀, fits, shorten⟩ ⟨hω, hσ, hV⟩ ⟨secure, loss⟩ l large
  obtain ⟨M, _, 𝒮, size, mergeable, sparsifiable⟩ := merging _ fits
  have levels : χ * g < 2 ^ (χ + (lg g + 1)) :=
    (Nat.mul_lt_mul'' Nat.lt_two_pow_self (Nat.lt_pow_succ_log_self one_lt_two g)).trans_eq (pow_add _ _ _).symm
  have bits := SparseBits.of_mergeable (b := .ofBits (g * lg g ^ 2) (2 * (g * lg g ^ 8))) mergeable sparsifiable size q0
    (fun σ long => (shorten σ long).imp fun _ h => ⟨h.1, Hides.mono h.2 (one_div_pow_le_one_div_pow_of_le one_le_two secure)⟩)
    levels (hV.trans large) (Budget.pow_le hω) (Budget.pow_le hσ) (Budget.pow_le hV)
  refine bits.mono ?_ (Budget.after_le ((Nat.add_le_add_right loss _).trans (two_mul _).ge))
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
  exact pow_le_pow_right₀ one_le_two (le_of_eq (by ring))

/-- **The pad of a link** hides `2 ^ g` matrices as a sum of `2 ^ o(g)` out of `2 ^ O(g)` public families, up to relative rank
`2 ^ (1 - g)`. -/
theorem link_pads (code : MaskFamily C) (pads : RankPads) : ∃ K : ℕ, ∀ᶠ g : ℕ in atTop, ∀ l, g * lg g ^ 2 ≤ l → l ≤ g * lg g ^ 4 →
    SparsePad (2 ^ g) l (2 ^ (K * g + 1)) (2 ^ (errorBits g + 1)) (2 ^ (l - g) + 2 ^ (l - g)) (1 / 2 ^ (g * lg g ^ 7)) := by
  obtain ⟨χ, pads⟩ := pads
  obtain ⟨A, pads⟩ := pads 1
  obtain ⟨K, bits⟩ := link_bits code χ
  have sizes : ∀ᶠ g : ℕ in atTop, (A + χ + K + 1) * g ≤ g * lg g ^ 2 ∧
      (g * lg g ^ 4 + 1) * 20 * 1 + g * lg g ^ 7 ≤ g * lg g ^ 8 := by growth
  refine ⟨K, ?_⟩
  filter_upwards [pads, bits, sizes] with g pads bits ⟨small, loss⟩ l lower upper
  simp only [add_mul, one_mul] at small pads
  have fits {x} (h : x ≤ l) : 2 ^ x ≤ (Budget.ofBits (g * lg g ^ 4) (g * lg g ^ 8)).Y := Budget.pow_le (h.trans upper)
  have double (x : ℕ) : 2 ^ x < 2 ^ (x + 1) := Nat.pow_lt_pow_right one_lt_two x.lt_succ_self
  refine Hides.mono (RankPad.sparse_of_bits (b := .ofBits (g * lg g ^ 4) (g * lg g ^ 8)) (pads l (by omega) upper) (bits l lower)
    (le_of_eq ?_) (double _) (double _) (fits (by omega)) (fits (by omega)) (fits le_rfl) (fits (by omega)))
    (Budget.after_le loss)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show g ≤ l by omega)
  simp only [Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat, pow_add (2 : ℝ)]
  field_simp

end OneHardCode.Stretch
