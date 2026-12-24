import PlainMinRank.Attackers.Primitives

/-! # The hypothesis (Pads-and-hints) of Section 21.2, for tests -/

noncomputable section
namespace PlainMinRank
open Complexity

/-- There are pads on single matrices, and hinting circuits. The paper's `d*` is `4ρq₀`. The number `ξ` may depend on `N`. -/
structure Tests.PadsAndHints (𝒟 : Tests) (ε : ℝ) (ξ c ρ lam N q₀ M : ℕ) : Prop where
  two_le_xi : 2 ≤ ξ
  two_le_c : 2 ≤ c
  two_le_inputs : 2 ≤ M
  rho_eq : ρ = 48 * c * ξ ^ 2
  lam_eq : lam = 2 ^ 30 * c ^ 3 * ξ ^ 6
  large : 25 * N ≤ q₀ ^ 2
  fits : 4 * ρ * q₀ ≤ N
  fewInputs : 2 * M ≤ 2 ^ (4 * q₀)
  pads : ∀ l a, 4 * ρ * q₀ ≤ l → l ≤ N → l ≤ 4 * ρ * lam * a → a ≤ l →
    𝒟.Pad ε (2 ^ (ξ * a)) {E : Mat (2 ^ l) (2 ^ l) | E.rank ≤ 2 ^ (l - a)}
  hints : ∀ k, 2 ≤ k → k ≤ 2 ^ N → 𝒟.Hint ε M ((M * k) ^ c / 2) k

/-- From circuits to tests, at a polynomial cost in the size. -/
theorem Circuits.HasPadsAndHints.padsAndHints {𝒞 : Circuits} {ε : ℝ} {ξ c N q₀ M t S : ℕ}
    (h : 𝒞.HasPadsAndHints ξ c N (4 * (48 * c * ξ ^ 2) * q₀) M (t ^ (4 * c + 1) * S) ε) (hε : 0 ≤ ε) (hS : 0 < S) (hξ : 2 ≤ ξ)
    (hc : 2 ≤ c) (fits : 4 * (48 * c * ξ ^ 2) * q₀ ≤ N) (hN : 2 ^ N ≤ t) (ht : 400 ≤ t) :
    (𝒞.tests S).PadsAndHints ε ξ c (48 * c * ξ ^ 2) (2 ^ 30 * c ^ 3 * ξ ^ 6) N q₀ M := by
  have hρ : 0 < 48 * c * ξ ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have size {n} (h : n ≤ N) : 2 ^ n ≤ t := (Nat.pow_le_pow_right two_pos h).trans hN
  have inputs := h.fewInputs
  rw [mul_right_comm 4, Nat.mul_div_cancel _ hρ] at inputs
  have hM : M ≤ t := by have := size (le_trans (Nat.mul_le_mul_right q₀ (show 4 ≤ _ by omega)) fits); omega
  have square : t * t ≤ (t * t) ^ c := Nat.le_self_pow (by omega) _
  have one := Nat.le_mul_self t
  have room : 400 * ((t * t) ^ c * (t * t) ^ c) ≤ t ^ (4 * c + 1) := (Nat.mul_le_mul_right _ ht).trans_eq (by ring)
  have one' := Nat.le_mul_self ((t * t) ^ c)
  refine ⟨hξ, hc, h.hints.1, rfl, rfl, Nat.le_of_mul_le_mul_left (c := 16 * (48 * c * ξ ^ 2) ^ 2) (by linarith [h.large])
    (Nat.mul_pos (by omega) (Nat.pow_pos hρ)), fits, inputs, fun l a low high gain le => ?_, fun k two short => ?_⟩
  · refine ((h.pads l a low high (by linarith [Nat.zero_le (c ^ 4 * ξ ^ 8 * a)]) le).pad hε
      (Nat.mul_le_mul_right S ?_)).mono le_rfl (min_le_left _ _) subset_rfl
    have entries := (Nat.mul_le_mul (size high) (size high)).trans square
    have count : min (2 ^ (ξ * a)) (4 ^ l) ≤ (t * t) ^ c := (min_le_right _ _).trans ((mul_pow 2 2 l).trans_le entries)
    simp only [len_matrix, len_F2, Fintype.card_fin, mul_one]
    linarith [Nat.mul_le_mul count entries]
  · refine (h.hints.2 k two short).hint hε hS (Nat.mul_le_mul_right S ?_)
    have labels := Nat.mul_le_mul hM (short.trans hN)
    have gates := (Nat.div_le_self _ 2).trans (Nat.pow_le_pow_left labels c)
    have : hintLength M ((M * k) ^ c / 2) k ≤ 6 * (t * t) ^ c * (3 * (t * t) ^ c) := Nat.mul_le_mul (by omega) (by omega)
    linarith

/-! ## Consequences for the numbers -/

namespace Tests.PadsAndHints
variable {𝒟 : Tests} {ε : ℝ} {ξ c ρ lam N q₀ M : ℕ} (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M)
include h

theorem rho_large : 96 * (c * ξ) ≤ ρ := by rw [h.rho_eq]; linarith [Nat.mul_le_mul_left (c * ξ) h.two_le_xi]

theorem rho_pos : 0 < ρ := by linarith [h.rho_large, Nat.mul_le_mul h.two_le_c h.two_le_xi]

theorem lam_large : 2 ^ 13 * ρ ^ 3 ≤ lam := by rw [h.rho_eq, h.lam_eq]; linarith [Nat.zero_le (c ^ 3 * ξ ^ 6)]

theorem lam_pos : 0 < lam := by linarith [h.lam_large, Nat.pow_pos (n := 3) h.rho_pos]

theorem unit_large : 100 ≤ q₀ := by
  have pos : 0 < q₀ := Nat.pos_of_ne_zero fun zero => by have := h.fewInputs; have := h.two_le_inputs; subst zero; omega
  exact Nat.le_of_mul_le_mul_right (by linarith [h.large, h.fits, Nat.mul_le_mul_right q₀ h.rho_pos]) pos

theorem sqrt_le {n : ℕ} (le : n ≤ 2 * N) : 3 * Nat.sqrt n ≤ q₀ :=
  Nat.mul_self_le_mul_self_iff.1 (by linarith [Nat.sqrt_le n, h.large, Nat.zero_le N])

theorem nonneg : 0 ≤ ε := (h.pads N N h.fits le_rfl (Nat.le_mul_of_pos_left N (Nat.mul_pos (by linarith [h.rho_pos]) h.lam_pos))
  le_rfl).nonneg

/-- Losses are compared by their exponents. -/
theorem loss_le {a b : ℕ} (le : a ≤ b) : (2 ^ a : ℕ) * ε ≤ (2 ^ b : ℕ) * ε :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos le)) h.nonneg

theorem loss_mul_le {a a' b : ℕ} (le : a + a' ≤ b) : (2 ^ a : ℕ) * ((2 ^ a' : ℕ) * ε) ≤ (2 ^ b : ℕ) * ε := by
  rw [← mul_assoc, ← Nat.cast_mul, ← pow_add]
  exact h.loss_le le

theorem le_loss (b : ℕ) : ε ≤ (2 ^ b : ℕ) * ε := by simpa using h.loss_le b.zero_le

end Tests.PadsAndHints
end PlainMinRank
