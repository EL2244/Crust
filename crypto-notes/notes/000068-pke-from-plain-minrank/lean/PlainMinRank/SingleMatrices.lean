import PlainMinRank.SingleMatrices.Hypothesis
import PlainMinRank.SingleMatrices.Halving
import PlainMinRank.SingleMatrices.TwoSided

/-!
# From single matrices to families (Section 21)

Garbling turns the given pads into a product pad. Its blow-up and the two matrix identities give a family `X a + a' X'`, and
substituting pads for `X` and `X'` gives common-support pads in a restricted range. A second garbling, and repeated halving, give
the whole range. Every loss is an explicit power of `2 ^ N`, so that `ξ` may grow.
-/

noncomputable section
namespace PlainMinRank.Tests.PadsAndHints
open Complexity

variable {𝒟 : Tests} {ε : ℝ} {ξ c ρ lam N q₀ M q d l : ℕ} (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M)
include h

/-- **Step 1 of Proposition 21.7.** A product pad on single matrices. -/
theorem productPad {g : ℕ} (hg : 4 * q₀ ≤ 8 * g) (low : 8 * ρ * g ≤ l) (high : l ≤ N) (gain : l ≤ 4 * ρ * lam * (16 * g)) :
    𝒟.ProductPad (V := Fin 1 → Mat (2 ^ l) (2 ^ l)) ((2 ^ (ρ * g) : ℕ) * ε) (2 ^ (ρ * g))
      (compression (2 ^ (l - 8 * g)) (2 ^ (l - 8 * g))) := by
  have pos : 0 < g := by linarith [h.unit_large]
  have room : 4 * c * ξ * (8 * g) ≤ l := by linarith [Nat.mul_le_mul_right g h.rho_large, Nat.zero_le (ρ * g)]
  rw [show ρ * g = 6 * c * ξ ^ 2 * (8 * g) by rw [h.rho_eq]; ring]
  refine (h.hints _ (Nat.le_self_pow (Nat.mul_pos (by linarith [h.two_le_xi]) (by omega)).ne' 2) (Nat.pow_le_pow_right two_pos
    (by linarith [Nat.mul_le_mul_right (ξ * g) h.two_le_c, Nat.zero_le (ξ * g)]))).familyProductPad h.two_le_xi h.two_le_c
    (by omega) (h.fewInputs.trans (Nat.pow_le_pow_right two_pos hg)) room fun a above below => ?_
  exact (h.pads l a (by linarith [Nat.mul_le_mul_left ρ hg]) high (gain.trans (Nat.mul_le_mul_left _ (by omega)))
    (below.trans room)).image (.mk' (fun T _ => T) fun _ _ => rfl)
    (fun T => ⟨T 0, funext fun _ => congrArg T (Subsingleton.elim _ _)⟩)
    fun E hE => mem_compression_of_rank_le (fun _ => hE) (by simp)

/-- **Proposition 21.7,** where `d = 4ρq`. There are common-support pads whose size `l` is about `lam * d`. -/
theorem restrictedRange {a : ℕ} (hq : q₀ ≤ q) (low : lam * (4 * ρ * q) ≤ l) (high : l ≤ 2 * (lam * (4 * ρ * q)))
    (short : 2 * l ≤ N) (above : 8 * q ≤ a) (below : a ≤ ρ * q) :
    𝒟.FamilyPad ((2 ^ (3 * N) : ℕ) * ε) (2 ^ l) (2 ^ (4 * ρ * q)) (2 ^ l) (2 ^ (2 * ξ * a)) (2 ^ (l - a)) (2 ^ (l - a)) := by
  have large := h.unit_large
  -- The product pad has `2 ^ k` public matrices of side `2 ^ s`.
  obtain ⟨d, hd⟩ : ∃ d, d = 4 * ρ * q := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ρ * (2 * ρ * q) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 512 * k * (4 * ρ) ^ 2 := ⟨_, rfl⟩
  have qd : 4 * a ≤ d ∧ 4 * ρ * q₀ ≤ d := ⟨by linarith, hd ▸ Nat.mul_le_mul_left _ hq⟩
  have dk : 8 * d ≤ k := by
    linarith [Nat.mul_le_mul_right (ρ * q) (show 16 ≤ ρ by linarith [h.rho_large, Nat.mul_le_mul h.two_le_c h.two_le_xi])]
  have ks : 512 * k ≤ s := hs ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by linarith [h.rho_pos]))
  have sl : 2 * s ≤ l := by rw [hs, hk]; linarith [Nat.mul_le_mul_right (4 * ρ * q) h.lam_large]
  have gain {a} (le : 2 * q ≤ a) : l ≤ 4 * ρ * lam * a := by linarith [Nat.mul_le_mul_left (4 * ρ * lam) le]
  have eight : 8 * (2 * ρ * q) = 4 * d := by rw [hd]; ring
  have product := h.productPad (l := s) (g := 2 * ρ * q) (by omega) (by linarith) (by omega)
    (le_trans (by omega) (gain (by omega)))
  rw [← hk, eight] at product
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ l by omega)
  -- Its blow-up is a sum of few Kronecker products, which the two identities turn into a two-sided family.
  have root := h.sqrt_le (n := n) (by omega)
  have few := (ShortForm.refl (I := 1) (H := 2 ^ n)).step product ((mul_one (2 ^ n)).symm ▸ hasTiling_two_pow n)
  simp only [one_mul, mul_one, zero_mul, zero_add, Nat.cast_one, ← pow_add] at few
  have form := (few.mono (h.loss_mul_le le_rfl) le_rfl (Nat.pow_le_pow_right two_pos (by omega))).twoSidedForm (d := d) (q := q)
    (v := 2 * ρ ^ 2) (by rw [hd]; ring) (by rw [hk]; ring) hs (by omega) dk
    (le_trans (by omega) ((le_two_pow_sqrt n).trans (Nat.pow_le_pow_right two_pos (by omega)))) (by omega)
  -- Two of the given pads are substituted into that family.
  have pad := h.pads (4 * q + (s + n)) (a + 4 * q + 1) (by omega) (by omega)
    (by linarith [gain (a := a) (by omega), gain (a := 4 * q + 1) (by omega)]) (by omega)
  have noise : 2 ^ (4 * q + (s + n) - (a + 4 * q + 1)) + 2 ^ (s + n - d) ≤ 2 ^ (s + n - a) := by
    rw [show s + n - a = 4 * q + (s + n) - (a + 4 * q + 1) + 1 by omega, pow_succ, mul_two]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right two_pos (by omega)) _
  refine (form.familyPad pad (Nat.two_pow_pos _) (by simp only [pow_add, le_rfl])).mono ?_ (pow_add _ _ _).le (by rw [hd])
    (pow_add _ _ _).le ?_ noise noise
  · have total := h.loss_le (show d + (n + n + k) + 2 ≤ 3 * N by omega)
    rw [pow_add _ _ 2, Nat.cast_mul, show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num] at total
    linarith [h.loss_mul_le (le_refl (d + (n + n + k))), h.le_loss (d + (n + n + k)), h.nonneg]
  · rw [← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_left ξ (show 4 * q + 2 ≤ a by omega), h.two_le_xi])

/-- **Lemma 19.2.** Garbling makes them product pads, with the square root as many public families as members. -/
theorem halving : 𝒟.Halving ((2 ^ (4 * N) : ℕ) * ε) ρ lam N q₀ := by
  intro q l hq low high short
  have large := h.unit_large
  have dl : 4 * ρ * q ≤ l := (Nat.le_mul_of_pos_left _ h.lam_pos).trans low
  have room := Nat.mul_le_mul_right q h.rho_large
  have labels := Nat.mul_le_mul_right (ξ * q) h.two_le_c
  have pos := Nat.mul_le_mul h.two_le_xi (large.trans hq)
  obtain ⟨P, hides, near⟩ := h.hints (2 ^ (2 * ξ * (2 * (4 * q)))) (Nat.le_self_pow (by linarith) 2)
    (Nat.pow_le_pow_right two_pos (by linarith))
  have product := Hint.familyProductPad (n := l) ⟨P, hides, near.mono (h.le_loss (3 * N))⟩ (by linarith [h.two_le_xi]) h.two_le_c
    (by omega) (h.fewInputs.trans (Nat.pow_le_pow_right two_pos (by omega))) (by linarith)
    fun a above below => h.restrictedRange hq low high short (by omega) (by linarith)
  rw [show 6 * c * (2 * ξ) ^ 2 * (4 * q) = 2 * ρ * q by rw [h.rho_eq]; ring] at product
  exact product.enlarge (h.loss_mul_le (by linarith)) le_rfl subset_rfl

/-- **Corollary 19.4 and Lemmas 21.8(a) and 21.9.** Common-support pads exist in the whole range. -/
theorem familyPad {g : ℕ} (even : Even g) (hg : 2 * q₀ ≤ g) (hd : 2 * ρ * g ≤ d) (hN : 4 * lam * d ≤ N) (hl : 6 * lam * d ≤ l)
    (root : 5 * (Nat.sqrt l + 2) ≤ g) :
    𝒟.FamilyPad ((2 ^ (3 * l + 4 * N) : ℕ) * ε) (2 ^ l) (2 ^ d) (2 ^ l) (2 ^ (2 * ρ * g)) (2 ^ (l - g)) (2 ^ (l - g)) := by
  obtain ⟨q, rfl⟩ := even
  exact (h.halving.shortForm (I := 1) (H := 0) (q := q) (h.nonneg.trans (h.le_loss _)) h.rho_pos h.lam_pos
    (by omega) (by linarith) hN hl (by rw [zero_add]; omega)).familyPad.mono (by rw [one_mul]; exact h.loss_mul_le (by omega))
    le_rfl le_rfl le_rfl (Nat.pow_le_pow_right two_pos (by linarith)) (Nat.pow_le_pow_right two_pos (by omega))
    (Nat.pow_le_pow_right two_pos (by omega))

/-- **Lemma 21.8(b),** for `I` samples, where `d₀ = 4ρq`. -/
theorem shortForm (I : ℕ) {H : ℕ} (hq : q₀ ≤ q) (hd : 4 * ρ * q ≤ d) (hl : 6 * lam * d ≤ l) (short : l ≤ N) (hH : H ≤ N) :
    𝒟.ShortForm (I * ((2 ^ (10 * N) : ℕ) * ε)) I (2 ^ d) (2 ^ (4 * ρ * q)) (2 ^ H) (2 ^ l) (2 ^ (H + l - 2 * q)) := by
  have large := h.unit_large
  have root := h.sqrt_le (n := H + l) (by omega)
  refine (h.halving.shortForm (h.nonneg.trans (h.le_loss _)) h.rho_pos h.lam_pos hq hd (by linarith [Nat.zero_le (lam * d)]) hl
    (by omega)).mono ?_ le_rfl le_rfl
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.loss_mul_le (by omega)) (Nat.cast_nonneg I)

/-- **Proposition 21.10.** The paper's `h`, `l` and `d / q` are `s`, `s + n` and `u`. -/
theorem twoSidedForm {u s n : ℕ} (hd : d = q * u) (hs : s = 2 ^ 13 * ρ * d * u ^ 2) (zones : N ≤ 2 ^ q) (low : q₀ ≤ d)
    (ratio : lam ≤ u ^ 2) (fits : s ≤ n) (short : n ≤ N) :
    𝒟.TwoSidedForm ((2 ^ (11 * N) : ℕ) * ε) (2 ^ d) (2 ^ (4 * q)) (2 ^ s) (2 ^ n) (2 ^ (s + n - d)) := by
  have large := h.unit_large
  have wide := Nat.mul_le_mul_left (ρ * d) ratio
  have := Nat.le_mul_of_pos_right (ρ * d) h.lam_pos
  have := Nat.le_mul_of_pos_left d h.rho_pos
  have few := h.shortForm 1 (q := 4 * d) (l := s) (by omega) le_rfl (by linarith) (fits.trans short) short
  rw [Nat.cast_one, one_mul] at few
  obtain ⟨a, a', form⟩ := (few.mono le_rfl (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos (by omega))).twoSidedForm
    (v := 16 * ρ * u) hd (by rw [hd]; ring) (by rw [hs]; ring) (by omega) (by linarith) (by linarith) fits
  exact ⟨a, a', form.mono (h.loss_mul_le (by linarith))⟩

end PlainMinRank.Tests.PadsAndHints
