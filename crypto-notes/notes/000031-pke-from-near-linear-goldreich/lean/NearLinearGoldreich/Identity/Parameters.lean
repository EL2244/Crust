import NearLinearGoldreich.Identity.FiveFactors
import Foundations.Math.Roots

/-! # The parameters of Section 13

Everything is a power of B. The digests use Q = B³, one use of a tool leaves 2^(B^14) cylinder intersections, and the
number of bits that we have to save is Δ = d/B². The exponents are larger than the paper's. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Filter Finset Pke

/-- B is large enough for the tools, there are enough blocks, and the address is much longer than the blocks. -/
structure Large (L : Layout) (B d : ℕ) : Prop where
  large : 40 ≤ B
  tools : ∃ u W, Tools L u W (B ^ 3) (2 * d) (B ^ 14) ∧ (16 * W) ^ 5 * 5 ≤ B
  coefficients : ∀ n D, n ≤ B ^ 9 * d → RemovesCoefficients n D (D * B) L.f' (D * B * L.f')
  short : B ^ 40 ≤ L.T
  long : B ^ 40 * L.f ≤ L.T'
  pos : 0 < L.f
  pos' : 0 < L.f'
  saving : B ^ 38 * (L.f * L.f') ≤ d / B ^ 2

variable {L : Layout} {B d : ℕ}

/-- One more factor B absorbs any constant up to 40. -/
theorem absorb (large : 40 ≤ B) (i j x : ℕ) (lt : i < j := by omega) : 40 * (B ^ i * x) ≤ B ^ j * x := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ large).trans ((pow_succ' B i).ge.trans (Nat.pow_le_pow_right (by omega) lt)))

theorem absorb_pow (large : 40 ≤ B) (i j : ℕ) (lt : i < j := by omega) : 40 * B ^ i ≤ B ^ j := by
  simpa only [mul_one] using absorb large i j 1 lt

theorem Large.pow_le (h : Large L B d) : B ^ 38 ≤ d / B ^ 2 := (Nat.le_mul_of_pos_right _ (Nat.mul_pos h.pos h.pos')).trans h.saving

theorem eventually_large (A : ℕ) : ∀ᶠ B : ℕ in atTop, ∀ (L : Layout) (d : ℕ), L.T = B ^ 40 → L.T' = B ^ 40 * L.f → 0 < L.f → 0 < L.f' →
    B ^ 40 * L.f * L.f' ≤ d → d ≤ B ^ A → Large L B d := by
  -- The number u of players is the 26th root of B.
  obtain ⟨u₀, referee⟩ := eventually_atTop.1 ((hasReferee (52 * (A + 1))).and
    (show ∀ᶠ u : ℕ in atTop, (16 * (3 * u + 1) ^ 5) ^ 5 * 5 ≤ u ^ 26 by growth))
  have cubes : ∀ᶠ B : ℕ in atTop, ∀ f m m', 0 < f → m ≤ 2 ^ B ^ 3 → m + m / B ^ 3 + (B ^ 3) ^ 4 ≤ m' → HasDigest (B ^ 3) f m m' :=
    let ⟨Q, h⟩ := eventually_atTop.1 hasDigest
    eventually_atTop.2 ⟨Q, fun B hB => h _ (le_trans hB (Nat.le_self_pow (by omega) B))⟩
  filter_upwards [eventually_ge_atTop 40, eventually_ge_atTop ((u₀ + 1 + 2) ^ 26), cubes, removesCoefficients (9 + A),
    show ∀ᶠ B : ℕ in atTop, 2 * B ^ A + B ^ 40 ≤ 2 ^ B by growth] with B large root digest removes exp L d short long pos pos' size le
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have self (i : ℕ) (h : i ≠ 0 := by omega) : B ≤ B ^ i := Nat.le_self_pow h B
  rw [mul_assoc] at size
  have blocks : L.f * L.f' ≤ d := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans size
  have hf := Nat.le_mul_of_pos_right L.f pos'
  have hf' := Nat.le_mul_of_pos_left L.f' pos
  obtain ⟨u, hu, below, above⟩ : ∃ u, u₀ < u ∧ u ^ 26 ≤ B ∧ B ≤ u ^ 52 := ⟨_, nthRoot_bounds (by omega) root⟩
  obtain ⟨referee, loss⟩ := referee u hu.le
  replace loss := loss.trans below
  refine ⟨large, ⟨u, _, ⟨by omega, le_rfl, fun l hl h => referee l hl (h.trans ?_),
    fun m m' h => digest _ m m' pos (le_trans (by omega) (pow (self 3))), cyl_of_low (by have := self 40; omega) ?_, ?_⟩, loss⟩,
    fun n D h => removes n D _ (h.trans ?_) pos' (le_trans (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left A 9))),
    short.ge, long.ge, pos, pos', (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (le_trans (le_of_eq (by ring)) size)⟩
  · rw [pow_mul]
    exact le_trans (by rw [pow_succ']; exact Nat.mul_le_mul (by omega) le) (Nat.pow_le_pow_left above _)
  · calc L.T * (L.f + 1) ^ (B ^ 3) ^ 4 ≤ 2 ^ B * (2 ^ B) ^ (B ^ 3) ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = 2 ^ (B + B ^ 13) := by rw [← pow_mul 2, ← pow_add]; congr 1; ring
      _ ≤ _ := pow (by have := absorb_pow large 13 14; have := self 13; omega)
  · have := Nat.le_self_pow (show 5 ≠ 0 by omega) (16 * (3 * u + 1) ^ 5)
    exact le_trans (le_trans (by omega) (self 14)) Nat.lt_two_pow_self.le
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ le

end NearLinearGoldreich.Shortening
