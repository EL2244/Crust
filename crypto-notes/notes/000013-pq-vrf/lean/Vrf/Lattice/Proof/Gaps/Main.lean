import Vrf.Lattice.Proof.Gaps.Game
import Vrf.Lattice.Proof.Walk.Main
import Vrf.Lattice.Proof.Correct.Main
/-! # Theorem 3 in the game: gaps at a fixed input, and gaps that an attacker finds -/
namespace Vrf.Lattice.Gaps
variable {P : Params} {e₁ e₂ : ℝ} {e : ℕ}

theorem complete_of (h : Meets P e₁ e₂) (n : (2⁻¹ : ℝ) ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169 ≤ 1 / 2 ^ e) : Complete P e :=
  fun _ hr x rnd => (h.gapAt_le hr x rnd).trans n
theorem noGaps_of (h : Meets P e₁ e₂) (n : (2⁻¹ : ℝ) ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169 ≤ 1 / 2 ^ e) : NoGaps P e :=
  fun _ hr A _ _ _ _ cA sA => (h.gaps_le hr A cA sA).trans (by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left n (sq_nonneg _))

/-! ## Numbers -/
theorem half_le {x : ℝ} (a b : ℕ) (c : ℚ) (hx : a ≤ x * b) (h : b ≠ 0 ∧ 0 ≤ c ∧ 2⁻¹ ^ a ≤ c ^ b) : (2⁻¹ : ℝ) ^ x ≤ c := by
  refine le_of_pow_le_pow_left₀ h.1 (by exact_mod_cast h.2.1) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx).trans ?_
  rw [Real.rpow_natCast]
  have := (Rat.cast_le (K := ℝ)).2 h.2.2
  push_cast at this; exact this
theorem total_of (a b a' b' : ℕ) (c c' : ℚ) (hx : a ≤ e₁ * b) (hx' : a' ≤ e₂ * b')
    (n : (b ≠ 0 ∧ 0 ≤ c ∧ 2⁻¹ ^ a ≤ c ^ b) ∧ (b' ≠ 0 ∧ 0 ≤ c' ∧ 2⁻¹ ^ a' ≤ c' ^ b') ∧ c + c' + 2⁻¹ ^ 169 ≤ 1 / 2 ^ e) :
    (2⁻¹ : ℝ) ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169 ≤ 1 / 2 ^ e := by
  have := (Rat.cast_le (K := ℝ)).2 n.2.2
  push_cast at this
  exact (add_le_add (add_le_add (half_le a b c hx n.1) (half_le a' b' c' hx' n.2.1)) le_rfl).trans this
/-- The premises of the bound, and the sum of its terms. -/
def Adds (P : Params) (e₁ e₂ : ℝ) (e : ℕ) : Prop := Meets P e₁ e₂ ∧ (2⁻¹ : ℝ) ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169 ≤ 1 / 2 ^ e
theorem Adds.both (h : Adds P e₁ e₂ e) : Complete P e ∧ NoGaps P e := ⟨complete_of h.1 h.2, noGaps_of h.1 h.2⟩

/-! ## The four sets, from the rate of success and the bounds on unclear claims and on tags -/
open Walk.Main
variable {r : ℝ} {t : ℕ} (hr : 0.1 ≤ r) (ht : 230 ≤ t)
include hr ht
theorem adds_cat1 (s : Succeeds cat1 r) (u : Unclear cat1 132.5) (c : Tags cat1 t) : Adds cat1 134.5 132.5 132 :=
  ⟨⟨allSized.1, Streams.Main.sets.1 _ (by simp), by decide, Correct.Main.correct, lemma5.2.1.1, shortKeys.1, u, ⟨_, hr, s⟩,
    ⟨_, by norm_num, precision.1⟩, _, ht, c⟩,
    total_of 134 1 265 2 (1 / 2 ^ 134) (0.7072 / 2 ^ 132) (by norm_num) (by norm_num) (by decide +kernel)⟩
theorem adds_cat3 (s : Succeeds cat3 r) (u : Unclear cat3 194.5) (c : Tags cat3 t) : Adds cat3 128.1 194.5 128 :=
  ⟨⟨allSized.2.1, Streams.Main.sets.1 _ (by simp), by decide, Correct.Main.correct, lemma5.2.1.2.1, shortKeys.2.1, u, ⟨_, hr, s⟩,
    ⟨_, by norm_num, precision.2.1⟩, _, ht, c⟩,
    total_of 1281 10 194 1 (0.934 / 2 ^ 128) (1 / 2 ^ 194) (by norm_num) (by norm_num) (by decide +kernel)⟩
theorem adds_cat5 (s : Succeeds cat5 r) (u : Unclear cat5 258.5) (c : Tags cat5 t) : Adds cat5 131 258.5 130 :=
  ⟨⟨allSized.2.2.1, Streams.Main.sets.1 _ (by simp), by decide, Correct.Main.correct, lemma5.2.1.2.2.1, shortKeys.2.2.1, u,
    ⟨_, hr, s⟩, ⟨_, by norm_num, precision.2.2.1⟩, _, ht, c⟩,
    total_of 131 1 258 1 (1 / 2 ^ 131) (1 / 2 ^ 258) (by norm_num) (by norm_num) (by decide +kernel)⟩
theorem adds_tight (s : Succeeds tight r) (u : Unclear tight 156.5) (c : Tags tight t) : Adds tight 134.5 156.5 134 :=
  ⟨⟨allSized.2.2.2, Streams.Main.sets.1 _ (by simp), by decide, Correct.Main.correct, lemma5.2.1.2.2.2, shortKeys.2.2.2, u,
    ⟨_, hr, s⟩, ⟨_, by norm_num, precision.2.2.2⟩, _, ht, c⟩,
    total_of 269 2 156 1 (0.7072 / 2 ^ 134) (1 / 2 ^ 156) (by norm_num) (by norm_num) (by decide +kernel)⟩
end Vrf.Lattice.Gaps
