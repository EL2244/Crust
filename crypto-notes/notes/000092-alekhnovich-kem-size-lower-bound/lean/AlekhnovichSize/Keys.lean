import AlekhnovichSize.Keys.AnyKey
import AlekhnovichSize.Keys.UsualKey

/-!
# Cleverer keys do not avoid the square (Section 4)

The key of a secure one-bit scheme hides a sparse vector (`Keys.HiddenWord`), and so decoding `O(√(n lg n))` errors is about as
hard as breaking the scheme (`Keys.AnyKey`). Theorem 4.2 follows because decoding `t` errors has only `O(t)` bits of security.
Theorem 4.3 follows together with the security of the usual scheme (`Keys.UsualKey`).
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Real

/-- Theorem B.3 for efficient schemes, in which `a`, `lg W` and `lg n` are all `O(lg x)`. -/
theorem decoding_hard_of_isEfficient (c : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ (x k : ℕ) (E : OneBitScheme k) (lam : ℝ), 2 ≤ x →
    E.IsEfficient x c → BitSecure lam E.Hides → C * logb 2 x ≤ lam →
      ∃ r t : ℕ, 0 < r ∧ r ≤ k ∧ k ≤ 2 * r ∧ t ^ 2 ≤ C * (k * logb 2 x) ∧
        BitSecure (lam - C * logb 2 x) (Unpredictable (SD (2 * r) r t)) := by
  refine ⟨10 ^ 11 * (4 * c + 1), by omega, fun x k E lam two efficient hides large => ?_⟩
  have x2 : (2 : ℝ) ≤ x := mod_cast two
  have lg1 := one_le_logb one_lt_two x2
  have clg : 0 ≤ c * logb 2 x := by positivity
  have α0 : (0 : ℝ) < 1 / x ^ c := by positivity
  have lg_le {m : ℕ} (le : m ≤ x ^ c) : logb 2 m ≤ c * logb 2 x := by
    simpa only [Nat.cast_pow, logb_pow] using logb_natCast_le_logb_natCast one_le_two le
  have overlap : E.overlap (1 / x ^ c) ≤ (3 * c + 1) * logb 2 x := by
    have h1 : (1 : ℝ) ≤ E.h := mod_cast E.h_pos (α0.trans_le efficient.decrypts)
    simp (disch := positivity) only [OneBitScheme.overlap, log_div, log_mul, log_pow, log_one]
    linarith [efficient.shortKey, mul_le_of_le_one_right E.ℓ.cast_nonneg log_two_lt_one.le, log_le_logb_two h1,
      lg_le efficient.size.sender, mul_le_mul_of_nonneg_left (log_le_logb_two (one_le_two.trans x2)) c.cast_nonneg]
  push_cast at large ⊢
  have h : E.Secure (x ^ c) (1 / x ^ c) lam := ⟨efficient.size, α0, efficient.decrypts, hides, by linarith [lg_le le_rfl]⟩
  obtain ⟨r, P⟩ := exists_anyKeyParameters h.one_le_overlap h.overlap_le_length
  obtain ⟨pos, le, half, -⟩ := P.shortened
  refine ⟨r, _, pos, le, half, P.weight_le.trans ?_, fun T T1 => (h.decoding_hard P T T1).mono le_rfl ?_⟩
  · have : 18 * E.overlap (1 / x ^ c) ≤ 10 ^ 11 * (4 * c + 1) * logb 2 x := by linarith
    linarith [mul_le_mul_of_nonneg_right this k.cast_nonneg]
  · have length := lg_le efficient.size.length
    push_cast at length
    exact div_le_div_of_nonneg_left T.cast_nonneg (by positivity) (rpow_le_rpow_of_exponent_le one_le_two (by linarith))

/-- **Theorem 4.2.** -/
theorem length_bound : LengthBound := by
  intro c
  obtain ⟨C, C0, hard⟩ := decoding_hard_of_isEfficient c
  have C0 : (0 : ℝ) < C := mod_cast C0
  refine ⟨1 / (72 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, show ∀ᶠ lam : ℕ in atTop, (C + 5 * c) * logb 2 lam + 7 ≤ lam / 2 by growth]
    with lam two large k E efficient hides
  have lg : 0 < logb 2 lam := logb_pos one_lt_two (mod_cast two)
  have clg : 0 ≤ c * logb 2 lam := by positivity
  have lam0 := lam.cast_nonneg (α := ℝ)
  obtain ⟨r, t, pos, le, -, light, hard⟩ := hard lam k E lam two efficient hides (by linarith)
  have length := logb_natCast_le_logb_natCast one_le_two ((Nat.mul_le_mul_left 2 le).trans efficient.size.length)
  push_cast [logb_pow] at length
  have heavy : (lam : ℝ) ≤ 12 * t := by linarith [bits_le_weight hard pos]
  rw [div_le_iff₀ lg, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ lam0 heavy 2]

/-- If circuits of size `S` have correlation at most `1 / S`, then the scheme has `lg S` bits of security. -/
theorem OneBitScheme.Hides.bitSecure {k S : ℕ} {E : OneBitScheme k} (hides : E.Hides S (1 / S)) (pos : 0 < S) :
    BitSecure (logb 2 S) E.Hides := by
  intro T T1 guess small
  have S0 : (0 : ℝ) < S := mod_cast pos
  rw [two_rpow_logb S0]
  rcases le_total T S with le | le
  · exact (hides guess (small.mono le)).trans (div_le_div_of_nonneg_right (mod_cast T1) S0.le)
  · exact E.recipient.ex_le_const fun _ => (unif _).ex_le_const fun _ => (unif _).ex_le_const fun _ => Law.ex_le_const _ fun _ =>
      (le_of_abs_le (abs_bitSign _).le).trans ((one_le_div S0).2 (mod_cast le))

/-- Enough bits of security at one weight give polynomial security at every larger one. -/
private theorem hard_at_larger_weight {r s t c : ℕ} {lam : ℝ} (hard : BitSecure lam (Unpredictable (SD (2 * r) r s)))
    (bits : (2 * c + 7) * logb 2 r ≤ lam) (large : 500 ≤ r) (le : s ≤ t) (half : t ≤ r) :
    Unpredictable (SD (2 * r) r t) (r ^ c) (1 / (r ^ c : ℕ)) := by
  have : 0 < r ^ c := Nat.pow_pos (by omega)
  refine (hard_with_more_errors (hard _ (by omega)) le (by omega) (by omega)).mono le_rfl ?_
  have large : (500 : ℝ) ≤ r := mod_cast large
  have r1 : (1 : ℝ) ≤ r := by linarith
  have secure : (r : ℝ) ^ (2 * c + 7) ≤ 2 ^ lam := le_rpow_of_logb_le one_lt_two (by rw [logb_pow]; exact mod_cast bits)
  have gates : (2 * r : ℝ) ^ 5 + r ^ c ≤ 33 * (r ^ 5 * r ^ c) := by
    nlinarith only [one_le_pow₀ r1 (n := 5), one_le_pow₀ r1 (n := c)]
  push_cast
  calc _ ≤ (3 * r * (5 * (33 * (r ^ 5 * r ^ c)) / r ^ (2 * c + 7)) : ℝ) :=
        mul_le_mul (by linarith) (div_le_div₀ (by positivity) (by linarith) (by positivity) secure)
          (by positivity) (by positivity)
    _ = (495 / r / r ^ c : ℝ) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith)) (by positivity)

/-- A secure family of schemes makes decoding hard, at the slightly smaller lengths that Theorem B.3 gives. -/
theorem SecureFamily.decodingHard {E : ∀ k, OneBitScheme k} (h : SecureFamily E) : ∃ c₀ > 0, DecodingHard c₀ := by
  obtain ⟨⟨c, efficient⟩, secure⟩ := h
  obtain ⟨C, C0, hard⟩ := decoding_hard_of_isEfficient c
  have C0 : (0 : ℝ) < C := mod_cast C0
  obtain ⟨c₀, pos, square⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ^ 2 = C := ⟨√C, sqrt_pos.2 C0, sq_sqrt C0.le⟩
  refine ⟨c₀, pos, fun j => frequently_atTop.2 fun r₀ => ?_⟩
  obtain ⟨r₁, light⟩ := eventually_atTop.1
    (show ∀ᶠ r : ℕ in atTop, criticalWeight c₀ (2 * r) ≤ r by unfold criticalWeight; growth)
  obtain ⟨k, hides, efficient, large⟩ :=
    ((secure (C + 2 * j + 7)).and_eventually (efficient.and (eventually_ge_atTop (1000 + 2 * (r₀ + r₁))))).exists
  have bits := OneBitScheme.Hides.bitSecure hides (Nat.pow_pos (by omega))
  push_cast [logb_pow] at bits
  have lg := logb_two_natCast_nonneg k
  obtain ⟨r, t, -, le, half, weight, hard⟩ := hard k k (E k) _ (by omega) efficient bits
    (by linarith [show 0 ≤ (2 * j + 7) * logb 2 k by positivity])
  refine ⟨r, by omega, hard_at_larger_weight hard ?_ (by linarith [Nat.zero_le (r₀ + r₁)]) ?_ (light r (by omega))⟩
  · linarith [mul_le_mul_of_nonneg_left (logb_natCast_le_logb_natCast one_le_two le) (show (0 : ℝ) ≤ 2 * j + 7 by positivity)]
  have longer : k * logb 2 k ≤ (2 * r : ℕ) * logb 2 (2 * r : ℕ) :=
    mul_le_mul (mod_cast half) (logb_natCast_le_logb_natCast one_le_two half) lg (Nat.cast_nonneg _)
  refine Nat.cast_le.1 (le_trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_) (Nat.le_ceil _))
  rw [mul_pow, square, sq_sqrt (le_trans (by positivity) longer)]
  exact weight.trans (mul_le_mul_of_nonneg_left longer C0.le)

/-- **Theorem 4.3.** -/
theorem decoding_necessary : DecodingNecessary :=
  ⟨fun ⟨_, secure⟩ => secure.decodingHard, fun ⟨c₀, pos, hard⟩ => ⟨_, usual_key_suffices c₀ pos hard⟩⟩

end AlekhnovichSize
