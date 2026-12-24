import Shared.Cryptography.Levels
import Shared.LinearAlgebra.GrowthTactic

/-!
# Bits of security at powers of two

In the companion papers, lengths are powers of two and security is measured in bits. So an assumption is used only at such
lengths, and for a conclusion every length is rounded up. Both kinds of hardness survive a reduction that needs `O(L + z)` bits of
security to supply `L` bits at the length `2 ^ z`.
-/

namespace NashFromLpn
open Cryptography Filter

theorem eventually_linear_le_two_pow (c : ℕ) {r : ℕ} (pos : 0 < r) : ∀ᶠ z in atTop, c * (z + 1) ≤ 2 ^ (z / r) := by
  have grows : ∀ᶠ w : ℕ in atTop, c * (r * (w + 1)) ≤ 2 ^ w := by growth
  filter_upwards [(Nat.tendsto_div_const_atTop pos.ne').eventually grows] with z large
  exact (Nat.mul_le_mul_left c (Nat.lt_mul_div_succ z pos)).trans large

/-- The two cases of Theorems 10.2 and 10.3. -/
inductive Hardness
  | polynomial
  | subexponential

namespace Hardness

/-- The two cases as levels of the shared library. -/
def level : Hardness → Level
  | polynomial => Polynomially
  | subexponential => Subexponentially

/-- Let `T z L` say that something of length `2 ^ z` has `L` bits of security. In the polynomial case, for each `i` it has `i z`
bits for all large `z`. In the subexponential case it has `2 ^ (z / r)` bits, for some `r` and all large `z`. -/
def Holds : Hardness → (ℕ → ℕ → Prop) → Prop
  | polynomial, T => ∀ i, ∀ᶠ z in atTop, ∀ L ≤ i * z, T z L
  | subexponential, T => ∃ r > 0, ∀ᶠ z in atTop, ∀ L ≤ 2 ^ (z / r), T z L

variable {hardness : Hardness} {P : ℕ → ℕ → ℝ → Prop} {T T' : ℕ → ℕ → Prop}

instance : hardness.level.IsStandard := by cases hardness <;> unfold level <;> infer_instance

/-! ## A polynomial loss -/

/-- The reduction may use its assumption at any larger length, and may assume that `L ≤ 2 ^ z`. -/
theorem Holds.reduce (h : hardness.Holds T) (c z₀ : ℕ)
    (step : ∀ z ≥ z₀, ∀ L ≤ 2 ^ z, (∀ ζ ≥ z, ∀ L' ≤ c * (L + z), T ζ L') → T' z L) : hardness.Holds T' := by
  cases hardness with
  | polynomial =>
    intro i
    filter_upwards [eventually_ge_atTop z₀, eventually_forall_ge_atTop.2 (h (c * (i + 1))),
      show ∀ᶠ z : ℕ in atTop, i * z ≤ 2 ^ z by growth] with z large h small L hL
    exact step z large L (hL.trans small) fun ζ longer L' hL' => h ζ longer L' <| calc L'
      _ ≤ c * (i * ζ + ζ) := by grw [hL', hL, longer]
      _ = c * (i + 1) * ζ := by ring
  | subexponential =>
    obtain ⟨r, pos, h⟩ := h
    refine ⟨r * 2, by omega, ?_⟩
    filter_upwards [eventually_ge_atTop z₀, eventually_forall_ge_atTop.2 h,
      eventually_linear_le_two_pow c (r := r * 2) (by omega)] with z large h small L hL
    refine step z large L (hL.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self ..))) fun ζ longer L' hL' => h ζ longer L' ?_
    have half : z / (r * 2) + z / (r * 2) ≤ ζ / r := by grw [← longer, ← Nat.div_div_eq_div_mul]; omega
    have := Nat.le_mul_of_pos_right z (Nat.two_pow_pos (z / (r * 2)))
    calc L'
      _ ≤ c * ((z + 1) * 2 ^ (z / (r * 2))) := hL'.trans (Nat.mul_le_mul_left c (by linarith))
      _ ≤ 2 ^ (z / (r * 2) + z / (r * 2)) := by grw [← mul_assoc, small, pow_add]
      _ ≤ 2 ^ (ζ / r) := Nat.pow_le_pow_right two_pos half

theorem Holds.imp (h : hardness.Holds T) (step : ∀ z L, T z L → T' z L) : hardness.Holds T' :=
  h.reduce 1 0 fun z _ L _ h => step z L (h z le_rfl L (by omega))

/-! ## From levels to bits, and back -/

/-- A claim about all large lengths holds at the powers of two. -/
theorem holds_of_level (h : hardness.level P) (mono : Monotonic P) :
    hardness.Holds fun z L => P (2 ^ z) (2 ^ L) (1 / (2 ^ L : ℕ)) := by
  have powers : Tendsto (2 ^ · : ℕ → ℕ) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  cases hardness with
  | polynomial =>
    exact fun i => (powers.eventually (h i)).mono fun z h L le =>
      mono.of_le h L.two_pow_pos ((Nat.pow_le_pow_right two_pos le).trans_eq (pow_mul' ..))
  | subexponential =>
    obtain ⟨q, h⟩ := (subexponentially_iff mono).1 h
    refine ⟨q + 1, q.succ_pos, (powers.eventually h).mono fun z h L le => h L ((Nat.pow_le_pow_left le q).trans ?_)⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ q.le_succ).trans (Nat.div_mul_le_self ..))

/-- Conversely, the length `n` may be served by any power of two `2 ^ scale n ≥ n`. -/
theorem Holds.level (h : hardness.Holds T) (mono : Monotonic P) (scale : ℕ → ℕ) (covers : ∀ n, n ≤ 2 ^ scale n)
    (step : ∀ n > 0, ∀ L, T (scale n) L → P n (2 ^ L) (1 / (2 ^ L : ℕ))) : hardness.level P := by
  have grows : Tendsto scale atTop atTop :=
    tendsto_atTop_atTop.2 fun N => ⟨2 ^ N, fun n large => (Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans (covers n))⟩
  cases hardness with
  | polynomial =>
    intro c
    filter_upwards [eventually_gt_atTop 0, grows.eventually (h c)] with n pos h
    exact mono.of_le (step n pos _ (h _ le_rfl)) (Nat.pow_pos pos) ((Nat.pow_le_pow_left (covers n) c).trans (pow_mul' ..).ge)
  | subexponential =>
    obtain ⟨r, hr, h⟩ := h
    refine Subexponentially.intro (2 * r) ?_
    filter_upwards [eventually_gt_atTop 0, grows.eventually h, grows.eventually_ge_atTop r] with n pos h large L root
    refine step n pos L <| h L <| (Nat.pow_le_pow_iff_left (n := 2 * r) (by omega)).1 (root.trans ((covers n).trans ?_))
    rw [← pow_mul]
    have rounded := Nat.lt_div_mul_add (a := scale n) hr
    have once := Nat.le_mul_of_pos_left r (Nat.div_pos large hr)
    exact Nat.pow_le_pow_right two_pos (by linarith)

end Hardness
end NashFromLpn
