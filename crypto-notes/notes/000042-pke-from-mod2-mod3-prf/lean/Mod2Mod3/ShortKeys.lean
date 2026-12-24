import Mod2Mod3.ShortKeys.AnyInputs
import Mod2Mod3.ShortKeys.UniformInputs
import Mod2Mod3.Statements

/-! # The theorems on short keys (Section 12)

If the key is short, then circular security needs no special idea: a solver for the hint problem would find the key too
quickly (`ShortKeys.CircularSecurity`). For uniform inputs the sums of products are used as they are for the mod-2/mod-3
function (`ShortKeys.UniformInputs`). Inputs that depend on the key cannot be shared by many keys, so there the pointers are
taken from the key and the tables are public (`ShortKeys.AnyInputs`).

The paper deduces everything from the second case. We use it only where it is needed. -/

namespace Mod2Mod3
open Filter

/-- **Theorem 3.1.** -/
theorem from_shallow_weak_prf : FromShallowWeakPRF := by
  intro d
  obtain ⟨s₀, lower, upper, encryption⟩ := encryption_of_shallow_function d
  refine ⟨s₀, upper, fun s above F shallow secure => ?_⟩
  obtain ⟨s', above', below⟩ := exists_between (lt_min upper above)
  obtain ⟨β, one_lt, β_lt⟩ := exists_between ((one_lt_div (by linarith)).2 above')
  exact ⟨β, one_lt, encryption above' β_lt
    (hard_of_weakPRF (by linarith) (lt_min_iff.1 below).1 (lt_min_iff.1 below).2 shallow secure)⟩

/-- **Theorem 12.2.** -/
theorem from_short_keys : FromShortKeys := by
  intro r c
  obtain ⟨s₀, lower, upper, encryption⟩ := encryption_of_short_keys r c
  refine ⟨s₀, lower, upper, fun s above _ p F layered ⟨q, hard⟩ β β_lt => encryption (q := q + 1) above β_lt ?_⟩
  filter_upwards [layered, hard, eventually_ge_atTop 2] with n ⟨narrow, layered⟩ hard two
  exact hardShortKey_of_not_predictable two narrow layered.inW hard

/-- **Corollary 12.3(a).** -/
theorem from_block_cipher : FromBlockCipher := by
  intro d
  obtain ⟨s₀, lower, upper, encryption⟩ := encryption_of_shallow_function d
  refine ⟨s₀, lower, upper, fun s above _ L ℓ E dense short shallow secure β β_lt => ?_⟩
  have pos : 0 < s₀ := by linarith
  obtain ⟨γ, one_lt, β_lt_γ, smaller⟩ := exists_margin pos above β_lt
  exact encryption (s := γ * s₀) (by nlinarith) ((lt_div_iff₀ pos).2 (by nlinarith))
    (hard_of_block_cipher (by nlinarith) smaller dense short shallow secure)

/-- **Corollary 12.3(b).** -/
theorem from_secret_key_encryption : FromSecretKeyEncryption := by
  intro d
  obtain ⟨s₀, lower, upper, encryption⟩ := encryption_of_short_keys (d * 24) (2 * d + 1)
  refine ⟨s₀, lower, upper, fun s above _ schemes β β_lt => encryption (q := 2) above β_lt ?_⟩
  filter_upwards [schemes, eventually_ge_atTop (2 ^ 12)] with n ⟨c, S, shallow, secure⟩ large
  exact S.hardShortKey large shallow secure

end Mod2Mod3
