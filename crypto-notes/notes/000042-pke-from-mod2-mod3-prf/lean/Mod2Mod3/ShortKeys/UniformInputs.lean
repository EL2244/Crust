import Mod2Mod3.Scheme.LongKeys
import Mod2Mod3.ShortKeys.CircularSecurity
import Mod2Mod3.ShortKeys.Primitives

/-! # Short keys and uniform inputs

If the inputs are uniform and no longer than the key, then both ingredients are in place: the sums of products come from low
depth, as they do for the mod-2/mod-3 function, and circular security is automatic. -/

namespace Mod2Mod3
open Cryptography BlockCiphers.Standard Filter

/-- Theorem 12.2 for functions of logarithmic depth with short uniform inputs. -/
theorem encryption_of_shallow_function (d : ℕ) : ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ {s β : ℝ}, s₀ < s → β < s / s₀ →
    (∀ᶠ n : ℕ in atTop, HardShallowFunction d s n) → PKE β := by
  obtain ⟨s₀, lower, upper, encryption⟩ := long_keys (d * 24) (2 * d + 1)
  refine ⟨s₀, lower, upper, fun {s β} above β_lt hard => ?_⟩
  obtain ⟨γ, one_lt, β_lt_γ, γ_lt⟩ := exists_margin (by linarith) above β_lt
  have layered : ∀ᶠ n : ℕ in atTop,
      HardLayeredFunction (d * 24) (2 * d + 1) 2 s n ∧ HardShortKey (d * 24) (2 * d + 1) 2 s n := by
    filter_upwards [hard, eventually_ge_atTop (2 ^ 12)] with n ⟨p, F, Ω, _, _, key, narrow, shallow, hard⟩ large
    have short : n ≤ n ^ (2 * d + 1) := Nat.le_self_pow (by omega) n
    exact ⟨⟨Fin n, inferInstance, p, F, Ω, inferInstance, inferInstance, key, by simpa using short, narrow,
        shallow.layered large, hard⟩,
      p, F, Ω, Str p, inferInstance, inferInstance, inferInstance, inferInstance, key, uniformInputs, narrow.trans short,
        shallow.layered large, hard⟩
  have circular : CircularSecurity γ := hints_of_short_keys (layered.mono fun _ => And.right) one_lt (by nlinarith)
  exact encryption above one_lt β_lt β_lt_γ (layered.mono fun _ => And.left) circular

end Mod2Mod3
