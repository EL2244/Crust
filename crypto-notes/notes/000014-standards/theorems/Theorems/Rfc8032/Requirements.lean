import Standards.Rfc8032.Requirements
import Theorems.Rfc8032.Tables

/-! RFC 8032, 4: which schemes are PureEdDSA. -/
namespace Standards.Rfc8032

theorem Ed25519.pure_iff (v : Scheme) : v.parameters.Pure ↔ v.RecommendedVariant := by
  cases v <;> simp only [Scheme.RecommendedVariant, iff_true, iff_false]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun h => by simpa [Scheme.parameters, Scheme.PH] using congrArg List.length (h [] (Nat.succ_pos _))

theorem Ed448.pure_iff (v : Scheme) {max : ℕ} (hm : 456 < max) : (v.parameters max hm).Pure ↔ v.RecommendedVariant := by
  cases v <;> simp only [Scheme.RecommendedVariant, iff_true, iff_false]
  · exact fun _ _ => rfl
  · exact fun h => by simpa [Scheme.parameters, Scheme.PH] using congrArg List.length (h [] (Nat.zero_lt_of_lt hm))

end Standards.Rfc8032
