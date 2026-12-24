import Mathlib.Order.Bounds.Defs
import Standards.Rfc7253.Lemmas

/-! What RFC 7253 asserts of `ntz` and of the limit on blocks. -/
namespace Standards.Rfc7253

theorem isGreatest_ntz (n : Nat) (h : 0 < n) : IsGreatest {x | 2 ^ x ∣ n} (ntz n) :=
  ⟨(dvd_iff_le_ntz n h _).2 (Nat.le_refl _), fun _ => (dvd_iff_le_ntz n h _).1⟩

theorem blocks_example : 2 ^ 48 * 128 = 2 ^ 55 ∧ 2 ^ 55 = 4 * 2 ^ 50 * 8 := by decide

end Standards.Rfc7253
