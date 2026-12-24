import PlainMinRank.Statements
import PlainMinRank.Attackers.Matrices

/-! # The scheme runs in polynomial time -/

namespace PlainMinRank
open Complexity Cryptography

namespace Scheme

/-- For a rational exponent `a / b`, the rank is the least `r` with `n ^ a ≤ r ^ b`, so a machine can search for it. -/
theorem ptime_power {y : ℚ} (pos : 0 < y) : PTime enc fun n : ℕ => power n y := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 pos).le
  have le_iff (n r : ℕ) : power n y ≤ r ↔ n ^ a ≤ r ^ y.den := by
    have : (y : ℝ) * y.den = a := by rw [Rat.cast_def, ha, div_mul_cancel₀ _ (by exact_mod_cast y.den_nz)]; simp
    rw [power, Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) r.cast_nonneg y.den_nz, ← Real.rpow_natCast,
      ← Real.rpow_mul n.cast_nonneg, this, Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have some (n : ℕ) : ∃ r, n ^ a ≤ r ^ y.den := ⟨_, (le_iff n _).1 le_rfl⟩
  have eq : (fun n => power n y) = fun n => Nat.find (some n) := funext fun n =>
    le_antisymm ((le_iff _ _).2 (Nat.find_spec (some n))) (Nat.find_min' _ ((le_iff n _).1 le_rfl))
  have bounded := polyBounded_power y
  rw [eq] at bounded ⊢
  exact PTime.find some (by ptime) (pbound_of_polyBounded bounded)

section
variable {r K v : ℕ → ℕ} (hr : PTime enc r) (hK : PTime enc K) (hv : PTime enc v)
include hr hK hv

theorem gen_efficient : Samplable fun n => (schemeWith n (r n) (K n) (v n)).gen := by
  simp only [schemeWith, codeword, Law.bind_eq, Law.pure_eq]
  efficient

theorem enc_efficient : PPT fun n => Function.uncurry (schemeWith n (r n) (K n) (v n)).enc := by
  simp only [schemeWith, table, innerProduct, Law.bind_eq, Law.pure_eq]
  efficient

theorem dec_efficient : Efficient fun n => Function.uncurry (schemeWith n (r n) (K n) (v n)).dec := by
  simp only [schemeWith]
  efficient

end

/-- The scheme is efficient for every rank that can be computed in polynomial time. -/
theorem isEfficient {r : ℕ → ℕ} (hr : PTime enc r) : Encryption.IsEfficient fun n => scheme n (r n) :=
  have hv : PTime enc fun n => 8 * r n ^ 2 := by ptime
  have hK : PTime enc fun n => (n ^ 2 - 8 * r n ^ 2) / 2 := by ptime
  ⟨gen_efficient hr hK hv, enc_efficient hr hK hv, dec_efficient hr hK hv⟩

end Scheme

theorem scheme_is_efficient : SchemeIsEfficient := fun _ pos _ => Scheme.isEfficient (Scheme.ptime_power pos)

end PlainMinRank
