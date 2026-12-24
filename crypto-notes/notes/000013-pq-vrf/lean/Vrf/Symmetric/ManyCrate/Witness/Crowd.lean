import Vrf.Symmetric.ManyCrate.Statement.Ideal
/-! Where the term for the owners' inputs ends the figure of TesterJoined. -/
namespace Vrf.Symmetric.AsconVrf.Owners
/-- For inputs of 32 bytes, two roots of the figure at an ideal permutation reach 1/2 from (4 d + 1) m = 2^60 on and 1 from 2^62 on,
whatever the attacker's queries. -/
theorem crowd_void (In : Type) [Fintype In] (u : Setting) (m q d h n s : ℕ) (hI : Fintype.card In = 2 ^ 256) :
    let root := √((4 * d + 1) * (499 * idealWork In u m q d h n / 2 ^ 128 + (1 / 2 ^ s + m * Fintype.card In / 2 ^ 320) + 0))
    (2 ^ 60 ≤ (4 * d + 1) * m → 1 / 2 ≤ root + root) ∧ (2 ^ 62 ≤ (4 * d + 1) * m → 1 ≤ root + root) := by
  intro root
  have w : 0 ≤ idealWork In u m q d h n := sq_nonneg _
  have c : (Fintype.card In : ℝ) = 2 ^ 256 := by rw [hI, Nat.cast_pow, Nat.cast_ofNat]
  have all (x : ℝ) (hx : x ^ 2 * 2 ^ 64 ≤ (4 * d + 1) * m) : x ≤ root := by
    refine Real.le_sqrt_of_sq_le ?_
    have p : (0 : ℝ) ≤ (4 * d + 1) * (499 * idealWork In u m q d h n / 2 ^ 128 + 1 / 2 ^ s) := by positivity
    have e : (m : ℝ) * 2 ^ 256 / 2 ^ 320 = m / 2 ^ 64 := by
      rw [show (2 : ℝ) ^ 320 = 2 ^ 64 * 2 ^ 256 from (pow_add 2 64 256), mul_div_mul_right _ _ (by positivity)]
    rw [c, e]; nlinarith
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> have a' := (Nat.cast_le (α := ℝ)).2 a <;> push_cast at a'
  · linarith [all (1 / 4) (by linarith)]
  · linarith [all (1 / 2) (by linarith)]
end Vrf.Symmetric.AsconVrf.Owners
