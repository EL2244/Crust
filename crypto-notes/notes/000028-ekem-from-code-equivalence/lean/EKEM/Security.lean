import EKEM.FourCodes
import EKEM.ChosenCiphertexts
import EKEM.Costs.Test
import EKEM.Security.Numbers

/-! # The security of eKEM (Theorems 11.2 and 4.2)

An attacker gives a test on four codes. The test almost never accepts unrelated pads (`test_hybrid_two`), and it is not
much slower than `m` runs of the attacker (`feasible_checkedTest`). If it often accepted the real pads it would find the
mask, so it does not (`rarely_accepts`). That bounds the attacker's advantage (`advantage_le`). -/

noncomputable section
namespace EKEM
set_option exponentiation.threshold 512

theorem general_bound : GeneralBound := by
  intro c P hP hard A U T Q q runs fits hU steps asks superposed m δ hm pos small large fewQueries fast
  have rare (i : Fin U) : ((hybrid 0).bind (test A T m i)).pr (· = true) ≤ δ ^ 2 := by
    rw [← hybrid_bind_checkedTest]
    refine (rarely_accepts hard hP (feasible_checkedTest runs fits hU steps asks hm i) pos small large ?_ ?_).le
    · have square : (m * Q : ℝ) ≤ m * Q ^ 2 := by exact_mod_cast Nat.mul_le_mul_left m (Nat.le_self_pow two_ne_zero Q)
      rw [hybrid_bind_checkedTest]
      exact (test_hybrid_two asks i hU).trans (by linarith)
    · rw [div_le_iff₀ (by positivity), N₀] at fast
      push_cast at fast ⊢
      linarith
  have root : √(q * U * δ ^ 2 / m) = δ * √(q * U / m) := by
    rw [mul_div_right_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq pos.le, mul_comm]
  have bound := advantage_le hU steps asks superposed hm (by linarith) rare
  rwa [root, ← mul_assoc] at bound

/-- An attacker with fewer than 2¹⁰ steps makes no query, and with more than 2¹²⁸ there is nothing to prove. -/
theorem secure_of_middle {E : HashedKEM} {c : Computer} (h : ∀ A U T, c.Runs A → A.QueriesFit maxQuery → U ≤ 2 ^ 32 →
    A.CostsAtMost attackerSteps T → 2 ^ 10 ≤ T → T ≤ 2 ^ 128 → E.advantage A U ≤ T / 2 ^ 128) : E.Secure c 128 := by
  intro A U T runs fits hU cost
  rcases lt_or_ge T (2 ^ 10) with few | low
  · rw [advantage_eq_zero E cost few]; positivity
  rcases le_total T (2 ^ 128) with high | many
  · exact h A U T runs fits hU cost low high
  · exact (E.advantage_le_one A U).trans ((one_le_div (by positivity)).2 (by exact_mod_cast many))

theorem quantum_security : QuantumSecurity := fun hard =>
  secure_of_middle fun _ _ _ _ => quantum_bound general_bound hard

theorem classical_security : ClassicalSecurity := fun hard =>
  secure_of_middle fun _ _ _ runs => classical_bound general_bound hard (runs rfl)

/-- Theorem 4.2(a) when a query counts as a single step. -/
theorem quantum_security_unit (hard : Assumption .quantum 370) (A : Program Query) (U T : ℕ)
    (fits : A.QueriesFit maxQuery) (hU : U ≤ 2 ^ 32) (cost : A.CostsAtMost (fun _ => 1) T) :
    eKEM.advantage A U ≤ T / 2 ^ 128 :=
  quantum_bound_unit general_bound hard fits hU cost

end EKEM
