import RingLPN.Ring.Basic

/-!
# Lifting from `R / (Φ)` to `R`

For odd `n`, a residue modulo `Φ` has one lift of each parity. If the parity of the errors is known, a sample modulo `Φ`
therefore lifts to a sample over `R` with the same error.
-/

noncomputable section
namespace RingLPN.Exact
open Complexity

variable {n : ℕ} [NeZero n]

/-- The element of parity `β` that is congruent to `x` modulo `Φ`. -/
def lift (β : F2) (x : R n) : R n := x + (x.parity + β) • Φ

theorem modΦ_lift (β : F2) (x : R n) : (lift β x).modΦ = x.modΦ := R.modΦ_add_smul _ _

theorem lift_parity (x : R n) : lift x.parity x = x := by rw [lift, CharTwo.add_self_eq_zero, zero_smul, add_zero]

variable (odd : Odd n)
include odd

theorem parity_lift (β : F2) (x : R n) : (lift β x).parity = β := by
  rw [lift, R.parity_add, R.parity_smul, R.parity_Φ odd, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem lift_add_smul (β c : F2) (x : R n) : lift β (x + c • Φ) = lift β x := by
  rw [lift, R.parity_add, R.parity_smul, R.parity_Φ odd, add_assoc, ← add_smul,
    (by decide : ∀ p c β : F2, c + (p + c * 1 + β) = p + β), lift]

theorem lift_modΦ (β : F2) (x : R n) : lift β x.modΦ = lift β x := by rw [R.modΦ, lift_add_smul odd]

/-- Lifting respects the equation of a sample. -/
theorem lift_mul_add (α σ : F2) (a s e : R n) : lift (α * σ + e.parity) (a * s + e) = lift α a * lift σ s + e := by
  obtain ⟨c, eq⟩ : ∃ c : F2, lift α a * lift σ s + e = a * s + e + c • Φ := by
    have expand : lift α a * lift σ s = a * s + ((s.parity + σ) • (lift α a * Φ) + (a.parity + α) • (s * Φ)) := by
      simp only [lift, Algebra.smul_def]
      ring
    rw [expand, R.mul_Φ, R.mul_Φ, smul_smul, smul_smul, ← add_smul]
    exact ⟨_, add_right_comm ..⟩
  rw [← lift_add_smul odd _ c, ← eq]
  simpa only [R.parity_add, R.parity_mul, parity_lift odd] using lift_parity (lift α a * lift σ s + e)

omit odd in
/-- A uniform residue, lifted with a uniform parity, is uniform. -/
theorem ex_lift (g : R n → ℝ) : ((unif (R n)).ex fun a => (unif F2).ex fun α => g (lift α a)) = (unif (R n)).ex g :=
  calc _ = (unif (R n)).ex fun a => (unif F2).ex fun c => g (a + c • Φ) :=
        Law.ex_congr _ fun a => ex_unif_comp (law_add_left a.parity) fun c : F2 => g (a + c • Φ)
    _ = _ := by
        rw [Law.ex_comm]
        simp only [ex_unif_comp (law_add_right _) g, Law.ex_const]

/-- Lift the multiplier with a uniform parity, and the right-hand side with the parity `β` of the errors. -/
def liftSample (β : F2) (p : R n × R n) : Law (R n × R n) := law fun α : F2 => (lift α p.1, lift β p.2)

/-- A sample modulo `Φ` lifts to a sample whose secret is the even lift of the original secret. -/
theorem sample_bind_liftSample {ψ : Law (R n)} {β : F2} (known : ∀ e ∈ ψ.support, e.parity = β) (s : R n) :
    ((sample ψ s).bind fun p => liftSample β (p.1.modΦ, p.2.modΦ)) = sample ψ (lift 0 s) := Law.ext' fun g => by
  refine Eq.trans (Law.ex_congr (unif (R n)) fun a => ?_) (ex_lift fun a => ψ.ex fun e => g (a, a * lift 0 s + e))
  rw [Law.ex_comm]
  refine ψ.ex_congr_support fun e he => (unif F2).ex_congr fun α => ?_
  simp only [Law.ex_pure, lift_modΦ odd, ← lift_mul_add odd, mul_zero, zero_add, known e he]

end RingLPN.Exact
