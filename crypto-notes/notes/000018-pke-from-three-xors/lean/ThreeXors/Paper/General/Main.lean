import ThreeXors.Paper.General.Construction
import ThreeXors.Paper.General.Decompositions
import ThreeXors.Paper.General.FromTheFunction

/-! # The two halves together

`Construction` has the schemes, and `FromTheFunction` derives their hypothesis from Goldreich's function, by way of
`MakingPads`. The schemes need that hypothesis at two scales and with a constant times more bits of security than they
give. Both levels absorb such a loss. -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography

theorem Setting.HypothesisHolds.hypothesisFor {κ c₀ a : ℕ} {s : Setting κ c₀} {allowed : ℕ → ℕ → Prop} {β : ℕ → ℕ}
    (h : s.HypothesisHolds (Above allowed)) (enough : ∀ᶠ m in atTop, ∀ z ≥ m, allowed z (a * (β m + s.U ^ 2 * m))) :
    ∀ᶠ m in atTop, s.HypothesisFor a m (β m) := by
  filter_upwards [eventually_forall_ge_atTop.2 h, enough] with m holds enough
  suffices ∀ z ≥ m, s.Hypothesis z (2 ^ (a * (β m + s.U ^ 2 * m))) by
    simpa [HypothesisFor] using ⟨this m le_rfl, this _ (Nat.le_mul_of_pos_left m (by rw [U]; positivity))⟩
  intro z larger
  obtain ⟨S, _, holds, above⟩ := holds z larger
  simpa [Nat.log_pow] using Hypothesis.mono (holds z rfl) (Nat.two_pow_pos _) (above _ (enough z larger))

theorem halves_meet : HalvesMeet := by
  refine fun κ c₀ a s => ⟨fun holds q => ?_, fun holds => ?_⟩
  · refine Setting.HypothesisHolds.hypothesisFor (above_polynomialSize holds (a * (q + s.U ^ 2)))
      (.of_forall fun m z larger => ?_)
    exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ larger)
  · obtain ⟨r, pos, above⟩ := above_subexponentialSize holds
    refine ⟨r * 2, by omega, Setting.HypothesisHolds.hypothesisFor above ?_⟩
    filter_upwards [eventually_loss_le (a * s.U ^ 2) pos] with m loss z larger
    calc a * (2 ^ (m / (r * 2)) + s.U ^ 2 * m) ≤ a * s.U ^ 2 * (2 ^ (m / (r * 2)) + m) := by
          rw [mul_assoc, mul_add (s.U ^ 2)]
          gcongr
          exact Nat.le_mul_of_pos_left _ (by rw [Setting.U]; positivity)
      _ ≤ 2 ^ (m / r) := loss _ le_rfl
      _ ≤ 2 ^ (z / r) := Nat.pow_le_pow_right two_pos (Nat.div_le_div_right larger)

/-- The hypothesis makes both kinds of scheme secure. -/
theorem secureAt_of_hypothesisFor {κ c₀ a₀ a β : ℕ} {E O} (encrypts : EncryptionWorks κ c₀ a₀ a E)
    (obfuscates : ObfuscationWorks κ c₀ a₀ a O) {p : Parameters κ c₀} (small : β + 2 ≤ 2 ^ p.m)
    (hypothesis : p.HypothesisFor a p.m β) : SecureAt E O p β :=
  ⟨encrypts.secure p β small hypothesis, fun l t short => (obfuscates.good ⟨p, l, t, short⟩).trans
    (Law.pr_mono _ fun _ good => ⟨good.1, good.2 β hypothesis⟩)⟩

/-- **The function's only role is in the proof of security.** -/
theorem same_schemes_for_every_function : SameSchemesForEveryFunction := by
  obtain ⟨κ, hκ, c₀, a₀, a, ⟨E, encrypts⟩, ⟨O, obfuscates⟩, -⟩ := general_construction
  refine ⟨κ, c₀, a₀, a, E, O, encrypts, obfuscates, fun k M stretch => ?_⟩
  obtain ⟨s, gives⟩ := one_wayness_gives_hypothesis κ hκ c₀ k M stretch
  refine ⟨s, fun P balanced => ⟨fun hard q => ?_, fun hard => ?_⟩⟩
  · filter_upwards [(halves_meet κ c₀ a s).1 (gives P balanced _ (.inl rfl) hard) q, eventually_ge_atTop c₀,
      (by growth : ∀ᶠ m : ℕ in atTop, q * m + 2 ≤ 2 ^ m)] with m hypothesis isScale small
    exact ⟨isScale, secureAt_of_hypothesisFor encrypts obfuscates (p := ⟨s, m, isScale⟩) small hypothesis⟩
  · obtain ⟨r, two, hypothesis⟩ := (halves_meet κ c₀ a s).2 (gives P balanced _ (.inr rfl) hard)
    refine ⟨r, two, ?_⟩
    filter_upwards [hypothesis, eventually_ge_atTop c₀, eventually_ge_atTop 2] with m hypothesis isScale large
    have small : 2 ^ (m / r) + 2 ≤ 2 ^ m := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' large
      have half : 2 ^ ((m + 2) / r) ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ (Nat.div_lt_self (by omega) two))
      have := m.two_pow_pos
      rw [pow_succ] at half
      rw [pow_succ, pow_succ]
      omega
    exact ⟨isScale, secureAt_of_hypothesisFor encrypts obfuscates (p := ⟨s, m, isScale⟩) small hypothesis⟩

end ThreeXors.Paper
