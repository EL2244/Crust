import BlockCiphers.LargeSBoxes
import ManyRounds.Encryption.Ingredients
import ThreeXors.Paper.Translation.Conclusions
import ThreeXors.Paper.Translation.GateLists

/-! # The main theorem (Section 8)

The scheme of *Three XORs and an AND Gate* is secure given two ingredients (`scheme_from_sums_and_hints`). One is a sum
of products of k lookups that is hard to predict from a number of examples that is the ρ-th power of its length, where
ρ² is a large multiple of k. The other is a hard hint problem. A wide enough cipher provides both: it is such a sum for
every k, with ρ proportional to k, and it makes the hint problem hard. -/

noncomputable section
namespace ManyRounds
open Filter

/-- **Theorem 8.2.** -/
theorem encryption_from_any_latin_squares : Statements.EncryptionFromAnyLatinSquares := by
  intro r rounds θ pos _
  obtain ⟨c, scheme⟩ := BlockCiphers.LargeSBoxes.scheme_from_sums_and_hints 2 two_pos
  -- Take powers of two with b ≥ 1/θ, with ρ large, and with k = 16ρb factors.
  obtain ⟨b, ρ, J, hb, b_pos, ρ_pos, J_pos, factors, enough⟩ := exists_factors c pos
  replace scheme := scheme (2 ^ J) ρ 0 (Nat.two_pow_pos J) enough
  filter_upwards [unpredictable_sums (r := r) (by omega) J_pos, eventually_ge_atTop (300 * r),
    eventually_ge_atTop (5 * r * b), eventually_few_examples factors] with D sums wide wider few
  replace sums := sums _ ρ (Nat.lt_succ_self _) ρ_pos
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ b_pos)) few)
  have hints := hard_hints rounds wide
  -- Neither ingredient needs more plaintexts than the assumption allows.
  have resists {e : ℕ} (he : e * b ≤ D ^ 2) {Z level : ℕ → ℕ} (size : ∀ u, 2 ^ level u ≤ Z u)
      (secure : ∀ᶠ u in atTop, ∃ C : Design D u, KPA (C.cipher r) (plaintexts θ D u) (Z u)) : Resists r D e level :=
    secure.mono fun u ⟨C, h⟩ => ⟨C, h.mono (pow_le_plaintexts hb he pos u) (size u)⟩
  have forSums : ρ * (4 * D ^ 2 / 2 ^ J + 1) * b ≤ D ^ 2 := by omega
  have forHints : 5 * D * r * b ≤ D ^ 2 := by rw [pow_two]; exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left D wider)
  constructor
  · intro secure
    have size (J u : ℕ) : 2 ^ (J * u) ≤ (4 ^ u) ^ J := by rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_left (by decide) _
    exact Bridges.encryption_polynomial <| scheme.1 (sums.1 fun J => resists forSums (size J) (secure J))
      (hints.1 fun J => resists forHints (size J) (secure J))
  · intro ε ε_pos secure
    obtain ⟨s, s_pos, level⟩ := exists_two_pow_div_le ε_pos
    have size (u : ℕ) := Nat.pow_le_pow_right two_pos (level u)
    obtain ⟨s', s'_pos, hard⟩ := hints.2 s s_pos (resists forHints size secure)
    obtain ⟨_, obfuscation, encryption⟩ :=
      scheme.2 _ s' (by positivity) s'_pos (sums.2 s s_pos (resists forSums size secure)) hard
    exact ⟨Bridges.encryption_exponential encryption, obfuscation.onDescriptions.for_gate_lists⟩

end ManyRounds
