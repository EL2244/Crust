import RandomWiring.Asymptotics
import RandomWiring.Obstruction
import RandomWiring.Obstruction.Heights

/-! # What a hard cipher rules out, in terms of its block length alone -/

namespace RandomWiring
open Complexity Filter

variable {F : Type} [Words F] {a C₀ : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} {s ε : ℝ}
  (adm : Admissible S M) (s_pos : 0 < s) (s_lt : s < 1) (ε_pos : 0 < ε)
  (hard : HasPolynomialGaps {h | SomeCipherIsHard S M s ε C₀ h})
include adm s_pos s_lt ε_pos hard

omit s_pos s_lt ε_pos in
/-- What holds for all large hard ciphers holds for a set of block lengths with polynomial gaps. -/
theorem gaps_of_hard {Q : ℕ → ℕ → Prop}
    (holds : ∀ᶠ c in atTop, ∀ᶠ h in atTop, SomeCipherIsHard S M s ε C₀ h → Q c (blockLength F a h)) :
    ∃ c, HasPolynomialGaps {n | Q c n} :=
  let ⟨c, holds⟩ := holds.exists
  ⟨c, hard.mul_const (Nat.mul_pos (by have := adm.three_le; omega : 0 < a) (width_pos (F := F)))
    (holds.mono fun h holds hard => mul_assoc h a (width F) ▸ holds hard)⟩

/-- `not_both_gadgets` for the tall upper gadget. -/
theorem noTallPair : ∃ c, HasPolynomialGaps {n | NoTallPair F (ε ^ 2 / 4) c n} := by
  obtain ⟨C, not_both⟩ := not_both_gadgets adm s_pos s_lt ε_pos C₀
  refine gaps_of_hard adm hard ?_
  filter_upwards [eventually_linear_fits F adm.three_le (2000 * C) s_pos, eventually_cipherDepth F adm.three_le C₀]
    with c fits depth
  filter_upwards [not_both, fits, depth] with h not_both fits depth hard e small
  have fits := fits e small
  have : (0 : ℝ) ≤ C * e := by positivity
  obtain ⟨r, _, rounds, -, not_both⟩ := not_both hard _ (.inr rfl) e e (by linarith) (by linarith)
  obtain fails | fails := not_and_or.1 not_both <;> exact ⟨_, _, depth r rounds, fails⟩

/-- `not_both_gadgets` for the short upper gadget. -/
theorem noShortPair : ∃ c, HasPolynomialGaps {n | NoShortPair F (ε ^ 2 / 4) c n} := by
  obtain ⟨C, not_both⟩ := not_both_gadgets adm s_pos s_lt ε_pos C₀
  refine gaps_of_hard adm hard ?_
  filter_upwards [eventually_linear_fits F adm.three_le (60 * C) s_pos, eventually_short_fits F adm.three_le (2 * C),
    eventually_short_below F adm.three_le (a * 20), eventually_upper_size F adm.three_le (C₀ + 5)]
    with c fits₁ fits₂ below size
  filter_upwards [not_both, fits₁, fits₂, below, size]
    with h not_both fits₁ fits₂ below size hard e₁ e₂ x small₁ small₂ big
  obtain ⟨r, H₂, -, short, not_both⟩ :=
    not_both hard _ (.inl rfl) e₁ e₂ (fits₁ e₁ small₁) (by exact_mod_cast fits₂ e₂ small₂)
  refine ⟨_, fun ⟨lower, upper⟩ => not_both ⟨lower.mono (Nat.pow_le_pow_right two_pos ?_), upper.mono size⟩⟩
  calc a ^ (20 * H₂) ≤ (2 ^ a) ^ (20 * H₂) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2 ^ x := by rw [← pow_mul, ← mul_assoc]; exact Nat.pow_le_pow_right two_pos (below x H₂ big short)

/-- `not_upper_gadget`, for `s > 1/2`. -/
theorem noShortOne (half_lt : 1 / 2 < s) : ∃ c, HasPolynomialGaps {n | NoShortOne F (ε ^ 2 / 2) c n} := by
  obtain ⟨C, not_upper⟩ := not_upper_gadget adm s_pos s_lt ε_pos half_lt C₀
  refine gaps_of_hard adm hard ?_
  filter_upwards [eventually_short_fits F adm.three_le (2 * C), eventually_upper_size F adm.three_le (C₀ + 5)]
    with c fits size
  filter_upwards [not_upper, fits, size] with h not_upper fits size hard e small
  obtain ⟨d, not_upper⟩ := not_upper hard e (by exact_mod_cast fits e small)
  exact ⟨d, fun upper => not_upper (upper.mono size)⟩

end RandomWiring
