import SumOfPermutations.Statements
import SumOfPermutations.Constructions

/-! # The simpler bounds (Corollary 6.3) -/

namespace SumOfPermutations
open Real (logb)

namespace SimulatorProgram
variable {X Y Q R : Shape} {S : SimulatorProgram X Y Q R} {G K : Type} [AddGroup G] [Fintype G] [Finite (X.Value G K)]
  [Finite (Y.Value G K)] [Nonempty (Y.Value G K)] {C : Construction (X.Value G K) (Y.Value G K) (Q.Value G K) (R.Value G K)}
  {q q' : ℕ} {ε ε' : ℝ}

theorem Simulates.mono (h : S.Simulates G K C q ε) (fewer : q' ≤ q) (le : ε ≤ ε') : S.Simulates G K C q' ε' :=
  fun D hD => (h D (hD.mono fewer)).trans le

theorem simulates_zero (h : 0 ≤ ε) : S.Simulates G K C 0 ε
  | .ret b, _ => by
    have play (F) : S.play G K F (.ret b) = ((S.start.run G K F ()).run ⟨0, 0⟩).map fun r => (b, r.2) := rfl
    cases b <;> simpa [idealWorld, play]

end SimulatorProgram

theorem almost_all_queries : AlmostAllQueries := by
  intro X Y Q R S G K _ _ _ _ _ C c large ⟨_, secure⟩ N n
  have pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hn : 32 ≤ n := le_logb_card large
  refine ⟨fun q hq => ?_, fun big q hq => ?_, fun hN => ?_⟩
  · obtain rfl | q_pos := q.eq_zero_or_pos
    · exact S.simulates_zero (by norm_num)
    obtain ⟨μ, μ_ge, μ_le, le⟩ := exists_bound_le_simple pos hn q_pos hq
    exact (secure q μ q_pos hq μ_ge μ_le).mono le_rfl le
  · obtain rfl | q_pos := q.eq_zero_or_pos
    · exact S.simulates_zero (by positivity)
    obtain ⟨q_le, μ, μ_ge, μ_le, le⟩ := exists_bound_le_vanishing (Real.two_rpow_logb pos).symm big hq
    exact (secure q μ q_pos q_le μ_ge μ_le).mono le_rfl le
  · rw [show (Fintype.card G : ℝ) = 2 ^ 128 from hN, Real.logb_two_two_pow] at secure
    exact (secure (2 ^ 121) 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono le_rfl bound_at_128

end SumOfPermutations
