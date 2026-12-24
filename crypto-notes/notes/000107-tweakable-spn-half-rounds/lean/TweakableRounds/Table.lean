import TweakableRounds.Introduction
import TweakableRounds.FurtherRound

/-!
# Table 1

Each entry is Theorem 1.1 at a whole number of queries just above the printed power of two. The last two entries for 256 blocks are
the value for seven rounds, since with more rounds the condition on ε fails there.
-/

noncomputable section
namespace TweakableRounds

variable {w r : ℕ} {level : ℝ}

theorem Reaches.succ (h : Reaches w r level) : Reaches w (r + 1) level := fun X Tw _ _ layer q card universal few =>
  further_round X Tw w r q q _ layer (h X Tw _ q card (fun _ => universal _) few)

/-- A whole number just above 2^(tenths/10), for `tenths ≥ 100`. The list holds 1024 · 2^(i/10), rounded up. -/
private def queries (tenths : ℕ) : ℕ :=
  [1024, 1098, 1177, 1261, 1352, 1449, 1553, 1664, 1783, 1911][tenths % 10]! * 2 ^ (tenths / 10 - 10)

/-- Theorem 1.1 at `queries tenths`. What remains is arithmetic with the given numbers. -/
private theorem reaches (tenths : ℕ) (printed : level * 10 = tenths := by norm_num)
    (above : 1 ≤ w ∧ 1 ≤ r ∧ 2 ^ tenths ≤ queries tenths ^ 10 := by decide +kernel)
    (small : let q := queries tenths; let ε : ℝ := w * (q + w * q) * ((w + 1) / (2 ^ 128 - w))
      (w : ℝ) ≤ 2 ^ 128 ∧ (r + 1) ^ 2 * w * ε ≤ 1 / 4 ∧ 64 * r * q * (4 * ε) ^ r ≤ 1 / 2 := by norm_num [queries]) :
    Reaches w r level := by
  intro X Tw _ _ layer q _ universal few users D budget
  have fewer : q ≤ queries tenths := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by decide) (Nat.zero_le _) (le_trans ?_ above.2.2)
    have power := pow_le_pow_left₀ q.cast_nonneg few 10
    rw [← Real.rpow_natCast (2 ^ level), ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, printed, Real.rpow_natCast] at power
    exact_mod_cast power
  have secure := main X Tw w r _ _ _ layer above.1 above.2.1 (div_nonneg (by positivity) (sub_nonneg.2 small.1)) universal small.2.1
  exact secure.mono small.2.2 users D ⟨budget.1.mono fewer, fun i => (budget.2 i).mono fewer⟩

/-- **The paper's rows of Table 1.** -/
theorem table : Statements.Table := by
  have seven : Reaches 256 7 87.9 := reaches 879
  simp only [Statements.Table, List.forall_mem_cons]
  exact ⟨⟨reaches 769, reaches 873, reaches 936, reaches 979, reaches 1009, reaches 1049, reaches 1075, nofun⟩,
    reaches 653, reaches 743, reaches 797, reaches 834, reaches 860, seven.succ, seven.succ.succ.succ, nofun⟩

end TweakableRounds
