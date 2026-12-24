import Vrf.Hash.SelfSalt.Proof.Late
/-! The claims on forks, for both kinds of attacker. -/
namespace Vrf.Hash.SelfSalt
open Common

theorem loadFigures : LoadFigures := by
  refine ⟨by rw [loads, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_add], fun N h => ?_, fun N h => (heavyQ_le h).trans ?_⟩
  · have := choose_le h
    unfold heavy loads
    calc _ ≤ ((2 ^ 161 * 256 ^ 17 : ℕ) : ℝ) * (N * (((2 ^ 128 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (1 / 256 ^ 17) ^ 32) := by gcongr
      _ = N * (((2 ^ 161 * 256 ^ 17 : ℕ) : ℝ) * ((((2 ^ 128 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (1 / 256 ^ 17) ^ 32)) := by ring
      _ ≤ N * (1 / 2 ^ 204) := by gcongr; norm_num [Nat.factorial]
      _ = _ := by ring
  · have : (N : ℝ) ≤ 2 ^ 63 := by exact_mod_cast h
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
theorem noPair : NoPair := fun w _ _ _ e => by
  have z {X} (A : Code X (Pair w)) : ((pure () : Code X Unit) >>= fun _ => A >>= pure) = A := by simp
  exact ⟨fun A q h => (congrArg (both e) (z (A ()))).symm.trans_le
      (both_le e (n₁ := 0) (n₂ := 0) (post := fun _ => pure) (rule_counted h _) trivial fun _ _ => trivial),
    fun A q d h c => (congrArg (both e) (z (A.shadow ()))).symm.trans_le
      (both_le e (n₁ := 0) (n₂ := 0) (post := fun _ => pure) (rule_quantum c _) trivial fun _ _ => trivial)⟩
theorem unique : Unique := fun _ _ _ _ e s =>
  ⟨fun _ _ h => by simpa only [forkBound, pairBound, add_assoc] using forks_le e (rule_counted h (s + 2)) (rule_counted h (s + 32)),
   fun _ _ _ _ c => by simpa only [forkBoundQ, pairBoundQ, add_assoc] using forks_le e (rule_quantum c (s + 2)) (rule_quantum c (s + 32))⟩
/-- A chance below the general bounds is below the page's, which exceed 1 outside their ranges. -/
theorem at17 {I X α : Type} {game : (I → Code X α) → ℝ} {x} (one : ∀ A, game A ≤ 1) (k : Keeps game x (forkBound 17) (forkBoundQ 17)) :
    Keeps game x (fun n => (n + 2) / 2 ^ 128) fun n => 10 * (n + 2) ^ 2 / 2 ^ 128 := by
  refine ⟨fun A q h => ?_, fun A q d h c => ?_⟩
  · generalize e : q + x = n
    by_cases l : n + 2 ≤ 2 ^ 128
    · exact (e ▸ k.1 A q h).trans ((figures n).1 l).2
    · refine (one A).trans ((one_le_div (by positivity)).2 ?_)
      exact_mod_cast (not_le.1 l).le
  · generalize e : q + h + x = n
    by_cases l : n + 32 ≤ 2 ^ 63
    · exact (e ▸ k.2 A q d h c).trans ((figures n).2 l).2
    · refine (one _).trans ((one_le_div (by positivity)).2 ?_)
      have : (3 * 2 ^ 61 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 3 * 2 ^ 61 ≤ n + 2)
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 2) (by norm_num))
theorem unique17 : Unique17 := fun _ _ e s => at17 (fun _ => Env.pr_le_one ..) (unique 17 _ _ e s)
theorem outsiders : Outsiders := by
  have a : ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) n N s,
      Keeps (outsider e n N s) (s + n * (N + 1)) (pairBound w) (pairBoundQ w) := fun _ _ _ _ e n N s =>
    ⟨fun _ _ h => by simpa only [pairBound, add_assoc] using outsider_le e (rule_counted h (s + n * (N + 1) + 2)),
     fun _ _ _ _ c => by simpa only [pairBoundQ, add_assoc] using outsider_le e (rule_quantum c (s + n * (N + 1) + 2))⟩
  exact ⟨a, fun _ _ e n N s => at17 (fun _ => Env.pr_le_one ..)
    ⟨fun A q h => ((a 17 _ _ e n N s).1 A q h).trans (le_add_of_nonneg_right (heavy_nonneg ..)),
     fun A q d h c => ((a 17 _ _ e n N s).2 A q d h c).trans (le_add_of_nonneg_right (sq_nonneg _))⟩⟩
end Vrf.Hash.SelfSalt
