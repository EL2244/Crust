import SearchToDecision.Rounds.TwoOutcomes
import SearchToDecision.Rounds.NotUniform
import SearchToDecision.Rounds.LargeNorm
import SearchToDecision.Counting.Noticeable

/-!
# Every invariant is fragile (Lemma 9.1, proved in Section 11.6)

An invariant that is not fragile is noise-stable with a parameter `r` that is a small power of `N`. Unless there is a weak
solver, one round replaces `r` by its square root, and multiplies the cost by a fixed power of `r`. After about `log log N`
rounds `r` is a constant, and so is the variance, which Step 2 rules out. The total cost is polynomial because
`r · r^(1/2) · r^(1/4) ⋯ ≤ r²`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **One round.** -/
theorem one_round (hq : 4 ≤ card F) : ∃ a D₀ : ℕ, ∀ h : ℕ, ∃ H ≥ h, ∀ D ≥ D₀, ∃ ω : ℕ, ∀ᶠ X in hard F A,
    ∀ r : ℕ, ω < r → r ^ (a + 1) ≤ X.N → X.NoiseStable H X.s D (r ^ 2) → X.NoiseStable H (r ^ ω * X.s) D r := by
  obtain ⟨p, outcomes⟩ := two_outcomes F A hq
  obtain ⟨a₁, D₁, largeNorm⟩ := stable_of_large_norm F A hq p
  obtain ⟨a₂, D₂, notUniform⟩ := stable_of_not_uniform F A hq p
  refine ⟨a₁ + a₂, D₁ + D₂, fun h => ?_⟩
  obtain ⟨H, more, ω₁, largeNorm⟩ := largeNorm h
  refine ⟨H, more, fun D enough => ?_⟩
  obtain ⟨ω₀, outcomes⟩ := outcomes D
  obtain ⟨ω₂, notUniform⟩ := notUniform H ω₀
  refine ⟨ω₁ + ω₂ + ω₀, ?_⟩
  filter_upwards [of_large outcomes, hard_resize largeNorm ω₀, hard_resize notUniform ω₀, of_large (large_one_le_s F A)]
    with X outcomes largeNorm notUniform s_ge r big small stable
  have r_pos : 0 < r := by omega
  have one_le : (1 : ℝ) ≤ r := Nat.one_le_cast.2 r_pos
  have below {a : ℕ} (le : a ≤ a₁ + a₂ + 1) : r ^ a ≤ X.N := (Nat.pow_le_pow_right r_pos le).trans small
  have r_le : r ≤ X.N := by simpa using below (a := 1) (by omega)
  have cost_ge : 1 ≤ r ^ ω₀ * X.s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le) s_ge
  have cost_le : r ^ ω₀ * X.s ≤ X.N ^ ω₀ * X.s := by gcongr
  have finish {ω D' : ℕ} (cheap : ω ≤ ω₁ + ω₂) (fewer : D' ≤ D) (stable : X.NoiseStable H (r ^ ω * (r ^ ω₀ * X.s)) D' r) :
      X.NoiseStable H (r ^ (ω₁ + ω₂ + ω₀) * X.s) D r := by
    obtain ⟨y, B, hy, rest⟩ := stable.more_steps r_pos fewer
    exact ⟨y, B, hy.mono (by rw [pow_add _ _ ω₀, mul_assoc]; gcongr), rest⟩
  rcases outcomes H r (by omega) r_le stable with large | irregular
  · exact finish (by omega) (by omega) (largeNorm _ cost_ge cost_le r (by omega) (below (by omega)) large)
  · exact finish (by omega) (by omega) (notUniform _ cost_ge cost_le r (by omega) (below (by omega)) irregular)

/-- The end of the rounds. With a constant parameter, a noise-stable invariant has constant variance, and so it is common. -/
theorem not_stable_at_constant (H D K : ℕ) : ∀ᶠ X in hard F A, ∀ r : ℕ, 0 < r → r ≤ K → ¬X.NoiseStable H X.s D r := by
  filter_upwards [no_constant_variance F A H (v := 1 / (K + 1 : ℕ) ^ (2 * D)) (by positivity)]
    with X small r r_pos r_le ⟨y, B, hy, few, slow⟩
  exact (small y B hy few).not_ge (le_trans (by gcongr; omega) (slow.le.trans (variance_T_le D y)))

/-- **The rounds.** No invariant is noise-stable with a parameter `2^(2^i)` that is at most a small power of `N`. -/
theorem not_stable (hq : 4 ≤ card F) : ∃ a D₀ : ℕ, ∀ h : ℕ, ∀ D ≥ D₀, ∀ᶠ X in hard F A,
    ∀ i : ℕ, (2 ^ 2 ^ i) ^ (a + 1) ≤ X.N → ¬X.NoiseStable h X.s D (2 ^ 2 ^ i) := by
  obtain ⟨a, D₀, round⟩ := one_round F A hq
  refine ⟨a, D₀, fun h D enough => ?_⟩
  obtain ⟨H, more, round⟩ := round h
  obtain ⟨ω, round⟩ := round D enough
  filter_upwards [hard_resize round ω, hard_resize (not_stable_at_constant F A H D (ω ^ 2 + 2)) ω, of_large (large_one_le_s F A)]
    with X round last s_ge
  have descent (i : ℕ) : ∀ r : ℕ, r = 2 ^ 2 ^ i → r ^ (a + 1) ≤ X.N → ∀ s : ℝ, 1 ≤ s → r ^ ω * s ≤ X.N ^ ω * X.s →
      ¬X.NoiseStable H s D r := by
    have within {r : ℕ} {s : ℝ} (pos : 0 < r) (s_ge : 1 ≤ s) (budget : r ^ ω * s ≤ X.N ^ ω * X.s) : s ≤ X.N ^ ω * X.s :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (Nat.one_le_cast.2 pos))).trans budget
    induction i with
    | zero => exact fun r two _ s s_ge budget => last s s_ge (within (by omega) s_ge budget) r (by omega) (by omega)
    | succ i ih =>
      obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ 2 ^ i := ⟨_, rfl⟩
      have pos : 0 < r := hr ▸ Nat.pow_pos two_pos
      rw [pow_succ 2 i, pow_mul, ← hr]
      rintro _ rfl small s s_ge budget stable
      have s_le := within (Nat.pow_pos pos) s_ge budget
      rcases le_or_gt r ω with constant | big
      · exact last s s_ge s_le _ (Nat.pow_pos pos) (le_add_right (Nat.pow_le_pow_left constant 2)) stable
      have smaller := (Nat.pow_le_pow_left (Nat.le_self_pow two_ne_zero r) _).trans small
      exact ih r hr smaller (r ^ ω * s) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 pos)) s_ge)
        (le_trans (le_of_eq (by push_cast; ring)) budget) (round s s_ge s_le r big smaller stable)
  rintro i small ⟨y, B, hy, few, slow⟩
  have r_le := (Nat.le_self_pow a.succ_ne_zero _).trans small
  exact descent i _ rfl small X.s s_ge (by gcongr) ⟨y, B, hy, few.trans more, slow⟩

/-- **Lemma 9.1 (the variance decays quickly).** -/
theorem all_fragile (hq : 4 ≤ card F) : AllFragile F A := fun x => by
  obtain ⟨a, D₀, unstable⟩ := not_stable F A hq
  filter_upwards [eventually_ge_atTop D₀, eventually_ge_atTop ((a + 1) * x)] with d enough many h
  filter_upwards [unstable h d enough, of_large (large_isLarge F A (2 ^ (a + 1)))] with X unstable hX y B hy few
  -- Take the largest parameter to which the rounds apply.
  obtain ⟨i, small, next⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun i => X.N < (2 ^ 2 ^ i) ^ (a + 1))
    hX.length_ge.not_gt ⟨X.N, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).trans_le (Nat.le_self_pow a.succ_ne_zero _)⟩
  have power : X.N ^ x ≤ (2 ^ 2 ^ i) ^ (2 * d) :=
    calc X.N ^ x ≤ ((2 ^ 2 ^ (i + 1)) ^ (a + 1)) ^ x := by gcongr
      _ = (2 ^ 2 ^ i) ^ (2 * ((a + 1) * x)) := by ring
      _ ≤ (2 ^ 2 ^ i) ^ (2 * d) := Nat.pow_le_pow_right (by positivity) (by omega)
  refine (not_lt.1 fun slow => unstable i (not_lt.1 small) ⟨y, B, hy, few, slow⟩).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (mod_cast power)

end SearchToDecision
