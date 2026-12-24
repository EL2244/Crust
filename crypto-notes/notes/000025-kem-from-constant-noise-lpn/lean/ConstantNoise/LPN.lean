import ConstantNoise.Background.Powers
import ConstantNoise.Experiments
import ConstantNoise.LPN.Program

/-!
# The reduction from LPN

The solver places n + L of its samples in one column of the experiment. It alters them so that they remain samples if a
chosen linear equation holds for the secret, and become uniform otherwise. So the experiment is a coin that tells, very
faintly, whether the equation holds.

The secret of LPN is 320 bits longer than a secret of the scheme. The solver cancels 157 coordinates by adding samples
that agree on them, and eliminates 163 more with samples that it guesses to be free of noise. It can check this guess on
the experiment before it uses it.

| File | Step |
|-|-|
| `Column`, `Gap` | Choosing a column, and joining runs into tosses |
| `Samples`, `Batches`, `Coins` | Making coins from samples |
| `Solver` | Finding the secret |
| `Sieve`, `Buckets`, `TossProgram`, `Program` | The cost |

This solver is simpler than the paper's and needs a somewhat larger gap. The paper splits the 320 bits as 176 + 144,
shares its buckets among many tosses, and reads only half of the secret from the experiment.
-/

noncomputable section
namespace ConstantNoise
open LPN

/-- A test that separates buckets from uniform bits, and is cheap enough, gives a solver. -/
theorem LPN.solvable_of_separates {k R B T : ℕ} {D : Test R k} (hk : k = 4032) (hR : R = 1392640) (separates : Separates D B)
    (hD : Procedure D (runCost T + .ofTime (2 ^ 41))) (few : B ≤ 2 ^ 103) (time : (B + 1) * T ≤ 2 ^ 202 + 2 ^ 144) :
    LPNSolvable 4352 (2 ^ (245.5 : ℝ)) (2 ^ 144) := by
  obtain ⟨h, z, b, hh, hz, hb⟩ : ∃ h z b : ℕ, h = 103 ∧ z = 54 ∧ b = 163 := ⟨_, _, _, rfl, rfl, rfl⟩
  -- The third part is read in p pieces of d bits.
  obtain ⟨p, d, hp, hd⟩ : ∃ p d : ℕ, p = 24 ∧ d = 168 := ⟨_, _, rfl, rfl⟩
  have cut : Fin p × Fin d ≃ Fin k := finProdFinEquiv.trans (finCongr (by rw [hp, hd, hk]))
  -- The search makes N tosses, and each piece takes m.
  obtain ⟨N, m, tries, counts⟩ : ∃ N m tries : ℕ, N = 693 * 10 ^ 10 ∧ m = 172 * 10 ^ 9 ∧ tries = 40 := ⟨_, _, _, rfl, rfl, rfl⟩
  obtain ⟨rule, flip, success⟩ := solver_succeeds (a := h + z) (b := b) (N := N) (m := m) (tries := tries) separates cut
    (by omega) (by rw [counts.1]; norm_num) (by rw [counts.2.1]; norm_num)
  have cost := readsOnly_solver (D := D) (B := B) rule cut flip ⟨hh, hz, hb, hk, hp, hd⟩ counts
    (readsOnly_toss hh hz hb hk hR hD few time)
  -- The time is 1.39 · 2^245, and the limit is √2 · 2^245.
  have root : (179 * 2 ^ 238 : ℝ) ≤ 2 ^ (245.5 : ℝ) := le_two_rpow 2455
  rw [show 4352 = h + z + (b + k) by omega]
  exact cost.routine.solvesLPN (by omega) (by norm_num) (le_trans (by norm_num) root) (by norm_num)
    (Law.const_le_ex _ fun s => le_trans (by norm_num) (success s))

open Parameters in
/-- **The reduction from LPN.** -/
theorem columns_stay_rare : ColumnsStayRare := by
  intro hard T E experiment short α large _ time
  have α0 : 0 < α := lt_of_lt_of_le (by positivity) large
  have hR : n + L = 1392640 := by rw [n_eq, L_eq]
  -- A toss joins B runs, and takes about the time 2^202 whatever α is.
  obtain ⟨B, many, few⟩ : ∃ B : ℕ, 1 ≤ 32 * α * B ∧ 32 * α * (B - 1) ≤ 1 :=
    ⟨⌈1 / (32 * α)⌉₊, (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _),
      (le_div_iff₀' (by positivity)).1 (sub_le_iff_le_add.2 (Nat.ceil_lt_add_one (by positivity)).le)⟩
  have pos : (0 : ℝ) ≤ B - 1 := sub_nonneg.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => by norm_num [e] at many))
  have buckets : (B : ℝ) ≤ 2 ^ 103 := by linarith only [mul_le_mul_of_nonneg_right large pos, few]
  have total : (B + 1 : ℝ) * T ≤ 2 ^ 202 + 2 ^ 144 := by
    have short : (T : ℝ) ≤ 2 ^ 143 := by exact_mod_cast short
    linarith only [mul_le_mul_of_nonneg_right time pos, few, short]
  -- If the probability moved too far, some column would give a test that separates, and hence a solver.
  have stays {c : ℝ} {i i' : ℕ} (c0 : 0.236 ≤ c) (c1 : c ≤ 1.001) (ends : i = 0 ∧ i' = 64 ∨ i = 64 ∧ i' = 0)
      (low : (hybrid E i).pr (· = true) ≤ c ^ 2 * α) : (hybrid E i').pr (· = true) ≤ (c + 0.02) ^ 2 * α := by
    refine not_lt.1 fun high => hard ?_
    obtain ⟨j, χ, r, separates⟩ := exists_separating_test α0 many c0 c1 ends low high
    exact solvable_of_separates k_eq hR separates
      (procedure_columnTest (T := T) k_eq hR (Procedure.mono experiment (by simp only [runCost]; count_costs; omega)) j χ r)
      (by exact_mod_cast buckets) (by exact_mod_cast total)
  have uniform : (hybrid E 0).pr (· = true) = chance E (unif _) := by rw [hybrid_zero, Law.pr_bind, chance]
  have noisy : (hybrid E 64).pr (· = true) = chance E lpnInput := by rw [hybrid_last]; rfl
  rw [← uniform, ← noisy]
  exact ⟨fun low => (stays le_rfl (by norm_num) (.inl ⟨rfl, rfl⟩) low).trans_eq (by norm_num),
    fun low => (stays (by norm_num) le_rfl (.inr ⟨rfl, rfl⟩) low).trans_eq (by norm_num)⟩

end ConstantNoise
