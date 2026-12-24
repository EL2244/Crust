import WorstCaseLpn.Blocks
import WorstCaseLpn.Labels
import WorstCaseLpn.Masks

/-! # Counting the equations (Section 3.2)

There are `N = T ^ n` unknowns, and the chain ends in a seed of `T ^ a` bits. Up to a factor `T ^ c` that depends on neither,

* the labels need `T ^ n` masks, and
* the `T ^ a` votes consume `T ^ (n + a)` of the `T ^ (σ n)` equations.

With constant noise the last seed gives `T ^ (σ a)` masks. So we need `n < σ a` and `n + a < σ n`, which is possible above the
golden ratio. With low noise one value of `a` serves for every `n`, and `σ > 1` is enough. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

variable {P : SparseLPN} {β σ : ℝ}

/-! ## The exponents -/

theorem exists_spare_rows (stretch : 1 < σ) (c : ℕ) : ∃ n : ℕ, (n + c : ℕ) < σ * n := by
  obtain ⟨n, large⟩ := exists_nat_gt (c / (σ - 1))
  rw [div_lt_iff₀ (by linarith)] at large
  exact ⟨n, by push_cast; linarith⟩

theorem above_golden_ratio (golden : Real.goldenRatio < σ) : 1 < σ ∧ σ + 1 < σ ^ 2 :=
  ⟨Real.one_lt_goldenRatio.trans golden, by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]⟩

/-- The last seed can be long enough for the masks, and yet short enough for the votes. -/
theorem golden_exponents (golden : Real.goldenRatio < σ) (a₀ c : ℕ) :
    ∃ a ≥ a₀, ∃ n : ℕ, (n + c : ℕ) < σ * a ∧ (n + (a + c + 1) : ℕ) < σ * n := by
  obtain ⟨stretch, square⟩ := above_golden_ratio golden
  have pos : 0 < σ - 1 := by linarith
  obtain ⟨a, large⟩ := exists_nat_ge (max (a₀ : ℝ) ((c + 2 + (σ - 1) * (c + 1)) / (σ ^ 2 - σ - 1)))
  rw [max_le_iff, Nat.cast_le, div_le_iff₀ (by linarith)] at large
  obtain ⟨n, enough, barely⟩ : ∃ n : ℕ, (a + c + 2) / (σ - 1) ≤ n ∧ n < (a + c + 2) / (σ - 1) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  rw [div_le_iff₀ pos] at enough
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ pos] at barely
  exact ⟨a, large.1, n, lt_of_mul_lt_mul_right (by push_cast; linarith [large.2]) pos.le, by push_cast; linarith⟩

/-- In both cases there are more equations than unknowns, and the noise has a constant bias. -/
theorem stretch_and_bias : P.ConstantNoise ∨ P.LowNoise → 1 < P.σ ∧ ∃ β, P.HasBias β
  | .inl ⟨golden, μ, half, rate⟩ =>
    ⟨(above_golden_ratio golden).1, min 1 (1 - 2 * μ), lt_min one_pos (by linarith), min_le_left _ _,
      rate.mono fun _ le => by linarith [min_le_right 1 (1 - 2 * μ)]⟩
  | .inr ⟨stretch, ε, pos, rate⟩ => ⟨stretch, 1 / 2, by norm_num, by norm_num, by
      filter_upwards [rate, show ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-ε) ≤ 1 / 4 by growth] with N rate small
      linarith⟩

/-! ## Proposition 8.1 -/

/-- `O(r ^ 2 * log T)` voters make all of polynomially many majorities right. -/
theorem exists_enough_voters (pos : 0 < β) (d : ℕ) : ∃ D : ℕ, ∀ {T r Q : ℕ}, 8 ≤ T → 0 < r → D * r ^ 2 * Real.log T ≤ Q →
    8 * ((T ^ d : ℕ) : ℝ) ^ 3 ≤ Real.exp ((β / r * β) ^ 2 * Q / 2) := by
  obtain ⟨D, large⟩ := exists_nat_ge (2 * (d * 3 + 1 : ℕ) / β ^ 4)
  refine ⟨D, fun {T r Q} eight r0 voters => ?_⟩
  have eight : (8 : ℝ) ≤ T := by exact_mod_cast eight
  have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  calc 8 * ((T ^ d : ℕ) : ℝ) ^ 3 ≤ T * ((T ^ d : ℕ) : ℝ) ^ 3 := by gcongr
    _ = Real.exp ((d * 3 + 1 : ℕ) * Real.log T) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; push_cast; ring
    _ = Real.exp ((β / r * β) ^ 2 * (2 * (d * 3 + 1 : ℕ) / β ^ 4 * r ^ 2 * Real.log T) / 2) := congrArg _ (by field_simp)
    _ ≤ Real.exp ((β / r * β) ^ 2 * (D * r ^ 2 * Real.log T) / 2) := by gcongr
    _ ≤ _ := by gcongr

/-- The assumption gives hard planted distributions of polynomial size, with labels of up to `T ^ l` bits. -/
def SparseLPN.GivesLabels (P : SparseLPN) (l : ℕ) : Prop :=
  ∃ c, P.Gives fun T S => ∀ length ≤ T ^ l, ∃ n ≤ T ^ c, HardPlanted n length (T ^ c) S

/-- It does so if there are enough masks for the labels, and enough equations for the votes. -/
theorem gives_labels_of_room (bias : P.HasBias β) (a₀ l : ℕ) :
    ∃ c, ∀ {a n}, P.Stretches β a₀ a (n + c) c → (n + (a + c + 1) : ℕ) < P.σ * n → P.GivesLabels l := by
  obtain ⟨c, circuit⟩ := gives_maskCircuit a₀ l
  refine ⟨c, fun {a n} masks equations => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n + a + c + l + 1 := ⟨_, rfl⟩
  obtain ⟨D, enough⟩ := exists_enough_voters bias.pos d
  refine ⟨d * 40, ((circuit masks D).and (gives_blocks (b := a + c) bias equations)).reduce (d * 40) ?_⟩
  filter_upwards [eventually_ge_atTop 8] with T large S ⟨masks, blocks⟩ length short
  obtain ⟨I, K, _, _, r, hI, hK, r0, voters, masks⟩ := masks length short
  have below {x i j : ℕ} (le : x ≤ T ^ i) (h : i ≤ j := by omega) : x ≤ T ^ j := le.trans (Nat.pow_le_pow_right (by omega) h)
  have slots : Fintype.card (Fin length × K) ≤ T ^ (l + c) := by simpa [pow_add] using Nat.mul_le_mul short hK
  have key_bits : Fintype.card (I × Fin (T ^ n)) ≤ T ^ (c + n) := by simpa [pow_add] using Nat.mul_le_mul_right (T ^ n) hI
  refine ⟨_, below key_bits, ?_⟩
  rw [pow_mul] at masks blocks ⊢
  exact hardPlanted_of_masks
    ⟨below (i := 1) (by rw [pow_one]; omega), below hI, below hK, below le_rfl, below le_rfl, below slots⟩
    (below short) bias.pos bias.le_one r0 (enough large r0 voters) masks blocks

/-- **Proposition 8.1,** at a scale. -/
theorem gives_labels (cases : P.ConstantNoise ∨ P.LowNoise) (l : ℕ) : P.GivesLabels l := by
  obtain ⟨stretch, β, bias⟩ := stretch_and_bias cases
  obtain ⟨a₀, start⟩ := exists_spare_rows stretch 2
  obtain ⟨c, labels⟩ := gives_labels_of_room bias a₀ l
  rcases cases with constant | low
  · obtain ⟨a, long, n, masks, votes⟩ := golden_exponents constant.1 a₀ c
    exact labels (stretches_once bias start long masks c) votes
  · obtain ⟨a, masks⟩ := stretches_repeatedly low bias start c
    obtain ⟨n, votes⟩ := exists_spare_rows stretch (a + c + 1)
    exact labels (masks (n + c)) votes

end WorstCaseLpn
