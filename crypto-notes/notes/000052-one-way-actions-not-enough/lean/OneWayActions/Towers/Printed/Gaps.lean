import OneWayActions.Towers.Printed.Definition

/-!
# The gaps between the levels

The numbers `gⱼ = ⌈(c 2ʲ + 6) / log Q⌉` of Section 7.1, by which the dimensions of successive levels differ.
-/

noncomputable section
namespace OneWayActions.Printed

/-- The least `g` with `Q ^ g ≥ 2 ^ (c 2ʲ + 6)`. -/
def gap (c Q j : ℕ) : ℕ := Nat.clog Q (2 ^ (c * 2 ^ j + 6))

variable {c Q j : ℕ}

theorem errorAt_pos : 0 < errorAt c j := by unfold errorAt; positivity

theorem errorAt_le_one : errorAt c j ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)

theorem errorAt_anti {j' : ℕ} (le : j ≤ j') : errorAt c j' ≤ errorAt c j :=
  one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left c (Nat.pow_le_pow_right two_pos le)))

/-- The inequality `64 Q ^ (-gⱼ) ≤ λⱼ`, for any exponent that is at least `gⱼ`. -/
theorem div_pow_le_errorAt (two : 2 ≤ Q) {g : ℕ} (le : gap c Q j ≤ g) : 64 / (Q : ℝ) ^ g ≤ errorAt c j := by
  have power : 2 ^ (c * 2 ^ j + 6) ≤ Q ^ g := (Nat.le_pow_clog two _).trans (Nat.pow_le_pow_right (by omega) le)
  have pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  rw [errorAt, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [pow_add, mul_comm] at power
  exact_mod_cast power

/-- A space of dimension `gⱼ + 2` has at least `Q² / λⱼ` elements. -/
theorem sq_div_errorAt_le (two : 2 ≤ Q) {r : ℕ} (le : gap c Q j + 2 ≤ r) : (Q : ℝ) ^ 2 / errorAt c j ≤ Q ^ r := by
  have pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  obtain ⟨g, rfl⟩ : ∃ g, r = g + 2 := ⟨r - 2, by omega⟩
  have small := div_pow_le_errorAt (c := c) (j := j) two (g := g) (by omega)
  rw [div_le_iff₀ (by positivity)] at small
  rw [div_le_iff₀ errorAt_pos, pow_add, mul_right_comm]
  exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- So it has at least `64 / θ²` elements, for every share `θ` that (Short list) covers. -/
theorem div_sq_le_of_share (large : 100 ≤ c) {θ B : ℝ} (share : 1 / 2 ^ (2 ^ j + 1) ≤ θ) (le : 1 / errorAt c j ≤ B) :
    64 / θ ^ 2 ≤ B := by
  have exponent : 6 + (2 ^ j + 1) * 2 ≤ c * 2 ^ j := by
    have := Nat.mul_le_mul_right (2 ^ j) large
    have := Nat.one_le_two_pow (n := j)
    omega
  calc 64 / θ ^ 2 ≤ 64 / (1 / 2 ^ (2 ^ j + 1)) ^ 2 := by gcongr
    _ = 2 ^ (6 + (2 ^ j + 1) * 2) := by rw [pow_add 2 6, pow_mul]; field_simp; norm_num
    _ ≤ 2 ^ (c * 2 ^ j) := pow_le_pow_right₀ one_le_two exponent
    _ ≤ B := by rwa [errorAt, one_div_one_div] at le

/-- The gaps add up to `O(c 2ᴶ / log Q + J)`, which is the bound with the constant `c₃` in Section 7.1. -/
theorem pow_sum_gap_le (two : 2 ≤ Q) (J : ℕ) :
    Q ^ (2 + gap c Q J + ∑ j ∈ Finset.Icc 1 J, gap c Q j) ≤ Q ^ (J + 3) * 2 ^ (3 * c * 2 ^ J + 6 * (J + 1)) := by
  have each (j : ℕ) : Q ^ gap c Q j ≤ Q * 2 ^ (c * 2 ^ j + 6) := by
    have := Nat.pow_pred_clog_lt_self two (x := 2 ^ (c * 2 ^ j + 6)) (Nat.one_lt_two_pow (by omega))
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_pred_le le_rfl)).trans
      ((pow_succ' _ _).trans_le (Nat.mul_le_mul_left Q this.le))
  have sum (J : ℕ) : Q ^ (∑ j ∈ Finset.Icc 1 J, gap c Q j) ≤ Q ^ J * 2 ^ (2 * c * 2 ^ J + 6 * J) := by
    induction J with
    | zero => simpa using Nat.one_le_two_pow
    | succ J ih =>
      rw [Finset.sum_Icc_succ_top (by omega), pow_add]
      exact (Nat.mul_le_mul ih (each _)).trans_eq (by ring)
  rw [pow_add, pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (each J)) (sum J)).trans_eq (by ring)

variable {D D' : Type} {μ : Law D} {μ' : Law D'} {given given' : D' → Law D} {ε ε' : ℝ}

theorem CorrelationLe.mono (h : CorrelationLe μ μ' given ε) (le : ε ≤ ε') : CorrelationLe μ μ' given ε' := fun f zero =>
  (h f zero).trans (mul_le_mul_of_nonneg_right le (μ.ex_nonneg _ fun _ => sq_nonneg _))

theorem CorrelationLe.congr (h : CorrelationLe μ μ' given ε) (same : ∀ ω' ∈ μ'.support, given' ω' = given ω') :
    CorrelationLe μ μ' given' ε := fun f zero =>
  (μ'.ex_congr_support fun ω' mem => by rw [same ω' mem]).trans_le (h f zero)

end OneWayActions.Printed
