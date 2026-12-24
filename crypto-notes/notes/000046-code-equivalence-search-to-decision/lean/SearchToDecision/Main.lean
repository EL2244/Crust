import SearchToDecision.Statements
import SearchToDecision.LongReduction
import SearchToDecision.Solvers.Distinguisher

/-!
# The main theorems, over a fixed field

They are special cases of `long_reduction`. The theorems about the short reduction are in the folder `Short`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

/-- At a rate strictly between 0 and 1, the dimension and the redundancy are constant fractions of the length. -/
theorem exists_rate_bound {R : ℝ} (pos : 0 < R) (lt : R < 1) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, n ≤ A * ⌊R * n⌋₊ ∧ A * ⌊R * n⌋₊ + n ≤ A * n := by
  obtain ⟨A, hA⟩ := exists_nat_ge (max (2 / R) (1 / (1 - R)))
  rw [max_le_iff, div_le_iff₀ pos, div_le_iff₀ (sub_pos.2 lt)] at hA
  refine ⟨A, (eventually_ge_atTop A).mono fun n long => ?_⟩
  rify at long ⊢
  constructor
  · grw [← Nat.sub_one_lt_floor]
    nlinarith only [hA.1, long, n.cast_nonneg (α := ℝ)]
  · grw [Nat.floor_le (by positivity)]
    nlinarith only [hA.2, n.cast_nonneg (α := ℝ)]

/-- **Theorem 1.2, for any distinguisher as an oracle.** Add rows and columns in the ratio 1 : 2. -/
theorem polynomial_loss_is_black_box : PolynomialLossIsBlackBox := by
  intro F _ _ _ _ hq R pos lt
  obtain ⟨A, rate⟩ := exists_rate_bound pos lt
  obtain ⟨c, y₀, reduction⟩ := long_reduction F (by omega) A
  refine ⟨c, y₀, eventually_atTop.1 ?_⟩
  filter_upwards [rate, reduction, eventually_gt_atTop (A * (64 * A))] with n rate reduction long r ε ε_pos _ r_le
  have k_gt := Nat.lt_of_mul_lt_mul_left (long.trans_le rate.1)
  have few : 4 * (r + r) ≤ ⌊R * n⌋₊ := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by nlinarith only [rate.1, k_gt, r_le])
  have guesses : (card F * (2 * n) : ℝ) ^ (r + r) ≤ (card F * n) ^ (3 * r) :=
    calc (card F * (2 * n) : ℝ) ^ (r + r) = ((card F * n) ^ 2 * 4) ^ r := by rw [← two_mul, pow_mul]; congr 1; ring
      _ ≤ ((card F * n) ^ 2 * (card F * n)) ^ r := by gcongr; norm_cast; nlinarith only [hq, long.pos]
      _ = (card F * n) ^ (3 * r) := by rw [← pow_succ, pow_mul]
  have balanced := reduction _ rate.1 rate.2 ε r r r ε_pos le_rfl le_rfl few
  rw [show n + 2 * y₀ + r + r = n + 2 * (y₀ + r) by ring, add_assoc] at balanced
  exact balanced.mono (by grw [guesses]) le_rfl

/-- **Theorem 1.2.** Replace each call of the distinguisher by its circuit. -/
theorem polynomial_loss : PolynomialLoss := by
  intro F _ _ _ _ hq R pos lt
  obtain ⟨c, y₀, n₀, reduction⟩ := polynomial_loss_is_black_box F hq R pos lt
  refine ⟨c, y₀, n₀ + 1, fun n long S r ε ε_pos r_pos r_le test => ?_⟩
  refine ((reduction n (by omega) r ε ε_pos r_pos r_le).solvable test (by positivity) S.cast_nonneg).mono ?_ le_rfl
  rw [mul_comm, mul_assoc]
  gcongr
  exact Nat.one_le_cast.2 (by omega)

/-- To keep the rate `R` while the length grows by a constant `z`, add `y₀ + v` rows and `2 y₀ + u + v` columns. If `z` is large
enough, then `u` and `v` are at least `r`. -/
theorem exists_same_rate {R : ℝ} (pos : 0 < R) (lt : R < 1) (y₀ r : ℕ) :
    ∃ z : ℕ, ∀ n : ℕ, ∃ u ≥ r, ∃ v ≥ r, n + 2 * y₀ + u + v = n + z ∧ ⌊R * n⌋₊ + y₀ + v = ⌊R * (n + z)⌋₊ := by
  obtain ⟨z, hz⟩ := exists_nat_ge (max ((y₀ + r) / R) ((y₀ + r) / (1 - R)))
  rw [max_le_iff, div_le_iff₀ pos, div_le_iff₀ (sub_pos.2 lt)] at hz
  refine ⟨z, fun n => ?_⟩
  -- Both the dimension and the redundancy grow by at least `y₀ + r`.
  have rows : ⌊R * n⌋₊ + y₀ + r ≤ ⌊R * (n + z)⌋₊ :=
    Nat.le_floor (by push_cast; linarith [hz.1, Nat.floor_le (by positivity : 0 ≤ R * n)])
  have checks : ⌊R * (n + z)⌋₊ + y₀ + r < ⌊R * n⌋₊ + 1 + z := by
    rify
    linarith [hz.2, Nat.lt_floor_add_one (R * n), Nat.floor_le (by positivity : 0 ≤ R * (n + z))]
  exact ⟨⌊R * n⌋₊ + z - y₀ - ⌊R * (n + z)⌋₊, by omega, ⌊R * (n + z)⌋₊ - ⌊R * n⌋₊ - y₀, by omega⟩

/-- **The theorem of the title.** Add rows and columns in the proportion that keeps the rate. -/
theorem recognizing_is_as_hard_as_finding : RecognizingIsAsHardAsFinding := by
  intro F _ _ _ _ hq R p pos lt p_lt
  obtain ⟨A, rate⟩ := exists_rate_bound pos lt
  obtain ⟨c, y₀, reduction⟩ := long_reduction F (by omega) A
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (200 / (1 - p)) (Nat.one_lt_cast.2 (Fintype.one_lt_card (α := F)))
  have chance : p ≤ 1 - 200 / (card F : ℝ) ^ r := le_sub_comm.1 ((div_le_comm₀ (sub_pos.2 p_lt) (by positivity)).1 hr.le)
  obtain ⟨z, sameRate⟩ := exists_same_rate pos lt y₀ r
  refine ⟨z, fun d => ⟨(d + 1) * c + 2 * z + (d + 1), ?_⟩⟩
  filter_upwards [rate, reduction, eventually_gt_atTop (A * (4 * z)), eventually_ge_atTop (2 * card F)]
    with n rate reduction long longer test
  have k_gt := Nat.lt_of_mul_lt_mul_left (long.trans_le rate.1)
  have one_le : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
  obtain ⟨u, r_le_u, v, r_le_v, length, dimension⟩ := sameRate n
  have blackBox := reduction _ rate.1 rate.2 (1 / n ^ d) u v r (by positivity) r_le_u r_le_v (by omega)
  rw [dimension, length] at blackBox
  refine (blackBox.solvable test (by positivity) (by positivity)).mono ?_ chance
  -- Every factor of the size is a power of `n`.
  have column : (card F * (2 * n) : ℝ) ≤ n ^ 2 := by norm_cast; nlinarith only [longer]
  have call : (n ^ d + 1 : ℝ) ≤ n ^ (d + 1) := mod_cast Nat.pow_lt_pow_right (by omega : 1 < n) d.lt_succ_self
  rw [div_div_eq_mul_div, div_one, ← pow_succ']
  grw [column, call, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  gcongr
  omega

/-- **Corollary 1.3.** A distinguisher gives a strong solver, a strong solver is a weak one, and a weak solver is a
distinguisher. -/
theorem same_assumption : SameAssumption := by
  intro F _ _ _ _ hq R p pos lt p_pos p_lt
  have decision (hard : SearchIsHard F R p) : DecisionIsHard F R := fun d => by
    obtain ⟨z, reduction⟩ := recognizing_is_as_hard_as_finding F hq R p pos lt p_lt
    obtain ⟨c, reduction⟩ := reduction d
    filter_upwards [reduction, (tendsto_add_atTop_nat z).eventually (hard c)] with n reduction hard test
    rw [Nat.cast_add] at hard
    exact hard ((reduction test).mono (by gcongr; simp) le_rfl)
  have strong : DecisionIsHard F R → SearchIsStronglyHard F R := stronglyHard_of_decisionHard pos lt
  have search (hard : SearchIsStronglyHard F R) : SearchIsHard F R p := fun d => by
    filter_upwards [hard (d + 1), eventually_gt_atTop ⌈1 / p⌉₊] with n hard long solver
    have one_le : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
    refine hard (solver.mono (pow_le_pow_right₀ one_le d.le_succ) ((div_le_comm₀ p_pos (by positivity)).1 ?_))
    exact (Nat.ceil_le.1 long.le).trans (le_self_pow₀ one_le d.succ_ne_zero)
  exact ⟨⟨decision, search ∘ strong⟩, ⟨decision ∘ search, strong⟩⟩

end SearchToDecision
