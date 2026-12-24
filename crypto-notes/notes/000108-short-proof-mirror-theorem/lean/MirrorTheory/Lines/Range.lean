import MirrorTheory.Lines.Counterexamples
import MirrorTheory.Lines.Threshold
import MirrorTheory.Systems.MirrorTheorem
import MirrorTheory.Systems.UnionBound
/-!
# The range of the mirror theorem (Theorem 1.3 and Remark 5.4)

The mirror theorem and the union bounds show that the threshold is not too low. Lines that are as long as they may be show that it
is not too high.
-/
noncomputable section
open Finset Real

namespace MirrorTheory
variable {n p t : ℕ} {c ξ : ℝ}

/-! ## Below the threshold -/

theorem boundHolds_of_le (hc : c ≤ 1) (hξ : 0 < ξ) (hp : p ≤ max (2 ^ n / ξ ^ 2) √(2 ^ n) / 8) : BoundHolds c n ξ p := by
  intro e S acyclic nonDegenerate small
  refine (mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hc).trans ?_
  have N_eq : Fintype.card (BitStrings n) = 2 ^ n := by simp
  obtain h | h := le_max_iff.1 ((le_div_iff₀ (by norm_num)).1 hp)
  · refine usual_form _ p e S acyclic nonDegenerate (.inl ?_)
    have := calc (8 * S.maxSize ^ 2 * p : ℝ) ≤ 8 * ξ ^ 2 * p := by gcongr
      _ ≤ 2 ^ n := by linarith [(le_div_iff₀ (pow_pos hξ 2)).1 h]
    rw [N_eq]; exact_mod_cast this
  · refine birthday_range _ p e S acyclic nonDegenerate ?_
    have := calc (p : ℝ) ^ 2 ≤ √(2 ^ n) ^ 2 := by gcongr; linarith [p.cast_nonneg (α := ℝ)]
      _ = 2 ^ n := sq_sqrt (by positivity)
    rw [N_eq]; exact_mod_cast this

theorem boundHolds_of_cube_le (hp : ξ * p ^ 3 ≤ (1 - c) * (2 ^ n) ^ 2) : BoundHolds c n ξ p := by
  intro e S acyclic nonDegenerate small
  refine (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))).trans
    (S.union_bound acyclic nonDegenerate)
  rw [show (Fintype.card (BitStrings n) : ℝ) = 2 ^ n by simp, le_sub_comm, div_le_iff₀ (by positivity)]
  exact le_trans (by gcongr) hp

/-! ## Above the threshold -/

/-- The longest lines that the bound `ξ` and Theorem 5.3 allow. -/
theorem exists_length (hn : 18 ≤ n) (hξ : 64 ≤ ξ) :
    ∃ t : ℕ, 6 ≤ t ∧ 2 ^ t ≤ ξ ∧ 8 * 2 ^ t ≤ √(2 ^ n) ∧ (ξ ≤ 2 * 2 ^ t ∨ √(2 ^ n) ≤ 16 * 2 ^ t) := by
  have : (512 : ℝ) ≤ √(2 ^ n) := le_sqrt_of_sq_le (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hn))
  have large : 64 ≤ min ξ (√(2 ^ n) / 8) := le_min hξ (by linarith)
  obtain ⟨t, lower, upper⟩ := exists_nat_pow_near (le_trans (by norm_num) large) one_lt_two
  have : 6 < t + 1 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (by linarith)
  rw [le_min_iff] at lower
  rw [min_lt_iff, pow_succ] at upper
  exact ⟨t, by omega, lower.1, by linarith, upper.imp (fun _ => by linarith) fun _ => by linarith⟩

/-- For such a length `ℓ`, the range of Theorem 5.3 is not empty and begins early enough. -/
theorem start_le {N ℓ : ℝ} (hN : 0 ≤ N) (long : 64 ≤ ℓ) (allowed : ℓ ≤ ξ) (fits : 8 * ℓ ≤ √N)
    (longest : ξ ≤ 2 * ℓ ∨ √N ≤ 16 * ℓ) :
    max (20 * N / ℓ ^ 2) (4 * √N) ≤ N / (2 * ℓ) ∧ max (20 * N / ℓ ^ 2) (4 * √N) ≤ 80 * max (N / ξ ^ 2) √N := by
  have ℓ_pos : 0 < ℓ := by linarith
  have ξ_pos : 0 < ξ := by linarith
  have root := mul_self_sqrt hN
  refine ⟨max_le ?_ ?_, max_le ?_ (by linarith [le_max_right (N / ξ ^ 2) √N])⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left long (mul_nonneg hN ℓ_pos.le), mul_nonneg hN ℓ_pos.le]
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left fits (sqrt_nonneg N)]
  · obtain h | h := longest
    · calc 20 * N / ℓ ^ 2 = 80 * (N / (2 * ℓ) ^ 2) := by field_simp; ring
        _ ≤ 80 * (N / ξ ^ 2) := by gcongr
        _ ≤ _ := by linarith [le_max_left (N / ξ ^ 2) √N]
    · calc 20 * N / ℓ ^ 2 ≤ 5120 := (div_le_iff₀ (by positivity)).2 (by linarith [mul_self_le_mul_self (sqrt_nonneg N) h])
        _ ≤ _ := by linarith [le_max_right (N / ξ ^ 2) √N]

/-- Apply Theorem 5.3 to the first multiple of the length that is at least `x`. -/
theorem exists_threshold_le {x : ℝ} (long : 6 ≤ t) (allowed : 2 ^ t ≤ ξ) (fits : 8 * 2 ^ t ≤ √(2 ^ n))
    (lower : max (20 * 2 ^ n / (2 ^ t) ^ 2) (4 * √(2 ^ n)) ≤ x) (upper : x ≤ 2 ^ n / (2 * 2 ^ t))
    (loss : exp (-(2 ^ t * x ^ 3 / (50 * (2 ^ n) ^ 2))) < c) : ∃ p₀ : ℕ, p₀ ≤ x + 2 ^ t ∧ IsThreshold c n ξ p₀ := by
  have ℓ_pos : (0 : ℝ) < 2 ^ t := by positivity
  have x_nonneg : 0 ≤ x := le_trans (by positivity) (le_of_max_le_right lower)
  obtain ⟨r, hr⟩ : ∃ r, n = r + (2 * t + 1) := Nat.exists_eq_add_of_le' <| (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 <| by
    rw [pow_succ, pow_mul']
    linarith [(le_sqrt' (by positivity)).1 fits, sq_nonneg ((2 : ℝ) ^ t)]
  have last : (2 : ℝ) ^ n / (2 * 2 ^ t) = (2 ^ r : ℕ) * 2 ^ t := by rw [div_eq_iff (by positivity), hr]; push_cast; ring
  obtain ⟨p, multiple, x_le, near, p_le⟩ : ∃ p : ℕ, 2 ^ t ∣ p ∧ x ≤ p ∧ p ≤ x + 2 ^ t ∧ (p : ℝ) ≤ 2 ^ n / (2 * 2 ^ t) := by
    refine ⟨⌈x / 2 ^ t⌉₊ * 2 ^ t, dvd_mul_left _ _, ?_, ?_, ?_⟩ <;> push_cast
    · exact (div_le_iff₀ ℓ_pos).1 (Nat.le_ceil _)
    · rw [← le_div_iff₀ ℓ_pos, add_div, div_self ℓ_pos.ne']
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · rw [last] at upper ⊢
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.ceil_le.2 ((div_le_iff₀ ℓ_pos).2 upper))) ℓ_pos.le
  have one_le : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ one_le_two
  have room : p ≤ 2 ^ n := by exact_mod_cast p_le.trans (div_le_self (by positivity) (by linarith))
  obtain ⟨e, S, acyclic, nonDegenerate, sizes, few⟩ := counterexamples n t p long multiple (lower.trans x_le) p_le
  have largest : S.maxSize ≤ 2 ^ t := Finset.sup_le fun A hA => (sizes A hA).le
  have fails : ¬BoundHolds c n ξ p := fun holds =>
    (holds e S acyclic nonDegenerate (le_trans (by exact_mod_cast largest) allowed)).not_gt
      (few.trans_lt (mul_lt_mul_of_pos_right (lt_of_le_of_lt (by gcongr) loss) (average_pos S room)))
  obtain ⟨p₀, le, threshold⟩ := exists_threshold (by omega) (one_le.trans allowed) room fails
  exact ⟨p₀, (Nat.cast_le.2 le).trans near, threshold⟩

/-! ## The two thresholds -/

/-- **Theorem 1.3.** -/
theorem range_theorem : Range := by
  intro n ξ hn hξ _ M
  obtain ⟨t, long, allowed, fits, longest⟩ := exists_length hn hξ
  obtain ⟨nonempty, early⟩ :=
    start_le (by positivity) (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two long)) allowed fits longest
  have start_pos : 0 < max (20 * 2 ^ n / (2 ^ t) ^ 2) (4 * √(2 ^ n)) := lt_max_of_lt_left (by positivity)
  obtain ⟨p₀, upper, threshold⟩ :=
    exists_threshold_le long allowed fits le_rfl nonempty (exp_lt_one_iff.2 (neg_neg_of_pos (by positivity)))
  refine ⟨p₀, lt_of_not_ge fun h => threshold.not_boundHolds (boundHolds_of_le le_rfl (by linarith) h), ?_, threshold⟩
  have : √(2 ^ n) ≤ M := le_max_right _ _
  have early : _ ≤ 80 * M := early
  linarith [sqrt_nonneg (2 ^ n)]

/-- **Remark 5.4.** The loss reaches one percent when `ξ p³` is about `N²`. -/
theorem approximate_range : ApproximateRange := by
  intro n ξ hn hξ _ N M
  have N_pos : 0 < N := pow_pos two_pos n
  have ξ_pos : 0 < ξ := by linarith
  have cube {a : ℝ} (ha : 0 < a) : ((N ^ 2 / a) ^ (1 / 3 : ℝ)) ^ 3 = N ^ 2 / a := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have exact_le : max (N / ξ ^ 2) √N ≤ M := le_max_left _ _
  have sqrt_le : √N ≤ M := (le_max_right _ _).trans exact_le
  obtain ⟨t, long, allowed, (fits : _ ≤ √N), (longest : _ ∨ √N ≤ _)⟩ := exists_length hn hξ
  obtain ⟨nonempty, early⟩ := start_le N_pos.le (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two long)) allowed fits longest
  have ℓ_pos : (0 : ℝ) < 2 ^ t := by positivity
  have root_le {y : ℝ} (hy : 0 ≤ y) (h : N ^ 2 / 2 ^ t ≤ y ^ 3) : (N ^ 2 / 2 ^ t) ^ (1 / 3 : ℝ) ≤ y :=
    le_of_pow_le_pow_left₀ three_ne_zero hy ((cube ℓ_pos).trans_le h)
  have in_range : (N ^ 2 / 2 ^ t) ^ (1 / 3 : ℝ) ≤ N / (2 * 2 ^ t) := root_le (by positivity) <| calc
    N ^ 2 / 2 ^ t = N ^ 2 / (2 * 2 ^ t) ^ 3 * (8 * (2 ^ t) ^ 2) := by field_simp; ring
    _ ≤ N ^ 2 / (2 * 2 ^ t) ^ 3 * N := by gcongr; linarith [(le_sqrt' (by positivity)).1 fits]
    _ = _ := by field_simp
  have soon : (N ^ 2 / 2 ^ t) ^ (1 / 3 : ℝ) ≤ 80 * M := by
    have M_nonneg := (sqrt_nonneg N).trans sqrt_le
    refine root_le (by positivity) (le_trans ?_ (show 16 * M ^ 3 ≤ _ by linarith [pow_nonneg M_nonneg 3]))
    rw [show N ^ 2 / 2 ^ t = 16 * (N ^ 2 / (16 * 2 ^ t)) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    obtain h | h := longest
    · calc N ^ 2 / (16 * 2 ^ t) ≤ N ^ 2 / ξ := by gcongr; linarith
        _ ≤ M ^ 3 := (cube ξ_pos).ge.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 3)
    · calc N ^ 2 / (16 * 2 ^ t) ≤ (√N ^ 2) ^ 2 / √N := by rw [sq_sqrt N_pos.le]; gcongr
        _ = √N ^ 3 := by field_simp
        _ ≤ M ^ 3 := by gcongr
  obtain ⟨p₀, upper, threshold⟩ := exists_threshold_le (c := 99 / 100) long allowed fits (le_max_left _ _)
    (max_le nonempty in_range) <| calc
      _ ≤ exp (-(2 ^ t * ((N ^ 2 / 2 ^ t) ^ (1 / 3 : ℝ)) ^ 3 / (50 * N ^ 2))) := by gcongr; exact le_max_right _ _
      _ = exp (-(1 / 50)) := by rw [cube ℓ_pos]; congr 2; field_simp
      _ < 99 / 100 := by numerical
  have early : _ ≤ 80 * M := max_le (early.trans (by linarith)) soon
  refine ⟨p₀, lt_of_not_ge fun h => threshold.not_boundHolds ?_, by linarith, threshold⟩
  obtain h | h := le_max_iff.1 ((le_div_iff₀ (by norm_num)).1 h)
  · exact boundHolds_of_le (by norm_num) ξ_pos (by linarith [p₀.cast_nonneg (α := ℝ)])
  · have := pow_le_pow_left₀ (by positivity) h 3
    rw [cube ξ_pos, le_div_iff₀ ξ_pos] at this
    exact boundHolds_of_cube_le (by linarith [sq_nonneg N])

end MirrorTheory
