import RamLinearTime.Background.LogStar

/-! # The orders of growth `t / log* t` and `o(n √(log* n))` -/

namespace RamLinearTime

open Asymptotics Filter

theorem succ_sq_le_two_pow (l : ℕ) : (l + 1) ^ 2 ≤ 4 * 2 ^ l := by
  induction l with
  | zero => decide
  | succ l ih => have := l.lt_two_pow_self; rw [pow_succ 2]; nlinarith

theorem logStar_sq_le {t : ℕ} (pos : 0 < t) : logStar t ^ 2 ≤ 4 * t :=
  (Nat.pow_le_pow_left (logStar_le_log2 t) 2).trans ((succ_sq_le_two_pow _).trans (Nat.mul_le_mul_left 4 (Nat.log2_self_le pos.ne')))

/-- `log n = O(t / log* t)` if `n ≤ t`. -/
theorem log2_le_of_le_mul_logStar {n t m : ℕ} (two : 2 ≤ n) (le : n ≤ t) (h : t ≤ m * logStar t) : n.log2 + 1 ≤ 4 * m := by
  have star := logStar_sq_le (t := t) (by omega)
  have bits := (succ_sq_le_two_pow n.log2).trans (Nat.mul_le_mul_left 4 ((Nat.log2_self_le (by omega)).trans le))
  exact Nat.le_of_mul_le_mul_right (by linarith [two_mul_le_add_sq (n.log2 + 1) (logStar t)]) (logStar_pos (two.trans le))

/-! ## The length of a certificate -/

noncomputable def certificateLength (C t : ℕ) : ℕ := ⌈(C * t / logStar t : ℝ)⌉₊

section
variable {C t m : ℕ}

theorem certificateLength_le_iff (two : 2 ≤ t) : certificateLength C t ≤ m ↔ C * t ≤ m * logStar t := by
  rw [certificateLength, Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 (logStar_pos two))]
  norm_cast

theorem certificateLength_le (two : 2 ≤ t) : certificateLength C t ≤ C * t :=
  (certificateLength_le_iff two).2 (Nat.le_mul_of_pos_right _ (logStar_pos two))

theorem certificateLength_eq : certificateLength C t = (C * t + logStar t - 1) / logStar t := by
  rcases (logStar t).eq_zero_or_pos with zero | pos
  · simp [certificateLength, zero]
  refine eq_of_forall_ge_iff fun m => ?_
  rw [certificateLength_le_iff (logStar_pos_iff.1 pos), Nat.div_le_iff_le_mul pos]
  omega

theorem certificateLength_mul_le : certificateLength C t * logStar t ≤ C * t + t := by
  rw [certificateLength_eq]
  exact (Nat.div_mul_le_self ..).trans (by have := logStar_le_self t; omega)

end

/-! ## Functions that are `o(n √(log* n))` -/

/-- `F(n) = o(n √(log* n))` -/
def Small (F : ℕ → ℕ) : Prop := (fun n => (F n : ℝ)) =o[atTop] fun n : ℕ => n * √(logStar n)

variable {F G : ℕ → ℕ}

/-- The same in whole numbers. -/
theorem small_iff : Small F ↔ ∀ C : ℕ, ∀ᶠ n in atTop, C * F n ≤ n * (logStar n).sqrt := by
  simp only [Small, isLittleO_iff_nat_mul_le, norm_mul, Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨fun h C => ?_, fun h C => (h C).mono fun n le => ?_⟩
  · filter_upwards [h (2 * C), eventually_le_logStar 1] with n le one
    have root : √(logStar n : ℝ) ≤ 2 * (logStar n).sqrt := by
      linarith [Real.real_sqrt_le_nat_sqrt_succ (a := logStar n), (Nat.one_le_cast (α := ℝ)).2 (Nat.sqrt_pos.2 one)]
    rify at le ⊢
    linarith [mul_le_mul_of_nonneg_left root n.cast_nonneg]
  · grw [← Real.nat_sqrt_le_real_sqrt]
    exact mod_cast le

theorem small_id : Small fun n => n :=
  small_iff.2 fun C => (eventually_le_logStar (C * C)).mono fun n le => mul_comm n C ▸ Nat.mul_le_mul_left n (Nat.le_sqrt.2 le)

theorem Small.add (hF : Small F) (hG : Small G) : Small fun n => F n + G n := by simpa [Small] using IsLittleO.add hF hG

theorem Small.const_mul (h : Small F) (K : ℕ) : Small fun n => K * F n := by simpa [Small] using IsLittleO.const_mul_left h K

/-- A polynomial hardly changes `log*`. -/
theorem eventually_sqrt_logStar_le (k : ℕ) : ∀ᶠ n in atTop, ∀ m ≤ (n + 2) ^ k, (logStar m).sqrt ≤ 2 * (logStar n).sqrt := by
  filter_upwards [eventually_ge_atTop (8 * k + 2)] with n large m le
  have once : logStar m ≤ logStar ((n + 1) * k) + 1 :=
    logStar_le_succ (le.trans (pow_mul 2 (n + 1) k ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self k))
  have twice : logStar ((n + 1) * k) ≤ logStar n + 1 := logStar_le_succ (by nlinarith [succ_sq_le_two_pow n])
  have := Nat.sqrt_pos.2 (logStar_pos (show 2 ≤ n by omega))
  exact Nat.le_of_lt_succ (Nat.sqrt_lt.2 (by simp only [Nat.succ_eq_add_one]; nlinarith [Nat.sqrt_le_add (logStar n)]))

/-- The bound on `F(m)`, for all `m` up to a polynomial in `n` at once. -/
theorem Small.uniform (h : Small F) (k C : ℕ) : ∃ B, ∀ n m, m ≤ (n + 2) ^ k → C * F m ≤ m * (logStar n).sqrt + B := by
  obtain ⟨m₀, small⟩ := eventually_atTop.1 (small_iff.1 h (2 * C))
  obtain ⟨n₀, slow⟩ := eventually_atTop.1 (eventually_sqrt_logStar_le k)
  refine ⟨C * (Finset.range (m₀ + (n₀ + 2) ^ k + 1)).sup F, fun n m le => ?_⟩
  by_cases large : m₀ ≤ m ∧ n₀ ≤ n
  · nlinarith [small m large.1, Nat.mul_le_mul_left m (slow n large.2 m le)]
  · have : n < n₀ → (n + 2) ^ k ≤ (n₀ + 2) ^ k := fun _ => Nat.pow_le_pow_left (by omega) k
    exact (Nat.mul_le_mul_left C (Finset.le_sup (Finset.mem_range.2 (by omega)))).trans (Nat.le_add_left ..)

/-- A linear-time reduction keeps a running time small. -/
theorem Small.stretch (h : Small F) (K : ℕ) : ∃ G, Small G ∧ ∀ n, n ≤ G n ∧ ∀ m ≤ K * (n + 1), F m ≤ G n := by
  choose worst mem most using fun n => (Finset.range (K * (n + 1) + 1)).exists_max_image F ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at mem most
  refine ⟨fun n => n + F (worst n), small_id.add (small_iff.2 fun C => ?_),
    fun n => ⟨Nat.le_add_right .., fun m le => (most n m le).trans (Nat.le_add_left ..)⟩⟩
  obtain ⟨B, bound⟩ := h.uniform (K + 1) ((2 * K + 1) * C)
  filter_upwards [eventually_ge_atTop (B + 1), eventually_le_logStar 1] with n large star
  have short : worst n ≤ K * (2 * n) := (mem n).trans (Nat.mul_le_mul_left K (by omega))
  replace bound := bound n (worst n) ((mem n).trans (Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (by omega)))
  refine Nat.le_of_mul_le_mul_left (c := 2 * K + 1) ?_ (by omega)
  linarith [Nat.mul_le_mul_right (logStar n).sqrt short, Nat.le_mul_of_pos_right n (Nat.sqrt_pos.2 star)]

end RamLinearTime
