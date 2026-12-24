import RandomWiring.Asymptotics
import RandomWiring.Obstruction.LargeBlocks

/-! # The arithmetic behind the theorems on the network -/

namespace RandomWiring
open Complexity Cryptography Filter

theorem eventually_pow_le_quasiPoly (c : ℕ) : ∀ᶠ t : ℕ in atTop, 0 < t ^ c ∧ t ^ c ≤ quasiPoly 2 t :=
  ((eventually_gt_atTop 0).mono fun _ => Nat.pow_pos).and (by unfold quasiPoly; growth)

/-- `8 log n` rounds, rounded up, are between `2 D` and `9 log n`. -/
theorem eventually_enough_rounds (F : Type) [Words F] {a : ℕ} (three_le : 3 ≤ a) : ∀ᶠ h in atTop,
    2 * diffusion a h ≤ ⌈8 * Real.logb 2 (blockLength F a h)⌉₊ ∧
      ⌈8 * Real.logb 2 (blockLength F a h)⌉₊ ≤ 9 * Real.logb 2 (blockLength F a h) := by
  filter_upwards [eventually_diffusion F three_le, (tendsto_diffusion three_le).eventually_ge_atTop 1] with h ⟨_, _⟩ _
  have := Nat.le_ceil (8 * Real.logb 2 (blockLength F a h))
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * Real.logb 2 (blockLength F a h))
  constructor <;> linarith

/-- If `T = log t` and `T' = log t'` are far apart, but not too far, then so are the lengths `y` and `y'` of the hint
problem that the scheme uses for `t` and `t'`. -/
theorem eventually_far_apart (C : ℕ) : ∀ᶠ T : ℝ in atTop, ∀ (T' : ℝ) (y y' : ℕ), T ^ (2 * C) ≤ T' → T' ≤ 2 ^ √T →
    T ^ (2 / 3 : ℝ) ≤ y → y ≤ T → T' ^ (2 / 3 : ℝ) ≤ y' → y' ≤ T' →
    C * Nat.log 2 y ≤ Nat.log 2 y' ∧ C * Nat.log 2 y' ≤ y := by
  filter_upwards [eventually_ge_atTop 1, eventually_mul_rpow_le C one_pos (p := 1 / 2) (q := 2 / 3) (by norm_num)]
    with T one_le root T' y y' far near le_y y_le le_y' y'_le
  rw [one_mul, ← Real.sqrt_eq_rpow] at root
  have one_le' : 1 ≤ T' := (one_le_pow₀ one_le).trans far
  have y_pos : 0 < y := Nat.cast_pos.1 ((Real.rpow_pos_of_pos (by linarith) _).trans_le le_y)
  have y'_pos : (0 : ℝ) < y' := (Real.rpow_pos_of_pos (by linarith) _).trans_le le_y'
  have power : (y : ℝ) ^ C ≤ y' :=
    calc (y : ℝ) ^ C ≤ T ^ C := pow_le_pow_left₀ (Nat.cast_nonneg y) y_le C
      _ ≤ √T' := Real.le_sqrt_of_sq_le (by rwa [← pow_mul'])
      _ ≤ y' := by rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow_of_exponent_le one_le' (by norm_num)).trans le_y'
  have log_le : Nat.log 2 y' ≤ √T :=
    (Real.natLog_two_le_logb y').trans ((Real.logb_le_iff_le_rpow one_lt_two y'_pos).2 (y'_le.trans near))
  refine ⟨Nat.le_log_of_pow_le one_lt_two ?_, ?_⟩
  · rw [pow_mul']
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 y_pos.ne') C).trans (by exact_mod_cast power)
  · exact_mod_cast ((mul_le_mul_of_nonneg_left log_le (Nat.cast_nonneg C)).trans root).trans le_y

/-- The range of security parameters in part (ii) of the general theorem contains arbitrarily large ones. -/
theorem exists_far_apart (C t₀ : ℕ) : ∃ t ≥ t₀, ∃ t' ≥ t₀,
    Real.logb 2 t ^ C ≤ Real.logb 2 (t' : ℕ) ∧ Real.logb 2 (t' : ℕ) ≤ 2 ^ √(Real.logb 2 t) := by
  have room (K : ℕ) : ∀ᶠ m : ℕ in atTop, m ^ K ≤ 2 ^ m := by growth
  obtain ⟨m, room, large⟩ := ((room (2 * C)).and (eventually_ge_atTop t₀)).exists
  have log (k : ℕ) : Real.logb 2 (2 ^ k : ℕ) = k := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow]
  refine ⟨2 ^ m ^ 2, (large.trans (Nat.le_self_pow two_ne_zero m)).trans Nat.lt_two_pow_self.le,
    2 ^ 2 ^ m, (large.trans Nat.lt_two_pow_self.le).trans Nat.lt_two_pow_self.le, ?_⟩
  rw [log, log, Nat.cast_pow, ← pow_mul, Real.sqrt_sq (Nat.cast_nonneg m), Real.rpow_natCast]
  exact ⟨by exact_mod_cast room, by simp⟩

variable {F : Type} [Words F] {a : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F}

/-- The cipher with at least `2 D` rounds, a random constant in each and no key schedule meets the assumption of the
general theorem, at any exponent `s' ≤ s` between 0 and 1. -/
theorem HardAtExponent.someCipherIsHard {r : ℕ → ℕ} {C s s' : ℝ} (hard : HardAtExponent S M r s) (three_le : 3 ≤ a)
    (rounds : ∀ᶠ h in atTop, 2 * diffusion a h ≤ r h ∧ r h ≤ C * Real.logb 2 (blockLength F a h))
    (pos : 0 < s') (lt_one : s' < 1) (le : s' ≤ s) :
    HasPolynomialGaps {h | SomeCipherIsHard S M s' (1 / 4) ⌈C⌉₊ h} := by
  refine ⟨1, ?_⟩
  filter_upwards [hard, rounds, eventually_ge_atTop 1,
    (tendsto_diffusion three_le).eventually (eventually_scales one_pos)]
    with h hard ⟨enough, few⟩ h_pos ⟨one, root, short⟩
  refine ⟨h, ⟨r h, fun _ k => k, .range (r h + 1), 0, unif _, ?_, rfl, fun _ => IsProj.id.hasCirc, fun x mem => ?_, ?_⟩,
    le_rfl, (pow_one h).ge⟩
  · exact few.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Real.logb_two_natCast_nonneg _))
  · have D_pos : 0 < diffusion a h := by linarith
    have := mul_pos pos D_pos
    have := mul_lt_mul_of_pos_right lt_one D_pos
    obtain ⟨nonneg, x_le⟩ : 0 ≤ x ∧ x ≤ r h := by
      simp only [fiveLevels, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
    have level : ⌊x⌋₊ ≤ r h := Nat.floor_le_of_le x_le
    exact ⟨⌊x⌋₊, Finset.mem_range_succ_iff.2 level, level, (Nat.abs_floor_sub_le nonneg).trans one⟩
  · have smaller : subexp s' (blockLength F a h) ≤ subexp s (blockLength F a h) :=
      Nat.floor_mono <| Real.rpow_le_rpow_of_exponent_le one_le_two <|
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h_pos.trans (le_blockLength (F := F) three_le)) le
    exact hard.trans (Law.pr_mono _ fun (W, c) hard A size => (hard A (size.mono smaller)).trans (by norm_num))

end RandomWiring
