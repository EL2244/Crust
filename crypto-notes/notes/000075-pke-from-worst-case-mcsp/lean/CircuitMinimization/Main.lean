import CircuitMinimization.Count
import CircuitMinimization.Count.Lengths
import CircuitMinimization.Learning

/-! # Public keys from worst-case circuit minimization

    Gap-MCSP is hard ─→ small circuits are hard to learn ─→ pseudorandom labels ─→ a lookup generator ─┐
                Learning              │              Labels          │    Identity, Lookups            ├─→ the scheme is secure
                                      └──────────────────────────────┴───→ the hint problem is hard ───┘   Scheme, Count
                                                                  Hints, Sums

Each arrow is proved in the files named below it. The assumptions are used only to rule out a learner. -/

noncomputable section
namespace CircuitMinimization
open Filter

variable {γ ε a : ℝ}

/-- Take any assumption that rules out learning circuits of nearly linear size. The scheme with the parameter t is secure if the
assumption holds for one size between σ and 2σ. -/
theorem secure_at_matching_lengths (pos : 0 < γ) (nonneg : 0 ≤ a) (γ_lt : γ < ε) (ε_lt : ε < 1 / 2 - a) :
    ∃ E : PolyTimeScheme, ∀ {c : ℝ} {H : ℕ → ℝ → Prop}, 0 < c → RulesOutLearning H →
      ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
        let σ := Nat.log 2 t * log₂ (Nat.log 2 t) ^ (1 / 2 - 3 * (ε - γ) / 5)
        let s := c * n * log₂ n ^ a
        σ ≤ ⌊s⌋₊ → ⌊s⌋₊ ≤ 2 * σ → H n s → IsSecure E γ t := by
  obtain ⟨E, secure⟩ := encryption_from_learning γ ε pos γ_lt (by linarith)
  refine ⟨E, fun {c H} c_pos ⟨q, q_pos, no_learner⟩ => ?_⟩
  -- The assumption excludes learners of size 2^(n/q), and we only have to exclude those of size 2^o(n).
  obtain ⟨N, large⟩ := eventually_atTop.1
    (no_learner.and (level_is_sublinear (b := 1 / 2 - ε) c_pos nonneg (by linarith) (by linarith) q_pos))
  have unbounded := (needs_grow_slowly (a := 1 / 2 - 3 * (ε - γ) / 5) (by linarith) (by linarith)).tendsto
  filter_upwards [secure 2, (Set.finite_Iio N).eventually_all.2 fun n _ => unbounded.eventually_gt_atTop ⌊c * n * log₂ n ^ a⌋₊]
    with t secure too_small n σ s lower upper hard
  obtain ⟨no_learner, sizes⟩ := large n (not_lt.1 fun early => (too_small n early).not_ge lower)
  obtain ⟨s_le, n_le, sublinear⟩ := sizes _ rfl
  exact secure n _ lower upper n_le fun easy => no_learner _ s_le hard (easy.mono le_rfl (Nat.pow_le_pow_right two_pos sublinear))

/-- Every large n matches some t, and every large t some n. -/
theorem secure_if_learning_is_ruled_out (pos : 0 < γ) (nonneg : 0 ≤ a) (lt : a + γ < 1 / 2) :
    ∃ E, ∀ {c : ℝ} {H : ℕ → ℝ → Prop}, 0 < c → RulesOutLearning H → SecureUnder E γ fun n => H n (c * n * log₂ n ^ a) :=
  let ⟨_, γ_lt, ε_lt⟩ := exists_between (show γ < 1 / 2 - a by linarith)
  let ⟨E, secure⟩ := secure_at_matching_lengths pos nonneg γ_lt ε_lt
  ⟨E, fun c_pos no_learner => match_lengths (sizes_grow_slowly c_pos nonneg (by linarith))
    (needs_grow_slowly (by linarith) (by linarith)) (secure c_pos no_learner)⟩

/-- **Corollary 12.6.** -/
theorem encryption_beyond_linear_size : EncryptionBeyondLinearSize := fun _ _ pos nonneg lt =>
  let ⟨E, secure⟩ := secure_if_learning_is_ruled_out pos nonneg lt
  ⟨E, fun _ _ c_pos δ_pos => ⟨secure c_pos (minimization_rules_out_learning δ_pos),
    secure c_pos (weak_prf_rules_out_learning δ_pos), secure c_pos no_natural_proofs_rules_out_learning,
    secure c_pos (hardness_rules_out_learning δ_pos)⟩⟩

/-! ## Linear size -/

theorem secure_at_linear_size (pos : 0 < γ) (lt : γ < 1 / 2) :
    ∃ E, ∀ {c : ℝ} {H : ℕ → ℝ → Prop}, 0 < c → RulesOutLearning H → SecureUnder E γ fun n => H n (c * n) := by
  simpa only [Real.rpow_zero, mul_one] using secure_if_learning_is_ruled_out pos le_rfl (by linarith)

/-- **Theorem 1.1.** -/
theorem encryption_from_minimization : EncryptionFromMinimization := fun _ pos lt =>
  let ⟨E, secure⟩ := secure_at_linear_size pos lt
  ⟨E, fun _ _ c_pos δ_pos => secure c_pos (minimization_rules_out_learning δ_pos)⟩

/-- **Theorem 12.4.** -/
theorem encryption_from_weak_prf : EncryptionFromWeakPrf := fun _ pos lt =>
  let ⟨E, secure⟩ := secure_at_linear_size pos lt
  ⟨E, fun _ _ c_pos δ_pos => secure c_pos (weak_prf_rules_out_learning δ_pos)⟩

/-- **Theorem 12.5.** -/
theorem encryption_from_no_natural_proofs : EncryptionFromNoNaturalProofs := fun _ pos lt =>
  let ⟨E, secure⟩ := secure_at_linear_size pos lt
  ⟨E, fun _ c_pos => secure c_pos no_natural_proofs_rules_out_learning⟩

theorem learning_or_encryption : LearningOrEncryption := fun _ pos lt => by
  obtain ⟨E, secure⟩ := secure_at_linear_size pos lt
  refine ⟨E, or_iff_not_imp_right.2 fun insecure c δ c_pos δ_pos => ?_⟩
  by_contra hard
  exact insecure ((secure c_pos (hardness_rules_out_learning δ_pos)).1 (not_eventually.1 hard))

/-! ## Other forms of Theorem 1.1 -/

theorem encryption_at_each_length : EncryptionAtEachLength := fun _ _ pos γ_lt ε_lt => by
  obtain ⟨E, secure⟩ := secure_at_matching_lengths pos le_rfl γ_lt (by linarith)
  refine ⟨E, fun c δ c_pos δ_pos => ?_⟩
  simpa only [Real.rpow_zero, mul_one] using secure c_pos (minimization_rules_out_learning δ_pos)

/-- The bound t^((log log t)^γ) is above every polynomial. -/
theorem above_every_polynomial (E : PolyTimeScheme) (pos : 0 < γ) (j : ℕ) :
    ∀ᶠ t in atTop, IsSecure E γ t → E.CcaSecure t (t ^ j) := by
  have unbounded := (tendsto_rpow_atTop pos).comp ((Real.tendsto_logb_atTop one_lt_two).comp log₂_tendsto)
  filter_upwards [unbounded.eventually_ge_atTop (j : ℝ), eventually_ge_atTop 1] with t large one secure
  refine secure.mono (Nat.pow_pos one) (Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _)))
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) large

theorem encryption_against_every_polynomial : EncryptionAgainstEveryPolynomial := fun c δ c_pos δ_pos => by
  obtain ⟨E, secure⟩ := encryption_from_minimization (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨often, always⟩ := secure c δ c_pos δ_pos
  have enough := above_every_polynomial (γ := 1 / 4) E (by norm_num)
  exact ⟨fun hard => ⟨_, _, _, E.scheme, E.efficient, fun j => (always hard).mp (enough j)⟩,
    fun hard => ⟨_, _, _, E.scheme, E.efficient, fun j => (often hard).mp (enough j)⟩⟩

/-! ## Two steps on their own -/

theorem minimization_makes_learning_hard : MinimizationMakesLearningHard := fun c δ c_pos δ_pos => by
  have pos : 0 < δ / 18 := by positivity
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, 256 + n + c * n ≤ (2 : ℝ) ^ (δ / 18 * n))] with n large hard
  have : 0 ≤ c * n := by positivity
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  refine hard.not_learnable (Nat.le_floor (by push_cast; linarith)) (Nat.le_floor (by linarith)) (Nat.floor_mono (by linarith)) ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul zero_le_two]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 18).trans_eq ?_
  rw [← Real.rpow_mul_natCast zero_le_two]
  exact congrArg _ (by push_cast; ring)

open BlockCiphers.Standard (hasCirc_iff) in
/-- **Proposition 10.1.** -/
theorem circuits_are_short_sums : CircuitsAreShortSums := fun c one => by
  filter_upwards [exists_universal_formula one] with s formula n inputs
  obtain ⟨v, ν, F, short, universal⟩ := formula n inputs
  exact ⟨v, ν, F, short, universal.few, fun i k p => hasCirc_iff.1 (universal.cheap i k p),
    fun f small => universal.covers f (hasCirc_iff.2 small)⟩

end CircuitMinimization
