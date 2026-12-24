import PlantedClique.TensorPca.Turns.Backward

/-!
# The lengths of the projections (Lemma 14.8(c))

A speaker's vector keeps its length, and a listener's shrinks by a factor of about √n. So the length falls by about
n^(1/4) in a turn, on average. This is the staircase of Figure 3. We call a factor n^(1/4) a *step*: in each turn the
dashed line falls by one step, the listener by two and the speaker by none.

The paper uses the tail of a Beta variable for the listener. We use a high moment instead, and so the chance of failure
is `n ^ (-C)` for every `C`, and not exponentially small.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Finset Matrix MeasureTheory

variable {n t : ℕ} {U : Basis n t} {a r s δ : ℝ}

/-! ## One projection -/

/-- The moments of the squared length that a uniform unit vector keeps in one turn. -/
theorem meanLE_projection_pow [NeZero n] (hU : Uᵀ * U = 1) (q : ℕ) :
    (sphere _).MeanLE (fun x => (l2Norm (Uᵀ *ᵥ x) ^ 2) ^ (q + 1)) ((2 * (q + 1) / n) ^ (q + 1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have coordinate (j : Fin (n ^ t)) :
      (sphere _).MeanLE (fun x => (Uᵀ j ⬝ᵥ x) ^ (2 * (q + 1))) ((2 * (q + 1) / n ^ (t + 1)) ^ (q + 1)) := by
    have column : l2Norm (Uᵀ j) = 1 := l2Norm_eq_one_iff.2 ((congrFun₂ hU j j).trans (one_apply_eq j))
    simpa using meanLE_sphere_dotProduct_pow column (q + 1)
  -- The squared length is the sum of the squares of `n ^ t` coordinates, and a power is convex.
  have convex (x : Vec n (t + 1)) :
      |(l2Norm (Uᵀ *ᵥ x) ^ 2) ^ (q + 1)| ≤ ((n : ℝ) ^ t) ^ q * ∑ j, (Uᵀ j ⬝ᵥ x) ^ (2 * (q + 1)) := by
    rw [abs_of_nonneg (by positivity), l2Norm_sq_real]
    simpa only [card_univ, Fintype.card_fin, Nat.cast_pow, mulVec, pow_mul] using
      pow_sum_le_card_mul_sum_pow (s := univ) (fun j _ => sq_nonneg (Uᵀ j ⬝ᵥ x)) q
  have total := (Random.MeanLE.sum univ fun j _ => coordinate j).const_mul (c := ((n : ℝ) ^ t) ^ q) (by positivity)
  refine (total.of_le (ae_of_all _ convex)).mono (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← pow_succ, ← mul_pow]
  exact congrArg (· ^ (q + 1)) (by field_simp; ring)

/-- So it rarely keeps much more than its share of its length. -/
theorem pr_projection_long [NeZero n] (hU : Uᵀ * U = 1) (pos : 0 < s) (q : ℕ) :
    ((sphere _).pr fun x => s / √n < l2Norm (Uᵀ *ᵥ x)) ≤ (2 * (q + 1) / s ^ 2) ^ (q + 1) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  calc _ ≤ (2 * (q + 1) / n) ^ (q + 1) / ((s / √n) ^ 2) ^ (q + 1) :=
        (meanLE_projection_pow hU q).markov (by positivity) fun x long => by gcongr
    _ = _ := by rw [← div_pow, div_pow s, Real.sq_sqrt hn.le, div_div_div_cancel_right₀ hn.ne']

/-- In every turn, the chance that a listener's vector stays more than `s` times as long as usual is at most `δ`. -/
structure Shrinks (n : ℕ) (s δ : ℝ) : Prop where
  one_le : 1 ≤ s
  nonneg : 0 ≤ δ
  rare : ∀ {t} {U : Basis n t}, Uᵀ * U = 1 → ((sphere _).pr fun x => s / √n < l2Norm (Uᵀ *ᵥ x)) ≤ δ

/-- For large `n`, all `t` turns together lose only a small power of `n`, and fail with negligible probability. -/
theorem eventually_shrinks (t C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ s δ, Shrinks n s δ ∧ s ^ t ≤ √n / (t + 1) ∧ t * δ ≤ 1 / (n : ℝ) ^ C := by
  -- We let `t + 1` factors `s` make one step, and take the moment for which `s ^ (2 (q + 1)) = n ^ (C + 1)`.
  obtain ⟨q, hq⟩ : ∃ q, 2 * (t + 1) * (C + 1) = q + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, t * (2 * (q + 1) : ℝ) ^ (q + 1) = K := ⟨_, rfl⟩
  have estimates : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ K ≤ n ∧ (t + 1 : ℝ) ≤ √(√n) := by growth
  filter_upwards [estimates] with n ⟨hn, large, room⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨s, one_le, step⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ (t + 1) = √(√n) :=
    ⟨√(√n) ^ ((t + 1 : ℕ) : ℝ)⁻¹, Real.one_le_rpow (one_le_fourth_root hn) (by positivity),
      Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) t.succ_ne_zero⟩
  have pos := one_pos.trans_le one_le
  refine ⟨s, _, ⟨one_le, by positivity, fun hU => pr_projection_long hU pos q⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc s ^ t * (t + 1) ≤ s ^ (t + 1) * √(√n) := by grw [room, pow_le_pow_right₀ one_le t.le_succ]
      _ = √n := by rw [step, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  · have denominator : (s ^ 2) ^ (q + 1) = n * (n : ℝ) ^ C :=
      calc _ = (((s ^ (t + 1)) ^ 2) ^ 2) ^ (C + 1) := by simp only [← hq, ← pow_mul]; exact congrArg _ (by ring)
        _ = _ := by rw [step, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt n.cast_nonneg, pow_succ']
    calc _ = K / n / (n : ℝ) ^ C := by rw [div_pow, denominator, ← mul_div_assoc, hK, ← div_div]
      _ ≤ 1 / (n : ℝ) ^ C := by gcongr; exact (div_le_one (Nat.cast_pos.2 hn)).2 large

/-! ## All projections -/

/-- The probability that some projection of the party's vector rises above the line that starts at the height `a`. -/
def overshoot (a : ℝ) (μ : Random (Bases n t × Vec n t)) : ℝ := μ.pr fun p => ¬StaysBelow a p.1 p.2

/-- In either role, the party's vector has length `r`. -/
theorem ae_l2Norm_snd [NeZero n] (nonneg : 0 ≤ r) {K : Vec n t → Random (Bases n t)}
    (hK : Measurable K := by fun_prop) :
    ∀ᵐ p ∂((shell _ r).bind fun x => (K x).map fun Us => (Us, x)).toMeasure, l2Norm p.2 = r :=
  Random.ae_bind ((ae_shell nonneg).mono fun _ hx => Random.ae_map_of (ae_of_all _ fun _ => hx))

/-- With no turns to go, only the length of the vector itself matters. -/
theorem overshoot_zero {μ : Random (Bases n 0 × Vec n 0)} (length : ∀ᵐ p ∂μ.toMeasure, l2Norm p.2 = r) (start : r ≤ a) :
    overshoot a μ = 0 :=
  Random.pr_not_eq_zero (length.mono fun p same => show StaysBelow a p.1 p.2 from same.trans_le start)

/-- If the longer vector starts below the line, then only the later turns can fail. -/
theorem overshoot_prepend_le (hU : Uᵀ * U = 1) {x : Vec n (t + 1)} {later : Random (Bases n t × Vec n t)}
    (length : ∀ᵐ p ∂later.toMeasure, l2Norm p.2 = r) (start : r ^ 2 + l2Norm (outside U x) ^ 2 ≤ a ^ 2)
    (nonneg : 0 ≤ a) : overshoot a (prepend U x later) ≤ overshoot (a / √(√n)) later := by
  refine (Random.pr_bind_le_add (fun p => ¬StaysBelow (a / √(√n)) p.1 p.2) le_rfl ?_).trans_eq (add_zero _)
  filter_upwards [length] with p length low
  refine (Random.pr_not_eq_zero (Random.ae_map_of ?_)).le
  filter_upwards [ae_lift hU x p.2] with z ⟨inside, rest⟩
  have short : l2Norm z ^ 2 ≤ a ^ 2 := by rwa [l2Norm_sq_eq_add_outside hU, inside, rest, length]
  exact ⟨le_of_sq_le_sq short nonneg, by simpa [inside] using low⟩

variable [NeZero n]

/-- The speaker's turn: the vector keeps its length while the line falls. -/
theorem overshoot_speaking_succ_le {y : Vec n (t + 1)} {ε : ℝ} (nonzero : y ≠ 0) (pos : 0 < r) (start : r ≤ a)
    (later : ∀ y' : Vec n t, y' ≠ 0 → overshoot (a / √(√n)) (listening r y') ≤ ε) : overshoot a (speaking r y) ≤ ε := by
  rw [speaking_succ pos]
  refine Random.pr_bind_le ((ae_frame_projection_ne_zero nonzero).mono fun U ⟨hU, survives⟩ => ?_)
  have short : r ^ 2 + l2Norm (outside U 0) ^ 2 ≤ a ^ 2 := by simpa [outside] using pow_le_pow_left₀ pos.le start 2
  exact (overshoot_prepend_le hU (ae_l2Norm_snd pos.le) short (pos.le.trans start)).trans (later _ survives)

namespace Shrinks

variable (shrinks : Shrinks n s δ)
include shrinks

/-- The listener's turn. Except with probability `δ`, the vector falls by two steps, up to a factor `s`. So it gains the
step on the line that it will lose as the next speaker. -/
theorem overshoot_hearing_le {y : Vec n t} (hU : Uᵀ * U = 1) (pos : 0 < r) (room : r * s ^ (t + 1) ≤ a)
    (later : ∀ r a, 0 < r → √(√n) * (r * s ^ t) ≤ a → overshoot a (speaking r y) ≤ t * δ) :
    overshoot a (hearing U r y) ≤ (t + 1 : ℕ) * δ := by
  have root : 0 < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  have slack : 0 < s := one_pos.trans_le shrinks.one_le
  have start : r ≤ a := (le_mul_of_one_le_right pos.le (one_le_pow₀ shrinks.one_le)).trans room
  have rare : ((shell _ r).pr fun x => r * (s / √n) < l2Norm (Uᵀ *ᵥ x)) ≤ δ := by
    rw [shell, Random.pr_map]
    simpa only [mulVec_smul, l2Norm_smul_of_nonneg pos.le, mul_lt_mul_iff_right₀ pos] using shrinks.rare hU
  have gains {r' : ℝ} (shrunk : r' ≤ r * (s / √n)) : √(√n) * (r' * s ^ t) ≤ a / √(√n) := by
    rw [le_div_iff₀' (Real.sqrt_pos.2 root), ← mul_assoc, Real.mul_self_sqrt root.le]
    calc √n * (r' * s ^ t) ≤ √n * (r * (s / √n) * s ^ t) := by gcongr
      _ = r * s ^ (t + 1) := by field_simp; ring
      _ ≤ a := room
  have usual : ∀ᵐ x ∂(shell _ r).toMeasure,
      ¬r * (s / √n) < l2Norm (Uᵀ *ᵥ x) → overshoot a (prepend U x (speaking (l2Norm (Uᵀ *ᵥ x)) y)) ≤ t * δ := by
    filter_upwards [ae_shell pos.le, ae_shell_projection_pos hU pos] with x length survives shrunk
    have short : l2Norm (Uᵀ *ᵥ x) ^ 2 + l2Norm (outside U x) ^ 2 ≤ a ^ 2 := by
      rw [← l2Norm_sq_eq_add_outside hU, length]
      gcongr
    exact (overshoot_prepend_le hU (ae_l2Norm_snd survives.le) short (pos.le.trans start)).trans
      (later _ _ survives (gains (not_lt.1 shrunk)))
  rw [hearing_eq hU, Nat.cast_succ]
  exact (Random.pr_bind_le_add _ (mul_nonneg t.cast_nonneg shrinks.nonneg) usual).trans (by linarith)

/-- **Lemma 14.8(c),** the bounds on the lengths, for either role. A party is likely to stay below the line if it starts
with a factor `s` to spare for each turn. A speaker needs one step more. -/
theorem overshoot_le {y : Vec n t} (nonzero : y ≠ 0) (pos : 0 < r) :
    (√(√n) * (r * s ^ t) ≤ a → overshoot a (speaking r y) ≤ t * δ) ∧
      (r * s ^ t ≤ a → overshoot a (listening r y) ≤ t * δ) := by
  have root : 1 ≤ √(√n) := one_le_fourth_root (NeZero.pos n)
  have start {r : ℝ} (pos : 0 < r) (t : ℕ) : r ≤ √(√n) * (r * s ^ t) := by
    rw [mul_left_comm]
    exact le_mul_of_one_le_right pos.le (one_le_mul_of_one_le_of_one_le root (one_le_pow₀ shrinks.one_le))
  induction t generalizing r a with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact ⟨fun room => (overshoot_zero (ae_l2Norm_snd pos.le) ((start pos 0).trans room)).le,
      fun room => (overshoot_zero (ae_l2Norm_snd pos.le) (by simpa using room)).le⟩
  | succ t ih =>
    refine ⟨fun room => ?speaker, fun room => ?listener⟩
    case speaker =>
      have spent : r * s ^ t ≤ a / √(√n) := by
        grw [le_div_iff₀' (one_pos.trans_le root), pow_le_pow_right₀ shrinks.one_le t.le_succ, room]
      calc _ ≤ t * δ := overshoot_speaking_succ_le nonzero pos ((start pos _).trans room)
            fun _ survives => (ih survives pos).2 spent
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 t.le_succ) shrinks.nonneg
    case listener =>
      rw [listening_succ]
      refine Random.pr_bind_le ((ae_announce_projection_ne_zero nonzero).mono fun U ⟨hU, survives⟩ => ?_)
      exact shrinks.overshoot_hearing_le hU pos room fun _ _ pos => (ih survives pos).1

end Shrinks

end PlantedClique.Pca
