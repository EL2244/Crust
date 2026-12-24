import ShortCollisions.Selection.Tilting

/-!
# The compression lemma

Among `n` positions, look at the edges of weight at most `θ`. With `m` holes among them a conversation has length `b ≈ L m θ`, and if
their answers have average preference well above `b`, then Bob's expected capital is `exp m`. By Markov's inequality few oracles are
like that.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {Ω Q R V X ι I : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype X] [Fintype ι]
  [Fintype I] {M : Model Ω Q R V}

/-- The total preference for the answers of the edges of weight at most `θ` that are first queried at an early position. -/
def Table.favour (tb : Table M X) (E : Exploration M I) (sel : Selector Q R ι) (T : ℕ) (early : I → Prop) (θ : ℝ) (F : Ω) : ℝ :=
  ∑ i, ind (E.New F i) * tb.merit E F sel T early θ i

/-- With at least as many holes as targets, `D / b` conversations ask about few of them. -/
theorem exists_plan {D N T : ℕ} {L θ m n : ℝ} (hL : 1 ≤ L) (hθ : 0 < θ) (hn : 0 < n) (met : 1 ≤ m * θ) (room : 4 * n ≤ N)
    (spread : T ≤ θ * n) (many : D ≤ m) (useful : 2 ^ 8 * L * (m * θ) ≤ D) : ∃ k, Plan D N T L θ (2 ^ 8 * L * (m * θ)) k := by
  have hm : 0 < m := by nlinarith
  have one_le : 1 ≤ 2 ^ 8 * L * (m * θ) := by nlinarith
  have hb := one_pos.trans_le one_le
  obtain ⟨k, lower, upper⟩ : ∃ k : ℕ, D / (2 ^ 8 * L * (m * θ)) ≤ k ∧ k - 1 < D / (2 ^ 8 * L * (m * θ)) :=
    ⟨_, Nat.le_ceil _, sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hb.le))⟩
  rw [div_le_iff₀ hb] at lower
  rw [lt_div_iff₀ hb] at upper
  have discreet : k * θ * L ≤ 1 := le_of_mul_le_mul_right (a := m) (by nlinarith) hm
  have less : k * θ ≤ 1 := (le_mul_of_one_le_right (by positivity) hL).trans discreet
  refine ⟨k, one_le, Nat.pos_of_ne_zero ?_, lower, discreet, ?_⟩
  · rintro rfl
    rw [Nat.cast_zero, zero_mul] at lower
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left spread (Nat.cast_nonneg (α := ℝ) k), mul_le_mul_of_nonneg_right less hn.le]

/-- **The compression lemma.** -/
theorem compression {tb : Table M X} {T : ℕ} {L θ m n : ℝ} (setting : Setting tb ι I T L) (sel : Selector Q R ι)
    (E : Exploration M I) {early : I → Prop} (hn : 0 < n) (few : count early ≤ n) (room : 64 * n ≤ card V) (spread : T ≤ θ * n)
    (hm : 1 ≤ m) (many : card ι ≤ m) (dense : n ≤ m * T) :
    ((unif Ω).pr fun F => 2 ^ 44 * L * m * (θ * n) ≤ tb.favour E sel T early θ F) ≤ exp (-m) := by
  have hL := setting.one_le
  have hT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 setting.time_pos
  have targets : (card ι : ℝ) ≤ T := Nat.cast_le.2 setting.targets
  have hθ : 0 < θ := by nlinarith
  have spread' := mul_le_mul_of_nonneg_left spread (zero_le_one.trans hm)
  have met : 1 ≤ m * θ := le_of_mul_le_mul_right (by linarith) hn
  have merit_nonneg (F i) : 0 ≤ tb.merit E F sel T early θ i := mul_nonneg (ind_nonneg _) (M.preference_nonneg _ _ _ _)
  have merit_le (F i) : tb.merit E F sel T early θ i ≤ ind (early i) * card ι :=
    mul_le_mul (ind_mono And.left) (M.preference_le _ _ _ _) (M.preference_nonneg _ _ _ _) (ind_nonneg _)
  have plans := exists_plan (N := card V) hL hθ hn met (by linarith) spread many
  have long : 2 ^ 8 * (m * θ) ≤ 2 ^ 8 * L * (m * θ) := by nlinarith
  have short : 3 * L * (41 * (m * θ) + 2) + 1 ≤ 2 ^ 8 * L * (m * θ) := by nlinarith
  rw [show 2 ^ 44 * L * m * (θ * n) = 2 ^ 36 * (n * (2 ^ 8 * L * (m * θ))) by ring]
  generalize 2 ^ 8 * L * (m * θ) = b at *
  have hb : 0 < b := by linarith
  have hnb := mul_pos hn hb
  rcases lt_or_ge (card ι : ℝ) b with trivial | useful
  · -- No preference exceeds the number of targets.
    refine (Law.pr_eq_zero _ fun F bad => ?_).le.trans (exp_pos _).le
    have : tb.favour E sel T early θ F ≤ count early * card ι := (Finset.sum_le_sum fun i _ =>
      (ind_mul_le _ (merit_nonneg F i)).trans (merit_le F i)).trans (Finset.sum_mul _ _ _).ge
    linarith [mul_le_mul few trivial.le (Nat.cast_nonneg _) hn.le]
  obtain ⟨k, plan⟩ := plans useful
  obtain ⟨ρ, rfl⟩ : ∃ ρ, m = ρ * n := ⟨m / n, by field_simp⟩
  have pos : 0 < ρ := by nlinarith
  have holes_met : ρ * T ≤ ρ * n * θ := by nlinarith
  have holes_targets : 2 ^ 8 * (ρ * card ι) ≤ b := by nlinarith
  -- Bob's capital has mean at most one, and is at least `exp m` for every oracle that we are counting.
  let capital (F : Ω) : ℝ :=
    (holes fun _ : X => ρ).ex fun z => ((unif (ι → R)).iid (Fin k)).ex fun ys => exp (tb.earnings E F sel T early b z ys)
  have fair : (unif Ω).ex capital ≤ 1 := (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun z =>
    (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ (expTail_earnings setting plan sel E early z)))
  have rich (F : Ω) (bad : 2 ^ 36 * (n * b) ≤ tb.favour E sel T early θ F) : exp (ρ * n) ≤ capital F := by
    have favoured : 0 < tb.favour E sel T early θ F := by linarith
    -- Add `40 m` holes, in proportion to the preferences.
    let c := 40 * n / tb.favour E sel T early θ F
    have hc : 0 ≤ c := by positivity
    have scale : 2 ^ 30 * b * c ≤ 1 := by rw [← mul_div_assoc, div_le_one favoured]; linarith
    have modest (i) : 2 ^ 30 * (tb.merit E F sel T early θ i * c) * b ≤ tb.merit E F sel T early θ i := by
      linarith [mul_le_mul_of_nonneg_left scale (merit_nonneg F i)]
    refine le_trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) pos.le))
      (le_ex_exp_earnings (U := 40 * n) setting plan sel E early F (fun i => mul_nonneg (merit_nonneg F i) hc) modest ?_ hθ.le pos
        (le_of_mul_le_mul_right (by linarith) hn) ?_ (fun i => ?_) ?_ ?_)
    · simp only [← mul_assoc, ← Finset.sum_mul]; exact mul_div_cancel₀ _ favoured.ne'
    · exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left useful pos.le]) hb
    · have := (modest i).trans ((merit_le F i).trans (ind_mul_le _ (Nat.cast_nonneg _)))
      exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left this pos.le]) hb
    · linarith [mul_le_mul_of_nonneg_left room pos.le]
    · linarith [mul_le_mul_of_nonneg_left holes_met (zero_le_one.trans hL)]
  calc _ ≤ (unif Ω).pr fun F => exp (ρ * n) ≤ capital F := Law.pr_mono _ rich
    _ ≤ (unif Ω).ex capital / exp (ρ * n) :=
        Law.pr_ge_le _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) (exp_pos _)
    _ ≤ _ := by rw [exp_neg, ← one_div]; exact div_le_div_of_nonneg_right fair (exp_pos _).le

end ShortCollisions.Selection
