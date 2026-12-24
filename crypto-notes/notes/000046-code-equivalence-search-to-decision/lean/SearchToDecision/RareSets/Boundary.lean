import SearchToDecision.RareSets.Mass
import SearchToDecision.FirstInvariant.ColumnMean

/-!
# A stable set that column operations leave

Let `σ` be the indicator of a very rare stable set, and average it again and again over column operations. At first the
resulting function `u` is large on a stable set, and in the end it is nearly constant. So at some time, one more operation
loses a noticeable part of that stable set. This part is the *boundary*: the codes where `u` is large, but from which an
operation leads to a code where `M u` is small. This is the paragraph "Iterating the operator M" in the proof of Lemma 11.6.
-/

noncomputable section
namespace SearchToDecision
namespace RareSets

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

/-- How much of the value `u x` is still there after `L` steps. -/
def retained (L : ℕ) (u : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) : ℝ := T L (fun x' => min (u x) (u x')) x

variable {L : ℕ} {u : Matrix ρ ι F → ℝ}

theorem retained_nonneg (nonneg : ∀ x, 0 ≤ u x) (x : Matrix ρ ι F) : 0 ≤ retained L u x :=
  T_nonneg L (fun _ => le_min (nonneg _) (nonneg _)) x

variable [DecidableEq ι] [Nonempty ι] {h κ : ℝ}

/-- Where `u` exceeds `κ`, the probability that a column operation leads to a code at which `M u` is at most `h`. -/
def boundary (u : Matrix ρ ι F → ℝ) (κ h : ℝ) (x : Matrix ρ ι F) : ℝ :=
  ind (κ < u x) * columnMean (fun z => ind (columnMean u z ≤ h)) x

omit [Fintype ρ] in
theorem boundary_nonneg (u : Matrix ρ ι F → ℝ) (κ h : ℝ) (x : Matrix ρ ι F) : 0 ≤ boundary u κ h x :=
  mul_nonneg (ind_nonneg _) (Law.pr_nonneg ..)

positivity_lemma retained_nonneg boundary_nonneg

/-- Column operations commute with steps. -/
theorem columnMean_T (Φ : Matrix ρ ι F → Matrix ρ ι F → ℝ) (L : ℕ) (x : Matrix ρ ι F) :
    columnMean (fun z => T L (Φ z) z) x = T L (fun x' => 𝔼 v : ι × ι × F, Φ (x * columnOp v) (x' * columnOp v)) x := by
  rw [T_ex]
  exact Law.ex_congr _ fun v => (T_mul_unit L _ x (isUnit_columnOp v)).symm

/-- The stable mass above the level `h` can only be lost through the boundary. -/
theorem massOn_retained_le (nonneg : ∀ x, 0 ≤ u x) : massOn (retained L u) (fun x => h < u x) ≤
    massOn (retained L (columnMean u)) (fun x => h < columnMean u x) + 𝔼 x, boundary u h h x * retained L u x := by
  have concave (x) : columnMean (retained L u) x ≤ retained L (columnMean u) x :=
    (columnMean_T (fun x x' => min (u x) (u x')) L x).trans_le <|
      T_mono L (fun _ => le_min (Law.ex_mono _ fun _ => min_le_left ..) (Law.ex_mono _ fun _ => min_le_right ..)) x
  have remains : 𝔼 x, retained L u x * columnMean (fun z => ind (h < columnMean u z)) x ≤
      massOn (retained L (columnMean u)) fun x => h < columnMean u x := by
    rw [mean_mul_columnMean]
    exact Law.ex_mono _ fun x => by grw [concave x, mul_comm]
  have remains_or_leaves (x) : ind (h < u x) ≤ columnMean (fun z => ind (h < columnMean u z)) x + boundary u h h x := by
    refine ind_le (add_nonneg (Law.pr_nonneg ..) (boundary_nonneg ..)) fun large => ?_
    rw [boundary, ind_true large, one_mul]
    exact (Law.pr_true _).ge.trans (Law.pr_le_add _ fun _ _ => lt_or_ge ..)
  grw [← remains, ← Law.ex_add]
  exact Law.ex_mono _ fun x => by grw [remains_or_leaves x, mul_add, mul_comm (boundary ..)]

/-- If at each level `κ` few codes are near the boundary, little is lost. The levels `κ, κ/ε, κ/ε², …` reach 1 after `ω` steps. -/
theorem mean_boundary_mul_retained_le {ε μ : ℝ} (nonneg : ∀ x, 0 ≤ u x) (le_one : ∀ x, u x ≤ 1) (mean : 𝔼 x, u x ≤ μ)
    (ε_pos : 0 < ε) (ε_le : ε ≤ 1) (few : ∀ κ, h ≤ κ → κ ≤ 1 → κ * ℙ[x, ε ^ 2 ≤ T L (boundary u κ h) x] ≤ ε ^ 3 * μ) (ω : ℕ)
    (hκ : h ≤ κ) (high : ε ^ ω ≤ κ) : 𝔼 x, boundary u κ h x * retained L u x ≤ ω * (2 * ε ^ 2 * μ) := by
  have μ_nonneg : 0 ≤ μ := (Law.ex_nonneg _ _ nonneg).trans mean
  have top {κ : ℝ} (hκ : 1 ≤ κ) (ω : ℕ) : 𝔼 x, boundary u κ h x * retained L u x ≤ ω * (2 * ε ^ 2 * μ) :=
    Law.ex_le_const _ fun x => by
      rw [boundary, ind_false (not_lt.2 ((le_one x).trans hκ)), zero_mul, zero_mul]
      positivity
  induction ω generalizing κ with
  | zero => exact top (by simpa using high) 0
  | succ ω ih =>
    rcases le_total 1 κ with above | κ_le
    · exact top above _
    have κ_pos : 0 < κ := lt_of_lt_of_le (by positivity) high
    have higher := ih (hκ.trans (le_div_self κ_pos.le ε_pos ε_le)) ((le_div_iff₀ ε_pos).2 (by rwa [← pow_succ]))
    have min_nonneg (x) : 0 ≤ min (κ / ε) (u x) := by positivity [nonneg x]
    -- The codes above the next level are left to the induction. At the others, at most `κ/ε` is retained.
    have split (x) : boundary u κ h x * retained L u x ≤
        boundary u (κ / ε) h x * retained L u x + boundary u κ h x * T L (fun x' => min (κ / ε) (u x')) x := by
      rcases lt_or_ge (κ / ε) (u x) with large | moderate
      · have still : boundary u κ h x ≤ boundary u (κ / ε) h x :=
          mul_le_mul_of_nonneg_right (ind_mono fun _ => large) (Law.pr_nonneg ..)
        exact le_add_of_le_of_nonneg (by grw [still]) (by positivity)
      · have capped : retained L u x ≤ T L (fun x' => min (κ / ε) (u x')) x := T_mono L (fun _ => by gcongr) x
        exact le_add_of_nonneg_of_le (by positivity) (by grw [capped])
    have near_or_not (x) : T L (boundary u κ h) x * min (κ / ε) (u x) ≤
        ε ^ 2 * u x + κ / ε * ind (ε ^ 2 ≤ T L (boundary u κ h) x) := by
      have := nonneg x
      rcases le_total (ε ^ 2) (T L (boundary u κ h) x) with near | away
      · have le_one : T L (boundary u κ h) x ≤ 1 :=
          T_le_const L (fun _ => mul_le_one₀ (ind_le_one _) (Law.pr_nonneg ..) (Law.pr_le_one ..)) x
        exact le_add_of_nonneg_of_le (by positivity) (by grw [ind_true near, le_one, min_le_left, mul_comm])
      · exact le_add_of_le_of_nonneg (by grw [away, min_le_right]) (by positivity)
    calc 𝔼 x, boundary u κ h x * retained L u x
        ≤ ω * (2 * ε ^ 2 * μ) + 𝔼 x, T L (boundary u κ h) x * min (κ / ε) (u x) := by
          grw [Law.ex_mono _ split, Law.ex_add, higher, mean_mul_T]
      _ ≤ ω * (2 * ε ^ 2 * μ) + (ε ^ 2 * (𝔼 x, u x) + κ / ε * ℙ[x, ε ^ 2 ≤ T L (boundary u κ h) x]) := by
          grw [Law.ex_mono _ near_or_not, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, pr_eq_ex_ind]
      _ ≤ ω * (2 * ε ^ 2 * μ) + (ε ^ 2 * μ + ε ^ 3 * μ / ε) := by grw [mean, div_mul_eq_mul_div, few κ hκ κ_le]
      _ = _ := by push_cast; field

/-- If the stable set `σ` has mixed after `n` operations, then at some time and some level many codes are near the boundary. -/
theorem exists_boundary {σ : Matrix ρ ι F → ℝ} {ε μ : ℝ} {n ω : ℕ} (nonneg : ∀ x, 0 ≤ σ x)
    (le_one : ∀ i x, (columnMean^[i] σ) x ≤ 1) (mean : 𝔼 x, σ x ≤ μ) (stable : ε * μ ≤ 𝔼 x, σ x * T L σ x) (μ_pos : 0 < μ)
    (ε_le : ε ≤ 1) (h_ge : 2 * μ ≤ h) (h_le : h ≤ ε / 4) (levels : ε ^ ω ≤ h) (short : n * ω * ε ≤ 1 / 8)
    (mixed : Var (columnMean^[n] σ) ≤ ε * μ / 4 * μ ^ 2) :
    ∃ i ≤ n, ∃ κ, h ≤ κ ∧ κ ≤ 1 ∧ ε ^ 3 * μ < κ * ℙ[x, ε ^ 2 ≤ T L (boundary (columnMean^[i] σ) κ h) x] := by
  have h_pos : 0 < h := by linarith only [μ_pos, h_ge]
  have ε_pos : 0 < ε := by linarith only [h_pos, h_le]
  by_contra! few
  -- The stable mass above the level `h` is large at first and small in the end, yet it could only fall slowly.
  let mass (i : ℕ) : ℝ := massOn (retained L (columnMean^[i] σ)) fun x => h < (columnMean^[i] σ) x
  have at_first : 𝔼 x, σ x * T L σ x ≤ mass 0 + h * (𝔼 x, σ x) := by
    rw [← mean_T L σ, ← Law.ex_const_mul]
    refine le_trans (Law.ex_mono _ fun x => ?_) (Law.ex_add ..).le
    show _ ≤ retained L σ x * ind (h < σ x) + _
    have le_min (x') : σ x * σ x' ≤ min (σ x) (σ x') :=
      le_min (mul_le_of_le_one_right (nonneg x) (le_one 0 x')) (mul_le_of_le_one_left (nonneg x') (le_one 0 x))
    rcases lt_or_ge h (σ x) with large | small
    · rw [ind_true large, mul_one, ← T_const_mul]
      exact le_add_of_le_of_nonneg (T_mono L le_min x) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  have in_the_end : mass n ≤ ε * μ / 4 := by
    refine le_trans (Law.ex_mono _ fun x => ?_)
      ((Law.chebyshev_upper (unif _) _ μ_pos).trans ((div_le_iff₀ (by positivity)).2 mixed))
    refine (mul_le_of_le_one_left (ind_nonneg _) (T_le_const L (fun _ => (min_le_left ..).trans (le_one n x)) x)).trans
      (ind_mono fun large => ?_)
    linarith only [mean_iterate_columnMean σ n, mean, large, h_ge]
  have slowly (i) (hi : i ≤ n) : mass 0 ≤ mass i + i * (ω * (2 * ε ^ 2 * μ)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have nonneg := iterate_columnMean_nonneg nonneg i
      have step : mass i ≤ mass (i + 1) + ω * (2 * ε ^ 2 * μ) := by
        simp only [mass, Function.iterate_succ_apply']
        grw [massOn_retained_le nonneg, mean_boundary_mul_retained_le nonneg (le_one i)
          ((mean_iterate_columnMean σ i).trans_le mean) ε_pos ε_le (few i (by omega)) ω le_rfl levels]
      rw [Nat.cast_succ]
      linarith only [step, ih (by omega)]
  have below_level : h * (𝔼 x, σ x) ≤ ε / 4 * μ := by grw [mean, h_le]
  have lost : n * ω * ε * (ε * μ) ≤ 1 / 8 * (ε * μ) := by grw [short]
  linarith only [stable, at_first, in_the_end, slowly n le_rfl, below_level, lost, mul_pos ε_pos μ_pos]

end RareSets

end SearchToDecision
