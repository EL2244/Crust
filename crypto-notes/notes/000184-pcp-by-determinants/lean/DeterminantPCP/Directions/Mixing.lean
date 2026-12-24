import DeterminantPCP.Statements
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Abelian

/-!
# Evading directions mix

The characters are the eigenfunctions of a random step, so a step of small bias shrinks every variance. A nontrivial
character averages to zero on a line, unless the direction lies in a certain hyperplane. So a step along an evading
direction has small bias (Section 5.2).
-/

noncomputable section

namespace DeterminantPCP

variable {F X Ω : Type} [AddCommGroup X] {z : Law X} {ε η : ℝ}

/-! ## Steps of small bias -/

/-- Every nontrivial character has mean at most `ε` in absolute value. -/
def BiasAtMost (z : Law X) (ε : ℝ) : Prop := ∀ ψ : AddChar X ℂ, ψ ≠ 1 → ‖z.charFun ψ‖ ≤ ε

/-- The averaging operator: the mean of `b` after a random step from `x`. -/
def average (z : Law X) (b : X → ℝ) (x : X) : ℝ := z.ex fun y => b (x + y)

theorem BiasAtMost.mono (h : BiasAtMost z η) (le : η ≤ ε) : BiasAtMost z ε := fun ψ hψ => (h ψ hψ).trans le

theorem BiasAtMost.mixture (μ : Law Ω) {z : Ω → Law X} (h : ∀ ω, BiasAtMost (z ω) ε) : BiasAtMost (μ.bind z) ε :=
  fun ψ hψ => by
    rw [Law.charFun_bind]
    exact (μ.norm_cex_le _).trans (μ.ex_le_const fun ω => h ω ψ hψ)

variable [Fintype X]

/-- Discarding a few of the possible steps raises the bias only a little. This is the last step of Lemma 5.4(b). -/
theorem BiasAtMost.cond {μ : Law Ω} {Z : Ω → X} {E : Ω → Prop} {r : ℝ} (h : BiasAtMost (μ.map Z) η)
    (rare : μ.pr (¬ E ·) ≤ r) (hr : r < 1) : BiasAtMost ((μ.cond E).map Z) ((η + r) / (1 - r)) := fun ψ hψ => by
  have split : (μ.pr E : ℂ) * ((μ.cond E).map Z).charFun ψ =
      (μ.map Z).charFun ψ - (μ.pr (¬ E ·) : ℂ) * ((μ.cond (¬ E ·)).map Z).charFun ψ := by
    apply Complex.ext <;> simp [Law.charFun_map, Law.re_cex, Law.im_cex, μ.pr_not, μ.ex_eq_cond_add_cond E]
  have bound := (congrArg norm split).trans_le (norm_sub_le _ _)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.pr_nonneg _)] at bound
  have discarded := mul_le_of_le_one_right (μ.pr_nonneg (¬ E ·)) (((μ.cond (¬ E ·)).map Z).norm_charFun_le_one ψ)
  have kept := mul_le_mul_of_nonneg_right (show 1 - r ≤ μ.pr E by linarith [μ.pr_not E])
    (norm_nonneg (((μ.cond E).map Z).charFun ψ))
  rw [le_div_iff₀' (sub_pos.2 hr)]
  linarith [h ψ hψ]

theorem ex_average (z : Law X) (b : X → ℝ) : (unif X).ex (average z b) = (unif X).ex b := by
  unfold average
  rw [Law.ex_comm, z.ex_congr fun y => ex_unif_comp (law_add_right y) b, Law.ex_const]

theorem coeff_average (z : Law X) (b : X → ℝ) (ψ : AddChar X ℂ) :
    AddChar.coeff (fun x => (average z b x : ℂ)) ψ = z.charFun ψ * AddChar.coeff (fun x => (b x : ℂ)) ψ := by
  simp only [average, ← Law.cex_ofReal]
  rw [AddChar.coeff_cex z fun y x => (b (x + y) : ℂ), z.cex_congr fun y => AddChar.coeff_comp_add (fun x => (b x : ℂ)) y ψ,
    Law.cex_mul_const]
  rfl

/-- A step of small bias shrinks the variance. This is the first half of (5.2). -/
theorem BiasAtMost.variance_le (h : BiasAtMost z ε) (b : X → ℝ) :
    (unif X).variance (average z b) ≤ ε ^ 2 * (unif X).variance b := by
  have parseval (g : X → ℝ) : (unif X).ex (fun x => g x ^ 2) = ∑ ψ, ‖AddChar.coeff (fun x => (g x : ℂ)) ψ‖ ^ 2 := by
    simp only [AddChar.parseval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have center (x : X) : average z b x - (unif X).ex b = average z (fun x => b x - (unif X).ex b) x := by
    simp only [average, Law.ex_sub, Law.ex_const]
  simp only [Law.variance, ex_average, center, parseval, coeff_average, Finset.mul_sum, norm_mul, mul_pow]
  refine Finset.sum_le_sum fun ψ _ => ?_
  by_cases hψ : ψ = 1
  · rw [hψ, AddChar.coeff_one, Law.cex_ofReal, Law.ex_sub, Law.ex_const, sub_self]
    simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h ψ hψ) 2) (sq_nonneg _)

/-- The second half of (5.2). -/
theorem BiasAtMost.ex_mul_le (h : BiasAtMost z ε) (hε : 0 ≤ ε) (b : X → ℝ) :
    (unif X).ex (fun x => b x * average z b x) ≤ (unif X).ex b ^ 2 + ε * (unif X).variance b := by
  have nonneg := (unif X).variance_nonneg b
  have covariance : (unif X).ex (fun x => (b x - (unif X).ex b) * (average z b x - (unif X).ex (average z b))) ≤
      ε * (unif X).variance b :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hε nonneg) <| calc
      _ ≤ (unif X).variance b * (unif X).variance (average z b) := Law.ex_mul_sq_le _ _ _
      _ ≤ (unif X).variance b * (ε ^ 2 * (unif X).variance b) := mul_le_mul_of_nonneg_left (h.variance_le b) nonneg
      _ = _ := by ring
  simp only [ex_average, sub_mul, mul_sub, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const] at covariance
  linarith

/-- If a set is small, the points that have many neighbors in it form a much smaller one. Here `b` may be a fuzzy set. -/
theorem BiasAtMost.pr_large_average_le (h : BiasAtMost z ε) {b : X → ℝ} (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) {a : ℝ} (ha : 0 < a)
    (small : (unif X).ex b ≤ a / 2) : (unif X).pr (a < average z b ·) ≤ (2 * ε / a) ^ 2 * (unif X).ex b := calc
  _ ≤ (unif X).pr fun x => (unif X).ex (average z b) + a / 2 ≤ average z b x :=
    Law.pr_mono _ fun x hx => by linarith [ex_average z b]
  _ ≤ (unif X).variance (average z b) / (a / 2) ^ 2 := Law.chebyshev_upper _ _ (half_pos ha)
  _ ≤ ε ^ 2 * (unif X).ex b / (a / 2) ^ 2 := div_le_div_of_nonneg_right
    ((h.variance_le b).trans (mul_le_mul_of_nonneg_left (Law.variance_le_ex _ _ hb) (sq_nonneg ε))) (sq_nonneg _)
  _ = _ := by field_simp

/-! ## Steps along a line -/

variable [Field F] [Fintype F] [Module F X] {H : Law X}

variable (F) in
/-- The direction lies in any given hyperplane through the origin with probability at most `η`. -/
def EvadingLinear (H : Law X) (η : ℝ) : Prop := ∀ β : X →ₗ[F] F, β ≠ 0 → H.pr (fun h => β h = 0) ≤ η

omit [Fintype X] [Fintype F] in
theorem Evading.linear (hH : Evading F H η) : EvadingLinear F H η := fun β hβ => hH β hβ 0

omit [Fintype X] [Fintype F] in
/-- Any fraction `ρ` of the directions still evades, with `η / ρ` in place of `η`. The event `E` picks places in the
multiset, so it may keep some copies of a direction and drop others. -/
theorem Evading.cond {μ : Law Ω} {Z : Ω → X} (hH : Evading F (μ.map Z) η) {E : Ω → Prop} {ρ : ℝ} (pos : 0 < ρ)
    (many : ρ ≤ μ.pr E) : Evading F ((μ.cond E).map Z) (η / ρ) := fun β hβ a => by
  have both := (μ.pr_mul_pr_cond E fun ω => β (Z ω) = a).trans_le ((μ.pr_mono fun _ h => h.2).trans (hH β hβ a))
  rw [le_div_iff₀' pos]
  exact (mul_le_mul_of_nonneg_right many ((μ.cond E).pr_nonneg fun ω => β (Z ω) = a)).trans both

omit [Fintype X] [Fintype F] in
/-- The directions along which a nontrivial character is constant lie in a hyperplane, so they are rare. -/
theorem EvadingLinear.pr_constant_le (hH : EvadingLinear F H η) {ψ : AddChar X ℂ} (hψ : ψ ≠ 1) :
    H.pr (fun h => ∀ t : F, ψ (t • h) = 1) ≤ η := by
  let K : Submodule F X :=
    { carrier := {h | ∀ t : F, ψ (t • h) = 1}
      zero_mem' := fun t => by simp
      add_mem' := fun ha hb t => by rw [smul_add, ψ.map_add_eq_mul, ha t, hb t, one_mul]
      smul_mem' := fun c h hh t => by rw [smul_smul, hh] }
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨β, one, vanishes⟩ := Submodule.exists_dual_eq_one_of_notMem (S := K) (v := x) fun h => hx (by simpa using h 1)
  exact (H.pr_mono vanishes).trans (hH β fun zero => by simp [zero] at one)

omit [Fintype X] in
/-- On every other line the character sums to zero. -/
theorem cex_sum_line (H : Law X) (ψ : AddChar X ℂ) :
    H.cex (fun h => ∑ t : F, ψ (t • h)) = (Fintype.card F * H.pr fun h => ∀ t : F, ψ (t • h) = 1 : ℝ) := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.cex_ofReal]
  refine H.cex_congr fun h => ?_
  let line : AddChar F ℂ := ψ.compAddMonoidHom ((smulAddHom F X).flip h)
  split_ifs with constant
  · simp [constant]
  · simpa [line] using AddChar.sum_eq_zero_of_ne_one (ψ := line) (mt AddChar.eq_one_iff.1 constant)

omit [Fintype X] in
/-- Lemma 5.4(a): a random multiple of an evading direction has small bias. For a sub-multiset, apply `Evading.cond` first. -/
theorem EvadingLinear.bias_multiple (hH : EvadingLinear F H η) :
    BiasAtMost (((unif F).prod H).map fun p => p.1 • p.2) η := fun ψ hψ => by
  have mean : (((unif F).prod H).map fun p => p.1 • p.2).charFun ψ = (H.pr fun h => ∀ t : F, ψ (t • h) = 1 : ℝ) := by
    simp only [Law.charFun_map, Law.prod, Law.cex_bind, Law.cex_map]
    rw [cex_unif, ← Law.cex_sum, cex_sum_line]
    push_cast
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [mean, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H.pr_nonneg _)]
  exact hH.pr_constant_le hψ

omit [Fintype X] in
/-- Lemma 5.4(b): so does its multiple by a uniformly random nonzero scalar. -/
theorem EvadingLinear.bias_nonzero_multiple (hH : EvadingLinear F H η) (hη : 1 / (Fintype.card F - 1) ≤ η) {τ : Law F}
    (zero : τ.mass 0 = 0) (nonzero : ∀ t ≠ 0, τ.mass t = 1 / (Fintype.card F - 1)) :
    BiasAtMost ((H.prod τ).map fun p => p.2 • p.1) η := fun ψ hψ => by
  classical
  have on_line (h : X) : τ.cex (fun t => ψ (t • h)) = (1 / (Fintype.card F - 1) : ℝ) * (∑ t : F, ψ (t • h) - 1) := by
    rw [Law.cex_eq_sum_mass, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), zero,
      Finset.sum_congr rfl fun t ht => by rw [nonzero t (Finset.ne_of_mem_erase ht)], ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
    simp
  have mean : ((H.prod τ).map fun p => p.2 • p.1).charFun ψ =
      ((Fintype.card F * H.pr (fun h => ∀ t : F, ψ (t • h) = 1) - 1) / (Fintype.card F - 1) : ℝ) := by
    simp only [Law.charFun_map, Law.prod, Law.cex_bind, Law.cex_map, on_line]
    rw [Law.cex_const_mul, Law.cex_sub, cex_sum_line, Law.cex_const]
    push_cast
    ring
  have pos : (0 : ℝ) < Fintype.card F - 1 := sub_pos.2 (by exact_mod_cast Fintype.one_lt_card)
  have lower := mul_nonneg (Nat.cast_nonneg (Fintype.card F)) (H.pr_nonneg fun h => ∀ t : F, ψ (t • h) = 1)
  have upper := mul_le_mul_of_nonneg_right (hH.pr_constant_le hψ) pos.le
  rw [div_le_iff₀ pos] at hη
  rw [mean, Complex.norm_real, Real.norm_eq_abs, abs_le, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith [H.pr_le_one fun h => ∀ t : F, ψ (t • h) = 1]

theorem evadingDirectionsMix : EvadingDirectionsMix := by
  intro F X _ _ _ _ _ H η hη hH S
  classical
  have mixing := (EvadingLinear.bias_multiple hH).ex_mul_le hη fun x => if x ∈ S then 1 else 0
  rw [Law.variance_indicator, ← Law.pr_eq] at mixing
  refine le_trans (le_of_eq ?_) mixing
  rw [Law.pr_prod]
  refine Law.ex_congr _ fun x => ?_
  by_cases hx : x ∈ S <;> simp [hx, average, Law.pr_eq]

end DeterminantPCP
