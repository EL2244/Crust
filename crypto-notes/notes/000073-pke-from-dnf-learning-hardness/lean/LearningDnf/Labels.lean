import LearningDnf.Labels.Draws
import LearningDnf.Labels.HardCore
import LearningDnf.Learning.Translation

/-! # Labels that look random (Sections 2.1 and 8.1)

Hardness of learning says only that each small learner is sometimes wrong on some formula. Boosting and the minimax
theorem turn this into one way of drawing a formula and its points whose labels look like coin tosses to all small
circuits. About half of the labels are then 1, so some term of the formula often holds, and such a term is short.

The boosting algorithm is simpler than the paper's. It estimates nothing and tests no hypothesis: it is analyzed in
expectation, and it stops after a random number of rounds. In return it may multiply the probability of a point by O(N L),
where the paper has 4N. -/

noncomputable section
namespace LearningDnf
open Pke Filter Terms

variable {m L S : ℕ}

section
variable {C : Set (Point (2 ^ m) → Bool)} {C' : Class (2 ^ m)} (sub : ∀ f ∈ C, C' (overF2 f))
include sub

/-- **Lemma 8.1, for uniform points.** -/
theorem labels_of_uniform (hard : ¬Learnable C (uniformOnly _) S) (pos : 0 < m) (m_le : m ≤ L) (size : 2 ^ (300 * L) ≤ S) :
    ∃ d : HardLabels C' L, d.Smooth (4 * 2 ^ m * (2 * L + 1)) := by
  obtain ⟨d, smooth⟩ := HardCore.exists_hard_labels (C := C') (𝒯 := fun τ => ∃ f, C' f ∧ τ = .uniform f)
    (fun A learns => hard (A.learns_uniform fun f mem => learns _ ⟨_, sub f mem, rfl⟩)) (fun _ ⟨_, mem, eq⟩ => eq ▸ mem)
    m.two_pow_pos (by omega) (Nat.pow_le_pow_right two_pos m_le) size
  refine ⟨d, fun ω x => ?_⟩
  obtain ⟨_, ⟨f, -, rfl⟩, -, bounded⟩ := smooth ω
  have uniform : (Pke.law (Target.uniform f).point).pr (· = x) = 1 / 2 ^ 2 ^ m := (Pke.pr_unif_eq x).trans (by simp)
  exact (bounded (· = x)).trans_eq (by rw [uniform, mul_one_div])

/-- **Lemma 8.1, for arbitrary points.** -/
theorem labels_of_all (hard : ¬Learnable C (allDistributions _) S) (pos : 0 < m) (m_le : m ≤ L) (size : 2 ^ (300 * L) ≤ S) :
    Nonempty (HardLabels C' L) :=
  (HardCore.exists_hard_labels (C := C') (𝒯 := fun τ => C' τ.f)
    (fun A learns => hard (A.learns_all fun f mem _ _ => learns _ (sub f mem)))
    (fun _ mem => mem) m.two_pow_pos (by omega) (Nat.pow_le_pow_right two_pos m_le) size).nonempty

end

/-! ## For all large N -/

theorem two_pow_le_size {k : ℕ} {e : ℝ} (h : k ≤ m * e) : 2 ^ k ≤ ⌊((2 : ℝ) ^ m) ^ e⌋₊ := by
  refine Nat.le_floor ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h

/-- The level m^γ is at least m, and far below the size of the learners. -/
theorem level_fits {ε γ : ℝ} (one_lt : 1 < γ) (γ_lt : γ < 1 + ε) : ∀ᶠ m : ℕ in atTop,
    4 ≤ m ∧ m ≤ ⌊(m : ℝ) ^ γ⌋₊ ∧ 2 ^ (300 * ⌊(m : ℝ) ^ γ⌋₊) ≤ ⌊((2 : ℝ) ^ m) ^ (m : ℝ) ^ ε⌋₊ := by
  filter_upwards [eventually_ge_atTop 4, UpExp.id.eventually_le (lowExp_floor_rpow (by linarith)) one_lt,
    eventually_mul_rpow_le 300 γ_lt] with m four m_le below
  refine ⟨four, m_le, two_pow_le_size ?_⟩
  rw [Real.rpow_one_add' m.cast_nonneg (by linarith)] at below
  push_cast
  linarith [Nat.floor_le (Real.rpow_nonneg m.cast_nonneg γ)]

/-- The hypothesis of Theorem 1.1 gives draws whose points are not far from uniform. -/
theorem smooth_draws {ε γ : ℝ} (hard : HardToLearn dnfs uniformOnly fun m => (m : ℝ) ^ ε) (one_lt : 1 < γ)
    (γ_lt : γ < 1 + ε) : SmoothDraws γ := by
  have level := upExp_floor_rpow (β := γ) (by linarith)
  have mild : ∀ᶠ m : ℕ in atTop, 4 * (2 * ⌊(m : ℝ) ^ γ⌋₊ + 1) ≤ 2 ^ m := by growth
  filter_upwards [hard, level_fits one_lt γ_lt, mild] with m hard fits mild
  obtain ⟨four, m_le, size⟩ := fits
  obtain ⟨d, smooth⟩ := labels_of_uniform (fun _ => isDnf_overF2) hard (by omega) m_le size
  have smooth : d.Smooth (4 ^ m) := fun ω x => (smooth ω x).trans <| div_le_div_of_nonneg_right
    (Nat.cast_le.2 (by rw [show 4 ^ m = 2 ^ m * 2 ^ m from Nat.mul_pow 2 2 m]; nlinarith)) (by positivity)
  obtain ⟨d', same⟩ := draw_of_labels d (by omega) (by omega) fun ω =>
    let ⟨F, few, or⟩ := d.mem ω
    ⟨F, few, or, fun _ _ => short_of_smooth (smooth ω) four⟩
  exact ⟨d', same _ smooth⟩

/-- The hypothesis of Theorem 4.1 gives draws. -/
theorem draws {ε γ : ℝ} (hard : HardToLearn narrowDnfs allDistributions fun m => (m : ℝ) ^ ε) (one_lt : 1 < γ)
    (γ_lt : γ < 1 + ε) : Draws γ := by
  filter_upwards [hard, level_fits one_lt γ_lt] with m hard fits
  obtain ⟨four, m_le, size⟩ := fits
  obtain ⟨d⟩ := labels_of_all (fun _ => isNarrowDnf_overF2) hard (by omega) m_le size
  obtain ⟨d', -⟩ := draw_of_labels d (by omega) (by omega) fun ω =>
    let ⟨F, few, narrow, or⟩ := d.mem ω
    ⟨F, few, or, fun T mem _ => short_of_length_le (by simpa only [Nat.log_pow one_lt_two] using narrow T mem)⟩
  exact ⟨d'⟩

/-- The hypothesis of Theorem 4.2 gives juntas whose labels look random. -/
theorem hard_juntas {δ : ℝ} (pos : 0 < δ)
    (hard : {K : ℕ | HardToLearn (juntas K) allDistributions fun _ => (K : ℝ) ^ δ}.Infinite) : HardJuntas (δ / 2) := by
  refine ((Nat.frequently_atTop_iff_infinite.2 hard).and_eventually ((lowExp_floor_rpow (half_pos pos).le).eventually_pos.and
    (eventually_mul_rpow_le 300 (half_lt_self pos)))).mono fun K ⟨hard, positive, below⟩ => ?_
  filter_upwards [hard, eventually_ge_atTop 1] with m hard m_pos
  refine labels_of_all (fun _ => isJunta_overF2) hard m_pos (Nat.le_mul_of_pos_left m positive) (two_pow_le_size ?_)
  have : 300 * ⌊(K : ℝ) ^ (δ / 2)⌋₊ ≤ (K : ℝ) ^ δ := by linarith [Nat.floor_le (Real.rpow_nonneg K.cast_nonneg (δ / 2))]
  push_cast
  linarith [mul_le_mul_of_nonneg_left this m.cast_nonneg]

end LearningDnf
