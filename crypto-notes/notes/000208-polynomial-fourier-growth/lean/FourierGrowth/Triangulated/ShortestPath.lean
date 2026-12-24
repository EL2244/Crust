import FourierGrowth.Triangulated.Stability
/-!
# The paper's path is the shortest (Definition 3.7)

The paper defines the mass by the Harder–Narasimhan path, in which the phases decrease, and we define it by the shortest
path. This file shows that the two agree (`mass_eq_of_hasTurningPath`). The main proof does not need it.

The idea is Cauchy's formula, by which the length of a convex curve is an integral of its reach in all directions. The
reach of an object is subadditive, so a Riemann sum for this integral is at most the length of *any* path.
-/
noncomputable section
namespace FourierGrowth.Stability
open CategoryTheory Limits Real Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Z : C → ℂ} (P : Stability Z) {b φ m τ : ℝ} {X E Y : C}

/-- `E` is built from semistable pieces of decreasing phase, whose arrows have the total length `m`. -/
inductive HasTurningPath : C → ℝ → Prop
  | zero {E : C} : IsZero E → HasTurningPath E 0
  | top {φ m : ℝ} {X E Y : C} : IsExtension X E Y → P.semistable φ X → P.within (Iio φ) Y → HasTurningPath Y m →
    HasTurningPath E (‖Z X‖ + m)

theorem exists_turningPath (E : C) : ∃ m, P.HasTurningPath E m := by
  induction E using P.induction_on_pieces with
  | zero E zero => exact ⟨0, .zero zero⟩
  | top φ X E Y t hX hY ih => exact ih.elim fun _ path => ⟨_, .top t hX hY path⟩

/-! ## The reach of an object -/

variable [IsTriangulated C]

/-- How far the pieces of phase above `b` lead to the left of the direction `b`. -/
def reach (b : ℝ) (E : C) : ℝ := across b (Z ((P.cuts.cut b).truncate E).choose)

theorem reach_eq (t : IsExtension X E Y) (hX : P.cuts.above b X) (hY : P.cuts.atMost b Y) :
    P.reach b E = across b (Z X) := by
  obtain ⟨Y', t', hX', hY'⟩ := ((P.cuts.cut b).truncate E).choose_spec
  exact congrArg _ (P.additive.congr ((P.cuts.cut b).truncationIso t' t hX' hY' hX hY))

theorem reach_of_atMost (low : P.cuts.atMost b E) : P.reach b E = 0 := by
  have zero := isZero_zero C
  rw [P.reach_eq (.zero_self E) (ExtClosed.zero _ zero) low, P.additive.eq_zero zero, map_zero]

theorem reach_of_above (high : P.cuts.above b E) : P.reach b E = across b (Z E) :=
  P.reach_eq (.self_zero E) high (ExtClosed.zero _ (isZero_zero C))

theorem reach_of_left_above (t : IsExtension X E Y) (hX : P.cuts.above b X) :
    P.reach b E = across b (Z X) + P.reach b Y := by
  obtain ⟨A, B, t', hA, hB⟩ := (P.cuts.cut b).truncate Y
  obtain ⟨U, tU, tB⟩ := t.regroup_left t'
  rw [P.reach_eq tB (ExtClosed.extension _ tU hX hA) hB, P.reach_eq t' hA hB, P.additive tU, map_add]

theorem reach_of_right_atMost (t : IsExtension X E Y) (hY : P.cuts.atMost b Y) : P.reach b E = P.reach b X := by
  obtain ⟨A, B, t', hA, hB⟩ := (P.cuts.cut b).truncate X
  obtain ⟨V, tA, tV⟩ := t'.regroup_right t
  rw [P.reach_eq tA hA (ExtClosed.extension _ tV hB hY), P.reach_eq t' hA hB]

/-- **The reach is subadditive.** The low part of `X` can only cancel some of the high part of `Y`, and what it cancels,
`J`, leads to the left. -/
theorem reach_extension (t : IsExtension X E Y) : P.reach b E ≤ P.reach b X + P.reach b Y := by
  obtain ⟨X₁, X₂, tX, hX₁, hX₂⟩ := (P.cuts.cut b).truncate X
  obtain ⟨Y₁, Y₂, tY, hY₁, hY₂⟩ := (P.cuts.cut b).truncate Y
  obtain ⟨V, t₁, tV⟩ := tX.regroup_right t
  obtain ⟨W, tW, t₂⟩ := tV.regroup_left tY
  obtain ⟨W₁, W₂, tW', hW₁, hW₂⟩ := (P.cuts.cut b).truncate W
  obtain ⟨J, tJ, tJ'⟩ := tW'.regroup_right tW.rotate
  have heart : P.cuts.Between b (b + π) J := ⟨(P.cuts.cut b).cone_high tJ hW₁ hY₁,
    ExtClosed.extension _ tJ' (P.cuts.atMost_mono hW₂ (by linarith [pi_pos])) (P.cuts.shift_atMost hX₂)⟩
  have left : 0 ≤ across b (Z J) := by
    by_cases zero : IsZero J
    · simp [P.additive.eq_zero zero]
    · exact (P.inSector (P.between_iff.1 heart) zero).across_nonneg Ioc_subset_Icc_self
  rw [P.reach_of_left_above t₁ hX₁, P.reach_of_right_atMost t₂ hY₂, P.reach_eq tW' hW₁ hW₂, P.reach_eq tX hX₁ hX₂,
    P.reach_eq tY hY₁ hY₂, P.additive tJ, map_add]
  linarith

/-- Nothing cancels when the phases decrease. -/
theorem reach_top (t : IsExtension X E Y) (hX : P.semistable φ X) (hY : P.within (Iio φ) Y) (b : ℝ) :
    P.reach b E = P.reach b X + P.reach b Y := by
  rcases le_or_gt φ b with le | lt
  · have low : P.cuts.atMost b Y := P.within_mono hY (Iio_subset_Iic le)
    rw [P.reach_of_right_atMost t low, P.reach_of_atMost low, add_zero]
  · have high : P.cuts.above b X := P.mem_within hX lt
    rw [P.reach_of_left_above t high, P.reach_of_above high]

/-! ## Cauchy's formula -/

/-- The Riemann sum for the length, over `k` sectors of angle 2τ that start at the direction `a`. -/
def cauchySum (τ a : ℝ) : ℕ → C → ℝ
  | 0, E => along a (Z E)
  | k + 1, E => cauchySum τ a k E + 2 * sin τ * P.reach (a + 2 * τ * k + τ) E

/-- For a single piece the sum telescopes, to the advance of its arrow in the nearest direction γ = a + 2τj. -/
theorem cauchySum_semistable (pos : 0 < τ) (a : ℝ) (k : ℕ) (piece : P.semistable φ E) :
    ∃ γ, P.cauchySum τ a k E = ‖Z E‖ * cos (φ - γ) ∧
      (a + 2 * τ * k - τ < φ → γ = a + 2 * τ * k) ∧ (a ≤ φ → φ ≤ a + 2 * τ * k + τ → |φ - γ| ≤ τ) := by
  have linear (ℓ : ℂ →ₗ[ℝ] ℝ) : ℓ (Z E) = ‖Z E‖ * ℓ (arrow φ) := (congrArg ℓ (P.charge_eq piece)).trans (map_smul ℓ _ _)
  induction k with
  | zero =>
    exact ⟨a, by rw [cauchySum, linear, along_arrow], by simp,
      fun lower upper => abs_le.2 ⟨by linarith, by push_cast at upper; linarith⟩⟩
  | succ k ih =>
    obtain ⟨γ, eq, last, near⟩ := ih
    push_cast
    rcases le_or_gt φ (a + 2 * τ * k + τ) with le | lt
    · exact ⟨γ, by rw [cauchySum, P.reach_of_atMost (P.mem_within piece le), eq]; ring, fun _ => by linarith,
        fun lower _ => near lower le⟩
    · refine ⟨_, ?_, fun _ => rfl, fun _ _ => abs_le.2 ⟨by linarith, by linarith⟩⟩
      rw [cauchySum, P.reach_of_above (P.mem_within piece lt), eq, linear, across_arrow, last (by linarith),
        show φ - (a + 2 * τ * k) = φ - (a + 2 * τ * k + τ) + τ by ring,
        show φ - (a + 2 * τ * (k + 1)) = φ - (a + 2 * τ * k + τ) - τ by ring]
      generalize φ - (a + 2 * τ * k + τ) = u
      rw [cos_add, cos_sub]
      ring

/-- The sum is at most the length of the shortest path. -/
theorem cauchySum_le_mass (pos : 0 < τ) (small : τ ≤ π) (a : ℝ) (k : ℕ) (E : C) : P.cauchySum τ a k E ≤ P.mass E := by
  refine P.le_mass _ (fun {X E Y} t => ?_) (fun φ E piece => ?_) E
  · induction k with
    | zero => simp only [cauchySum, P.additive t, map_add, le_refl]
    | succ k ih =>
      simp only [cauchySum]
      linarith [mul_le_mul_of_nonneg_left (P.reach_extension (b := a + 2 * τ * k + τ) t)
        (sin_nonneg_of_nonneg_of_le_pi pos.le small)]
  · obtain ⟨γ, eq, -⟩ := P.cauchySum_semistable pos a k piece
    exact eq.trans_le (mul_le_of_le_one_right (norm_nonneg _) (cos_le_one _))

/-- If the sectors cover all phases, then the sum is nearly the length of the paper's path. -/
theorem le_cauchySum (pos : 0 < τ) (small : τ ≤ π) (path : P.HasTurningPath E m) :
    ∃ lo hi : ℝ, ∀ a (k : ℕ), a ≤ lo → hi ≤ a + 2 * τ * k → m * cos τ ≤ P.cauchySum τ a k E := by
  induction path with
  | zero zero =>
    refine ⟨0, 0, fun a k _ _ => ?_⟩
    obtain ⟨γ, eq, -⟩ := P.cauchySum_semistable pos a k (ExtClosed.zero (P.semistable 0) zero)
    simp [eq, P.additive.eq_zero zero]
  | @top φ m X E Y t hX hY _ ih =>
    obtain ⟨lo, hi, ih⟩ := ih
    have sum (a k) : P.cauchySum τ a k E = P.cauchySum τ a k X + P.cauchySum τ a k Y := by
      induction k with
      | zero => simp only [cauchySum, P.additive t, map_add]
      | succ k ih => simp only [cauchySum, ih, P.reach_top t hX hY]; ring
    refine ⟨min lo φ, max hi φ, fun a k lower upper => ?_⟩
    rw [le_min_iff] at lower
    rw [max_le_iff] at upper
    obtain ⟨γ, eq, -, near⟩ := P.cauchySum_semistable pos a k hX
    have straight := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) small (near lower.2 (by linarith [upper.2]))
    rw [cos_abs] at straight
    linarith [sum a k, ih a k lower.1 upper.1, mul_le_mul_of_nonneg_left straight (norm_nonneg (Z X))]

/-- **Our mass is the paper's.** -/
theorem mass_eq_of_hasTurningPath (path : P.HasTurningPath E m) : P.mass E = m := by
  have upper : P.mass E ≤ m := by
    induction path with
    | zero zero => simp [P.mass_semistable (ExtClosed.zero (P.semistable 0) zero), P.additive.eq_zero zero]
    | top t hX _ _ ih => linarith [P.mass_extension t, P.mass_semistable hX]
  have nonneg := (P.mass_nonneg E).trans upper
  refine upper.antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨τ, pos, one, tiny⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (m + 1) ≤ ε := ⟨min 1 (ε / (m + 1)),
    lt_min one_pos (by positivity), min_le_left _ _, (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have small : τ ≤ π := by linarith [two_le_pi]
  obtain ⟨lo, hi, lower⟩ := P.le_cauchySum pos small path
  obtain ⟨k, covers⟩ := exists_nat_ge ((hi - lo) / (2 * τ))
  rw [div_le_iff₀ (by positivity)] at covers
  have straight : 1 - τ ≤ cos τ := by
    linarith [one_sub_sq_div_two_le_cos (x := τ), mul_le_of_le_one_right pos.le one]
  linarith [(lower lo k le_rfl (by linarith)).trans (P.cauchySum_le_mass pos small lo k E),
    mul_le_mul_of_nonneg_left straight nonneg]

end FourierGrowth.Stability
