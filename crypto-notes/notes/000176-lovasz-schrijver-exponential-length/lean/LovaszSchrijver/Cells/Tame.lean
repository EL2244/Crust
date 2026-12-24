import LovaszSchrijver.Cells.System

/-!
# Tame pairs of random variables

Reweight the joint law of two random variables by a product `u * v`, without increasing either marginal. The pair is tame
if the new density `u * v` then has a light tail. This is a symmetric form of `FewSpikes`, so that one proof, in
`Cells/ThreeLines`, serves for rows and for columns.
-/

noncomputable section

namespace LSLowerBound
variable {α β α' β' : Type}

/-- Multiplying `μ` by the density `w` makes no value of `X` more likely. -/
def MarginalShrinks (μ : Law α) (w : α → ℝ) (X : α → β) : Prop :=
  ∀ g : β → ℝ, (∀ b, 0 ≤ g b) → (μ.ex fun a => g (X a) * w a) ≤ μ.ex fun a => g (X a)

/-- If neither marginal grows when `μ` is multiplied by `u * v`, then the set where `u * v` exceeds `T¹¹` gets mass at most
`7 / T`. -/
def Tame (μ : Law (α × β)) : Prop :=
  ∀ (u : α → ℝ) (v : β → ℝ), (∀ a, 0 ≤ u a) → (∀ b, 0 ≤ v b) →
    MarginalShrinks μ (fun p => u p.1 * v p.2) Prod.fst → MarginalShrinks μ (fun p => u p.1 * v p.2) Prod.snd →
    ∀ T : ℝ, 0 < T → (μ.ex fun p => if T ^ 11 < u p.1 * v p.2 then u p.1 * v p.2 else 0) ≤ 7 / T

theorem Tame.swap {μ : Law (α × β)} (h : Tame μ) : Tame (μ.map fun p => (p.2, p.1)) := by
  intro u v hu hv
  simp only [MarginalShrinks, Law.ex_map, mul_comm (u _) (v _)]
  exact fun first second => h v u hv hu second first

/-- The values of the two variables may be renamed. -/
theorem Tame.map {μ : Law (α × β)} (h : Tame μ) (F : α ≃ α') (G : β ≃ β') : Tame (μ.map fun p => (F p.1, G p.2)) := by
  intro u v hu hv
  simp only [MarginalShrinks, Law.ex_map]
  intro first second
  refine h (fun a => u (F a)) (fun b => v (G b)) (fun _ => hu _) (fun _ => hv _) (fun g hg => ?_) fun g hg => ?_
  · simpa using first (fun a => g (F.symm a)) fun _ => hg _
  · simpa using second (fun b => g (G.symm b)) fun _ => hg _

variable {Ω Y : Type} [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y] {cell : Ω → Law Y}

/-- Only the zero function is balanced with a constant below 1. -/
theorem Balanced.one_le {M : ℝ} {v : Y → ℝ} (balanced : Balanced (law cell) M v) (hv : ∀ y, 0 ≤ v y)
    (unbiased : ∀ f, ((unif Ω).ex fun ω => (cell ω).ex f) = (unif Y).ex f) {y : Y} (pos : 0 < v y) : 1 ≤ M := by
  have mean_pos : 0 < (unif Y).ex v :=
    (mul_pos (Law.mass_pos (mem_support_unif y)) pos).trans_le (Law.mass_mul_le_ex _ hv y)
  have : (unif Y).ex v ≤ M * (unif Y).ex v := by
    refine le_trans ?_ (balanced v hv)
    rw [← unbiased, ex_law]
    refine Law.ex_mono _ fun ω => ?_
    rcases ((cell ω).ex_nonneg v hv).eq_or_lt with zero | pos
    · simp [← zero]
    · simpa only [le_div_iff₀ pos, sq] using (cell ω).ex_sq_le v
  nlinarith

/-- If a frame and an element of its cell are a tame pair, then balanced functions have few spikes. The factor `u` is the
reciprocal of `M` times the mean of `v` on the cell. -/
theorem Tame.fewSpikes {μ : Law (Ω × Y)} (h : Tame μ)
    (joint : ∀ φ, μ.ex φ = (unif Ω).ex fun ω => (cell ω).ex fun y => φ (ω, y))
    (unbiased : ∀ f, ((unif Ω).ex fun ω => (cell ω).ex f) = (unif Y).ex f) : FewSpikes (law cell) := by
  intro v M T hv hM hT balanced
  have mean_nonneg (ω) : 0 ≤ (cell ω).ex v := Law.ex_nonneg _ _ hv
  obtain ⟨u, hu⟩ : ∃ u : Ω → ℝ, ∀ ω, u ω = M⁻¹ / (cell ω).ex v := ⟨_, fun _ => rfl⟩
  have frames : MarginalShrinks μ (fun p => u p.1 * v p.2) Prod.fst := fun g hg => by
    simp only [joint, Law.ex_const_mul, Law.ex_const]
    refine Law.ex_mono _ fun ω => mul_le_of_le_one_right (hg ω) ?_
    rcases (mean_nonneg ω).eq_or_lt with zero | pos
    · simp [← zero]
    obtain ⟨y, hy⟩ := (cell ω).exists_ex_le v
    rw [hu, div_mul_cancel₀ _ pos.ne']
    exact inv_le_one_of_one_le₀ (balanced.one_le hv unbiased (pos.trans_le hy))
  have elements : MarginalShrinks μ (fun p => u p.1 * v p.2) Prod.snd := fun g hg => by
    have step (ω y) : g y * (u ω * v y) = v y * g y / (cell ω).ex v / M := by rw [hu]; ring
    simp only [joint, unbiased, step, Law.ex_div_const]
    exact (div_le_iff₀' hM).2 (balanced g hg)
  have tail := h u v (fun ω => by have := mean_nonneg ω; rw [hu]; positivity) hv frames elements T hT
  rw [show 7 * M / T = M * (7 / T) by ring]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left tail hM.le)
  rw [ex_law, joint, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun ω => ?_
  rw [spikes, ← Law.ex_div_const, ← Law.ex_const_mul _ M]
  refine Law.ex_congr _ fun y => ?_
  rcases (mean_nonneg ω).eq_or_lt with zero | pos
  · simp [hu, ← zero]
  have ratio : u ω * v y = v y / (M * (cell ω).ex v) := by rw [hu]; field_simp
  simp only [ratio, lt_div_iff₀ (mul_pos hM pos), ← mul_assoc, mul_comm (T ^ 11) M]
  split_ifs
  · field_simp
  · simp

end LSLowerBound
