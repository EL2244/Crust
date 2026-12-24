import EarlyWarning.Background.RandomLists

/-! # A sufficient condition for being monotone -/

noncomputable section
namespace EarlyWarning

variable {Ω Setup Input Output : Type} [Finite Ω] [Nonempty Ω]

/-- An attack that does equally well for all good `ρ` is monotone, where `2 ^ (-a)` is the probability that `ρ` is good. -/
theorem Problem.isMonotone_of_good {P : Problem Ω Setup Input Output} {A : Input → Output} {s a d : ℝ} (good : Setup → Prop)
    (S : Setup → Set (List Ω)) (closed : ∀ ρ, DownwardClosed (S ρ)) (dense : ∀ ρ, density (S ρ) t = d)
    (solves : ∀ ρ, good ρ → ∀ x ∈ S ρ, P.Solves A ρ x) (hs : 2 ^ (-s) ≤ d) (ha : 2 ^ (-a) ≤ P.setup.pr good) :
    P.IsMonotone A (s + a) a := by
  classical
  have nonneg {x : ℝ} (h : (2 : ℝ) ^ (-x) ≤ 1) : 0 ≤ x := by
    rw [← Real.rpow_zero 2, Real.rpow_le_rpow_left_iff one_lt_two] at h
    linarith
  have d_pos : 0 < d := (Real.rpow_pos_of_pos two_pos _).trans_le hs
  have good_pos : 0 < P.setup.pr good := (Real.rpow_pos_of_pos two_pos _).trans_le ha
  have density_eq (ρ) : density {x | good ρ ∧ x ∈ S ρ} t = if good ρ then d else 0 := by
    split_ifs with h <;> simp [density, h, ← dense ρ]
  obtain ⟨ρ₀⟩ := P.setup.nonempty
  refine ⟨nonneg (ha.trans (Law.pr_le_one _ _)), le_add_of_nonneg_left (nonneg (hs.trans (dense ρ₀ ▸ Law.pr_le_one _ _))),
    fun ρ => {x | good ρ ∧ x ∈ S ρ}, fun ρ x hx y hy => ⟨hx.1, closed ρ x hx.2 y hy⟩, fun ρ x hx => solves ρ hx.1 x hx.2, ?_⟩
  simp only [density_eq, Law.ex_ite, mul_zero, add_zero]
  constructor
  · rw [neg_add_rev, Real.rpow_add two_pos]
    gcongr
  · simp only [apply_ite fun μ : ℝ => μ / (P.setup.pr good * d) * Real.logb 2 (μ / (P.setup.pr good * d)), Law.ex_ite]
    rw [zero_div, zero_mul, mul_zero, add_zero, div_mul_cancel_right₀ d_pos.ne', mul_inv_cancel_left₀ good_pos.ne', Real.logb_inv]
    exact neg_le.1 ((Real.le_logb_iff_rpow_le one_lt_two good_pos).2 ha)

end EarlyWarning
