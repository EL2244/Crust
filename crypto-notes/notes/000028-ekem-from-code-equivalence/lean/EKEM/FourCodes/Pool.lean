import EKEM.FourCodes.Flag

/-! # Resampling one instance is almost as good as drawing a new one (Lemma 12.3)

Let `Z` be a uniform self-dual code in `M ⊕ T`. Up to an isometry of `T` it is determined by its part `Z_M` in `M`.
Removing `D` hyperbolic planes from `T` adds `D` dimensions to that part, and by Lemma 12.2 these hide almost all that
`Z` says about the result. -/

noncomputable section
namespace EKEM
open Module Submodule QuadraticSpace Flag

variable {M T T' W : Type} [AddCommGroup M] [Module F M] [QuadraticSpace F M] [Finite M]
  [AddCommGroup T] [Module F T] [QuadraticSpace F T] [Finite T]
  [AddCommGroup T'] [Module F T'] [QuadraticSpace F T'] [Finite T'] [AddCommGroup W] [Module F W] [Finite W]

/-- **Lemma 9.1(a).** Two self-dual codes with the same part in `M` differ by an isometry of `T`. -/
theorem exists_isometry_of_same_part {Z Z' : Submodule F (M × T)} (hZ : Z.SelfDual) (hZ' : Z'.SelfDual)
    (same : ∀ m, (m, 0) ∈ Z ↔ (m, 0) ∈ Z') : ∃ γ : Isometries T, Orthogonal.prod (1 : Isometries M) γ • Z = Z' := by
  obtain ⟨g, fixed, rfl⟩ := exists_smul_eq_of_inf_eq (M := LinearMap.range (.inl F M T)) hZ hZ'
    (Submodule.ext fun _ => and_congr_left (by rintro ⟨m, rfl⟩; exact same m))
  have fixed (m : M) : g (m, 0) = (m, 0) := fixed _ ⟨m, rfl⟩
  have stays (t : T) : (g (0, t)).1 = 0 :=
    nondegenerate _ fun m => by simpa [-Orthogonal.form_map, fixed, form_prod] using g.form_map (0, t) (m, 0)
  refine ⟨.of (.snd F M T ∘ₗ g.linear ∘ₗ .inr F M T) fun s t => ?_, congrArg (· • Z) (Orthogonal.ext fun ⟨m, t⟩ => ?_)⟩
  · simpa [-Orthogonal.form_map, stays, form_prod] using g.form_map (0, s) (0, t)
  · have : g (m, t) = g (m, 0) + g (0, t) := by rw [← map_add]; simp
    simp [this, fixed, Prod.ext_iff, stays]

namespace Pool

/-- The part `Z_M`. -/
abbrev part (Z : Submodule F (M × T)) : Submodule F M := Z.comap (.inl F M T)

/-- The average of a function over the isometries of `T`. -/
def average (Φ : Submodule F (M × T) → ℝ) (Z : Submodule F (M × T)) : ℝ :=
  (unif (Isometries T)).ex fun γ => Φ (Orthogonal.prod (1 : Isometries M) γ • Z)

/-- The average is a function of the part. -/
theorem exists_average_eq {Φ : Submodule F (M × T) → ℝ} (hΦ : ∀ Z, Φ Z ∈ Set.Icc 0 1) :
    ∃ f : Submodule F M → ℝ, (∀ X, f X ∈ Set.Icc 0 1) ∧ ∀ Z : Submodule F _, Z.SelfDual → f (part Z) = average Φ Z := by
  refine ⟨fun X => average Φ (Classical.epsilon fun Z => Z.SelfDual ∧ part Z = X),
    fun X => ⟨Law.ex_nonneg _ _ fun _ => (hΦ _).1, Law.ex_le_const _ fun _ => (hΦ _).2⟩, fun Z hZ => ?_⟩
  obtain ⟨hZ', same⟩ := Classical.epsilon_spec (p := fun Z' : Submodule F (M × T) => Z'.SelfDual ∧ part Z' = part Z)
    ⟨Z, hZ, rfl⟩
  obtain ⟨γ, eq⟩ := exists_isometry_of_same_part hZ hZ' (SetLike.ext_iff.1 same.symm)
  simp only [← eq, average, ← mul_smul, Orthogonal.prod_mul_prod, mul_one]
  exact ex_unif_comp (law_mul_right γ) fun γ => Φ (Orthogonal.prod (1 : Isometries M) γ • Z)

theorem ex_mul_smul (γ : Isometries T) (h : Submodule F M → ℝ) (Φ : Submodule F (M × T) → ℝ) :
    ((randomSelfDual (M × T)).ex fun Z => h (part Z) * Φ (Orthogonal.prod (1 : Isometries M) γ • Z)) =
      (randomSelfDual (M × T)).ex fun Z => h (part Z) * Φ Z := by
  refine Eq.trans (Law.ex_congr _ fun Z => ?_) (invariant_randomSelfDual (Orthogonal.prod (1 : Isometries M) γ) _)
  congr 2
  ext m
  simp [Orthogonal.mem_smul]

theorem ex_mul_average (h : Submodule F M → ℝ) (Φ : Submodule F (M × T) → ℝ) :
    ((randomSelfDual (M × T)).ex fun Z => h (part Z) * average Φ Z) =
      (randomSelfDual (M × T)).ex fun Z => h (part Z) * Φ Z := by
  simp only [average, ← Law.ex_const_mul]
  rw [Law.ex_comm]
  simp only [ex_mul_smul, Law.ex_const]

/-- An isometry of what is left of `T` comes from one of `T`, so averaging over these changes nothing either. -/
theorem ex_mul_average_red {j : T' × W →ₗ[F] T} (frame : IsFrame j) (h : Submodule F M → ℝ)
    (Φ : Submodule F (M × T') → ℝ) :
    ((randomSelfDual (M × T)).ex fun Z => h (part Z) * average Φ (red (widen M j) Z)) =
      (randomSelfDual (M × T)).ex fun Z => h (part Z) * Φ (red (widen M j) Z) := by
  simp only [average, ← Law.ex_const_mul]
  rw [Law.ex_comm]
  refine (Law.ex_congr _ fun γ' => ?_).trans (Law.ex_const ..)
  obtain ⟨γ, lift⟩ := witt (e' := j ∘ₗ γ'⁻¹.linear.prodMap .id) frame.injective
    (frame.injective.comp (γ'⁻¹.injective.prodMap Function.injective_id)) (by simp [frame.form_eq])
  refine Eq.trans (Law.ex_congr _ fun Z => ?_) (ex_mul_smul γ⁻¹ h fun Z => Φ (red (widen M j) Z))
  congr 2
  ext x
  simp [Orthogonal.mem_smul, mem_red, widen, lift]

end Pool
open Pool

/-- **Lemma 12.3.** -/
theorem resampling_concentrates [Split (M × T')] {j : T' × W →ₗ[F] T} (frame : IsFrame j) {a : ℕ} (large : 200 ≤ a)
    (dim : finrank F M = finrank F T + 2 * a) (room : 20 ≤ finrank F T') {Φ : Submodule F (M × T') → ℝ}
    (hΦ : ∀ Z, Φ Z ∈ Set.Icc 0 1) :
    let r := (randomSelfDual (M × T')).ex Φ
    ((randomSelfDual (M × T)).ex fun Z => (average (fun Z => Φ (red (widen M j) Z)) Z - r) ^ 2) ≤
      decay ^ finrank F W * r + 10 * (1 / 2 ^ 1000) := by
  intro r
  have wide := frame.widen (M := M)
  have := wide.split
  have sizes := frame.finrank_eq
  obtain ⟨f, hf, ef⟩ := exists_average_eq hΦ
  obtain ⟨h, hh, eh⟩ := exists_average_eq fun Z : Submodule F (M × T) => hΦ (red (widen M j) Z)
  let μ := randomSelfDual (M × T)
  have eh (Z) (hZ : Z ∈ μ.support) := eh Z (mem_support_randomSelfDual.1 hZ)
  -- The parts before and after the removal form a uniform flag.
  let π := μ.map fun Z => (part Z, part (red (widen M j) Z))
  have close : Close (1 / 2 ^ 1000 + 1 / 2 ^ 1000) π (randomFlag M a (finrank F W)) := by
    refine (close_randomFlag (by omega) (fun g φ => ?_) fun p hp => ?_).mono
      ((π.pr_le_add fun _ => not_and_or.1).trans (add_le_add ?_ ?_))
    · refine Eq.trans (μ.ex_congr fun Z => congrArg φ (Prod.ext ?_ ?_))
        (invariant_randomSelfDual (g.prod (1 : Isometries T)) fun Z => φ (part Z, part (red (widen M j) Z))) <;>
        ext m <;> simp [Orthogonal.mem_smul, mem_red, widen]
    · obtain ⟨Z, hZ, rfl⟩ := Law.mem_support_map.1 hp
      refine ⟨fun m hm => mem_red.2 ⟨0, by simpa [widen, Prod.mk_zero_zero] using hm⟩, fun x hx y hy => ?_⟩
      simpa [form_prod] using (wide.selfDual_red (mem_support_randomSelfDual.1 hZ)).form_eq_zero hy hx
    · exact pr_finrank_comap_ne LinearMap.inl_injective large (by rw [finrank_prod]; omega)
    · have := pr_finrank_comap_ne (e := .inl F M T') (d := a + finrank F W) LinearMap.inl_injective (by omega)
        (by rw [finrank_prod]; omega)
      rwa [← wide.map_red] at this
  -- On this flag, `h` is the conditional expectation of `f`, and both have mean `r`.
  have left (g : Submodule F M → ℝ) :
      (π.ex fun p => g p.1 * h p.1) = μ.ex fun Z => g (part Z) * Φ (red (widen M j) Z) :=
    (μ.ex_congr_support fun Z hZ => congrArg (_ * ·) (eh Z hZ)).trans (ex_mul_average g _)
  have right (g : Submodule F M → ℝ) :
      (π.ex fun p => g p.1 * f p.2) = μ.ex fun Z => g (part Z) * Φ (red (widen M j) Z) :=
    (μ.ex_congr_support fun Z hZ => congrArg (_ * ·) (ef _ (wide.selfDual_red (mem_support_randomSelfDual.1 hZ)))).trans
      (ex_mul_average_red frame g Φ)
  have mean : (μ.ex fun Z => Φ (red (widen M j) Z)) = r := congrArg (·.ex Φ) wide.map_red
  have meanh : (π.ex fun p => h p.1) = r := by simpa only [one_mul, mean] using left fun _ => 1
  have meanf : (π.ex fun p => f p.2) = r := by simpa only [one_mul, mean] using right fun _ => 1
  have second : (π.ex fun p => 2 * h p.1 * f p.2 - h p.1 ^ 2) = π.ex fun p => h p.1 ^ 2 := by
    simp only [Law.ex_sub, mul_assoc, Law.ex_const_mul, sq, left h, right h]
    ring
  have variance := π.variance_eq fun p => h p.1
  rw [Law.variance, meanh] at variance
  refine ((μ.ex_congr_support fun Z hZ => by rw [← eh Z hZ]; rfl).trans variance).trans_le ?_
  -- Now apply Lemma 12.2.
  have flag := ex_randomFlag_le (a := a) (d := finrank F W) (by omega) h hf
  have near := abs_le.1 (close.abs_ex_sub_le (φ := fun p => f p.2) (fun _ => (hf _).1) fun _ => (hf _).2)
  have near' := (abs_le.1 (close.abs_ex_sub_le_mul (φ := fun p => 2 * h p.1 * f p.2 - h p.1 ^ 2) (l := -1) (u := 1)
    (fun p => by nlinarith only [(hh p.1).1, (hh p.1).2, (hf p.2).1])
    fun p => by nlinarith only [sq_nonneg (h p.1 - f p.2), (hf p.2).1, (hf p.2).2])).2
  rw [second] at near'
  rw [meanf] at near
  have r₁ : r ≤ 1 := Law.ex_le_const _ fun _ => (hΦ _).2
  have r₀ : 0 ≤ r := Law.ex_nonneg _ _ fun _ => (hΦ _).1
  have s₁ := (randomFlag M a (finrank F W)).ex_le_const fun p => (hf p.2).2
  have s₀ := (randomFlag M a (finrank F W)).ex_nonneg _ fun p => (hf p.2).1
  have ε₀ := close.nonneg
  generalize (1 : ℝ) / 2 ^ 1000 = ε, ((randomFlag M a (finrank F W)).ex fun p => f p.2) = s at *
  have squares : s ^ 2 ≤ r ^ 2 + 4 * ε := by nlinarith only [near.1, r₀, r₁, s₀, s₁, ε₀]
  have linear : decay ^ finrank F W * s ≤ decay ^ finrank F W * r + 2 * ε := by
    nlinarith only [near.1, ε₀, decay_pow_le_one (d := finrank F W), pow_pos decay_pos (finrank F W)]
  linarith only [flag, near', squares, linear]

end EKEM
