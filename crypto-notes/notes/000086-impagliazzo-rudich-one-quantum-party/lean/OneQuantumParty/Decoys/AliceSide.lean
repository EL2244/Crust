import OneQuantumParty.Decoys.Entropy
import OneQuantumParty.Picture.Influence
import OneQuantumParty.Picture.Tests

/-!
# Alice's side

Alice's side consists of her memory and the unread part of her table. As in Section 4.2, and unlike the proof of
Lemma 8.2, we keep that part of the table in superposition. Her side then starts in a pure state, and its entropy can
serve as the potential in the decoy lemma. Reading a point raises the entropy by little more than a logarithmic multiple
of the point's influence.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Function Matrix Shared.Quantum
open scoped BigOperators ComplexOrder
variable {X Y Q α : Type} {R : Finset X} {w : (X → Y) → ℝ}

/-- `w G` is the likelihood, given the table `G`, of something that depends on `G` only through the points in `R`. -/
structure IsLikelihood (R : Finset X) (w : (X → Y) → ℝ) : Prop where
  nonneg : ∀ G, 0 ≤ w G
  dependsOn : DependsOn w R

theorem IsLikelihood.ex (μ : Law α) {w : α → (X → Y) → ℝ} (h : ∀ a, IsLikelihood R (w a)) :
    IsLikelihood R fun G => μ.ex (w · G) :=
  ⟨fun G => μ.ex_nonneg _ fun a => (h a).nonneg G, fun _ _ same => μ.ex_congr fun a => (h a).dependsOn same⟩

variable [Fintype X] [Fintype Y] [Nonempty Y]

/-- The mean of `φ` over a uniform table, weighted by `w`. -/
def weighted (w φ : (X → Y) → ℝ) : ℝ := (unif (X → Y)).ex fun G => w G * φ G

theorem IsLikelihood.weighted_nonneg [Fintype Q] (h : IsLikelihood R w) (U : (X → Y) → Ket Q) :
    0 ≤ weighted w fun G => normSq (U G) :=
  Law.ex_nonneg _ _ fun G => mul_nonneg (h.nonneg G) (normSq_nonneg _)

theorem ex_weighted (μ : Law α) (w : α → (X → Y) → ℝ) (φ : (X → Y) → ℝ) :
    (μ.ex fun a => weighted (w a) φ) = weighted (fun G => μ.ex (w · G)) φ := by
  simp only [weighted, ← Law.ex_mul_const]
  exact Law.ex_comm ..

variable [DecidableEq X]

/-- Under a likelihood, the unread part of the table is still uniform. -/
theorem IsLikelihood.weighted_piecewise (h : IsLikelihood R w) (φ : (X → Y) → ℝ) :
    (weighted w fun G => (unif (X → Y)).ex fun G' => φ (R.piecewise G G')) = weighted w φ := by
  simp only [weighted, ← Law.ex_const_mul, unif_fun]
  conv_rhs => rw [Law.iid, ← Law.pi_resample _ (· ∈ R)]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun G' => Law.ex_congr _ fun G =>
    congrArg (· * _) (h.dependsOn fun x hx => (R.piecewise_eq_of_mem G G' hx).symm)

/-- The vector ∑ |G⟩ ⊗ U G, scaled so that its squared length is `mass U`. -/
def superposition (U : (X → Y) → Ket Q) : Ket ((X → Y) × Q) :=
  fun z => (√(Fintype.card (X → Y) : ℝ)⁻¹ : ℝ) * U z.1 z.2

theorem exists_superposition (ψ : Ket ((X → Y) × Q)) : ∃ U, superposition U = ψ :=
  ⟨fun G i => ψ (G, i) / (√(Fintype.card (X → Y) : ℝ)⁻¹ : ℝ), funext fun z => mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))).ne')⟩

/-- The state of Alice's side when the points in `R` have been read, and their values have the likelihood `w`. The
registers of those points are left in the uniform superposition, so that the type does not change. -/
def side (U : (X → Y) → Ket Q) (R : Finset X) (w : (X → Y) → ℝ) : Op ((X → Y) × Q) :=
  averageState (unif (X → Y)) fun G =>
    w G • ketbra (superposition fun G' => U (R.piecewise G G')) (superposition fun G' => U (R.piecewise G G'))

variable [Fintype Q] (U : (X → Y) → Ket Q)

theorem normSq_superposition : normSq (superposition U) = mass U := by
  rw [normSq_eq_sum_fst, mass, ex_unif, sum_div]
  refine sum_congr rfl fun G _ => (normSq_smul _ (U G)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.2 (Nat.cast_nonneg _)), div_eq_inv_mul]

theorem expectation_side (M : Op ((X → Y) × Q)) (R : Finset X) (w : (X → Y) → ℝ) :
    expectation M (side U R w) = weighted w fun G => expectation M
      (ketbra (superposition fun G' => U (R.piecewise G G')) (superposition fun G' => U (R.piecewise G G'))) := by
  simp only [side, expectation_averageState, expectation_smul_right, weighted]

theorem posSemidef_side (h : IsLikelihood R w) : (side U R w).PosSemidef :=
  posSemidef_sum _ fun G _ => ((posSemidef_ketbra _).smul (h.nonneg G)).smul (Law.mass_nonneg _ _)

/-- A state is determined by its expectations. -/
theorem eq_of_expectation_eq {Z : Type} [Fintype Z] {ρ σ : Op Z} (h : ∀ M, expectation M ρ = expectation M σ) : ρ = σ :=
  ext_iff_trace_mul_left.2 fun M => Complex.ext (h M) (by simpa [expectation] using h (Complex.I • M))

variable [DecidableEq Y] [DecidableEq Q]

theorem trace_side (h : IsLikelihood R w) : (side U R w).trace.re = weighted w fun G => normSq (U G) := by
  rw [← expectation_one_left, expectation_side, ← h.weighted_piecewise fun G => normSq (U G)]
  simp only [expectation_one_left, trace_ketbra_self, Complex.ofReal_re, normSq_superposition, mass]

theorem averageState_side (μ : Law α) (R : Finset X) (w : α → (X → Y) → ℝ) :
    (averageState μ fun a => side U R (w a)) = side U R fun G => μ.ex (w · G) :=
  eq_of_expectation_eq fun M => by simp only [expectation_averageState _ μ, expectation_side, ex_weighted]

/-- Before anything is read, Alice's side is pure. -/
theorem entropy_side_empty : entropy (side U ∅ fun _ => 1) = 0 := by
  simp only [side, piecewise_empty, one_smul, averageState_const, entropy_ketbra]

/-! ## Reading one point -/

/-- The operator that keeps the part of a vector in which the value at `x` is `y`, and then resets that value. -/
def fixAt (x : X) (y : Y) : Op ((X → Y) × Q) := of fun z z' => if z' = (update z.1 x y, z.2) then 1 else 0

omit [Nonempty Y] in
theorem fixAt_mulVec (x : X) (y : Y) : fixAt x y *ᵥ superposition U = superposition fun G => U (update G x y) := by
  funext z
  simp [fixAt, mulVec, dotProduct, superposition]

theorem ex_normSq_fixAt (x : X) (ψ : Ket ((X → Y) × Q)) :
    ((unif Y).ex fun y => normSq (fixAt x y *ᵥ ψ)) = normSq ψ := by
  obtain ⟨U, rfl⟩ := exists_superposition ψ
  simp only [fixAt_mulVec, normSq_superposition, mass]
  rw [Law.ex_comm, ex_resample x fun G => normSq (U G)]

/-- Reading `x` is the channel that applies `fixAt x y` for a uniform `y`. -/
theorem side_insert (h : IsLikelihood R w) {x : X} (unread : x ∉ R) :
    side U (insert x R) w = averageState (unif Y) fun y => fixAt x y * side U R w * (fixAt x y)ᴴ := by
  refine eq_of_expectation_eq fun M => ?_
  simp only [expectation_averageState _ (unif Y), expectation_conj, expectation_side]
  simp only [← expectation_conj, conj_ketbra, fixAt_mulVec, weighted]
  rw [Law.ex_comm, ← ex_resample x]
  refine Law.ex_congr _ fun G => Law.ex_congr _ fun y => ?_
  have tables (G' : X → Y) : (insert x R).piecewise (update G x y) G' = R.piecewise G (update G' x y) := by
    funext z
    by_cases hz : z = x <;> simp [Finset.piecewise, hz, unread]
  simp only [tables, h.dependsOn fun z hz => update_of_ne (ne_of_mem_of_not_mem hz unread) y G]

/-- **Reading a point costs little entropy** (compare Lemma 8.3). -/
theorem entropy_side_insert_le (h : IsLikelihood R w) {x : X} (unread : x ∉ R) {T : ℝ} (hT : 0 < T) :
    entropy (side U (insert x R) w) ≤ entropy (side U R w) +
      Real.log (T * Fintype.card Y) * (weighted w fun G => normSq (U G - meanAt x U G)) +
      (weighted w fun G => normSq (U G)) / T := by
  let mean : Op ((X → Y) × Q) := 𝔼 y, fixAt x y
  have centered : ∑ y, (fixAt x y - mean) = 0 := Fintype.sum_balance (fixAt x)
  have deviation (y : Y) (V : (X → Y) → Ket Q) :
      (fixAt x y - mean) *ᵥ superposition V = superposition fun G => V (update G x y) - meanAt x V (update G x y) := by
    simp only [mean, meanAt, Finset.expect, sub_mulVec, smul_mulVec, sum_mulVec, fixAt_mulVec]
    funext z
    simp [superposition, Finset.sum_apply, ← Finset.mul_sum, mul_sub]
  have tables (G G' : X → Y) (y : Y) : R.piecewise G (update G' x y) = update (R.piecewise G G') x y := by
    funext z
    by_cases hz : z = x <;> simp [Finset.piecewise, hz, unread]
  have spread : ((unif Y).ex fun y => ((fixAt x y - mean) * side U R w * (fixAt x y - mean)ᴴ).trace.re) =
      weighted w fun G => normSq (U G - meanAt x U G) := by
    rw [← h.weighted_piecewise fun G => normSq (U G - meanAt x U G)]
    simp only [← expectation_one_left, expectation_conj, expectation_side]
    simp only [← expectation_conj, conj_ketbra, deviation, expectation_one_left, trace_ketbra_self, Complex.ofReal_re,
      normSq_superposition, mass, weighted]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun G => ?_
    rw [Law.ex_const_mul, Law.ex_comm]
    conv_rhs => rw [← ex_resample x]
    simp only [meanAt, tables]
  rw [side_insert U h unread, ← spread, ← trace_side U h]
  exact entropy_average_le centered (ex_normSq_fixAt x) (posSemidef_side U h) hT

/-! ## Tests on Alice's side -/

omit [DecidableEq Q] in
/-- A measurement that is controlled by the table does not see that the table is in superposition. -/
theorem expectation_controlled_superposition (M : (X → Y) → Op Q) :
    expectation (controlled M) (ketbra (superposition U) (superposition U)) =
      (unif (X → Y)).ex fun G => expectation (M G) (ketbra (U G) (U G)) := by
  rw [expectation_controlled, ex_unif, sum_div]
  refine sum_congr rfl fun G _ => ?_
  rw [div_eq_inv_mul, ← expectation_smul_right, ← Real.mul_self_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]
  congr 1
  ext i j
  simp only [branch_apply, ketbra_apply, superposition, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Pinsker's inequality, for tests that depend on `a` and on the unread part of the table. -/
theorem pinsker_side {ν ν' : Law α} {w : α → (X → Y) → ℝ} (h : ∀ a, IsLikelihood R (w a))
    (marginal : ∀ φ, (ν.ex fun a => weighted (w a) fun G => normSq (U G)) * ν'.ex φ =
      ν.ex fun a => (weighted (w a) fun G => normSq (U G)) * φ a)
    {f : α → (X → Y) → Ket Q → ℝ} (tests : ∀ a G, IsTest (f a G)) (unread : ∀ a G G', f a (R.piecewise G G') = f a G')
    {γ : ℝ} (hγ : 0 < γ) :
    (ν.ex fun a => weighted (w a) fun G => f a G (U G)) ≤
      (ν'.ex fun a => weighted (fun G => ν.ex (w · G)) fun G => f a G (U G)) +
      γ * (weighted (fun G => ν.ex (w · G)) fun G => normSq (U G)) + (holevo ν fun a => side U R (w a)) / (2 * γ) := by
  choose M hM using fun a G => (tests a G).observable
  have bounded (a : α) (ψ : Ket ((X → Y) × Q)) : |expectation (controlled (M a)) (ketbra ψ ψ)| ≤ normSq ψ := by
    simp only [expectation_controlled, branch_ketbra, ← hM, normSq_eq_sum_fst ψ]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G _ => (tests a G).bounded _)
  have value {w : (X → Y) → ℝ} (h : IsLikelihood R w) (a : α) :
      expectation (controlled (M a)) (side U R w) = weighted w fun G => f a G (U G) := by
    rw [expectation_side, ← h.weighted_piecewise fun G => f a G (U G)]
    simp only [expectation_controlled_superposition, ← hM, unread]
  have := pinsker (ν := ν) (ν' := ν') (fun a => posSemidef_side U (h a))
    (by simpa only [trace_side U (h _)] using marginal) bounded hγ
  simpa only [averageState_side, value (h _), value (IsLikelihood.ex ν h), trace_side U (h _), ex_weighted] using this

end OneQuantumParty.Decoys
