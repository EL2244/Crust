import OneUnknown.Background.Elimination

/-!
# An error-free sample costs one unknown (Lemma 8.1)

The reduction adds `J` unknowns `t` whose values it chooses itself, and writes these values down as `J` exact equations.
A random change of basis makes the rows of these equations nearly uniform.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

variable {n J q : ℕ} [NeZero q] {ι : Type} [Fintype ι]

/-- The new unknowns, and then the old ones. -/
abbrev Unknowns (J n : ℕ) := Fin J ⊕ Fin n

/-- The change of basis `M`. -/
def basis (X : Matrix (Fin J) (Fin n) (ZMod q)) (Y : Matrix (Fin n) (Fin J) (ZMod q)) :
    Matrix (Unknowns J n) (Unknowns J n) (ZMod q) :=
  fromBlocks (1 + X * Y) X Y 1

def randomBasis (J n q : ℕ) [NeZero q] : Law (Matrix (Unknowns J n) (Unknowns J n) (ZMod q)) := do
  let X ← unif (Matrix (Fin J) (Fin n) (ZMod q))
  let Y ← unif (Matrix (Fin n) (Fin J) (ZMod q))
  pure (basis X Y)

/-- Add the unknowns `t` and the equations that give their values, all in the basis `M`. -/
def addExact (M : Matrix (Unknowns J n) (Unknowns J n) (ZMod q)) (x : Samples ι (Fin n) q) :
    Law (Samples ι (Unknowns J n) q × Samples (Fin J) (Unknowns J n) q) := do
  let P ← unif (Matrix ι (Fin J) (ZMod q))
  let t ← unif (Fin J → ZMod q)
  pure ((fromCols P x.1 * M, P *ᵥ t + x.2), (M.toRows₁, t))

theorem ex_fromCols (F : Matrix ι (Unknowns J n) (ZMod q) → ℝ) : 𝔼 P : _, 𝔼 A : _, F (fromCols P A) = 𝔼 A' : _, F A' :=
  ex_join fromCols (fun A => (A.toCols₁, A.toCols₂)) (fun _ _ => rfl) fromCols_toCols F

theorem randomBasis_invertible : ∀ M ∈ (randomBasis J n q).support, IsUnit M := by
  simp only [randomBasis, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton]
  rintro _ ⟨X, -, Y, -, rfl⟩
  refine .of_mul_eq_one (fromBlocks 1 (-X) (-Y) (1 + Y * X)) ?_
  simp [basis, fromBlocks_multiply, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc]

/-- The top rows `(1 + X Y, X)` are nearly uniform, since `X Y` is uniform whenever `X` has a right inverse. -/
theorem topRows_close (le : J ≤ n) : Close (J * ν q ^ (n - J + 1)) ((randomBasis J n q).map toRows₁) (unif _) := by
  have columns : unif (Matrix (Fin J) (Unknowns J n) (ZMod q)) = (unif _).bind fun X => (unif _).map (fromCols · X) :=
    Law.ext' fun F => (ex_fromCols F).symm.trans (Law.ex_comm ..)
  rw [columns]
  refine (Close.of_bad (unif _) (f := fun X => (unif _).map fun Y => (basis X Y).toRows₁) fun X inverse =>
    Law.ext' fun F => ?_).mono (pr_no_rightInverse le)
  obtain ⟨X', inverse⟩ := not_not.1 inverse
  exact (ex_additive (fun Y : Matrix (Fin n) (Fin J) (ZMod q) => X * Y) (Matrix.mul_add X)
    (fun Z => ⟨X' * Z, by simp only [← Matrix.mul_assoc, inverse, Matrix.one_mul]⟩)
    fun Z => F (fromCols (1 + Z) X)).trans (ex_add_left 1 fun Z => F (fromCols Z X))

/-- Samples with a uniform secret, followed by the exact equations with the rows `Z`. -/
def realWith (χ : Law (ι → ZMod q)) (Z : Matrix (Fin J) (Unknowns J n) (ZMod q)) :=
  (unif _).bind fun s' => (samples χ s').map (·, Z, Z *ᵥ s')

/-- The same with uniform labels. -/
def randomWith (ι : Type) [Fintype ι] (Z : Matrix (Fin J) (Unknowns J n) (ZMod q)) :=
  (unif (Fin J → ZMod q)).bind fun t => (unif (Samples ι (Unknowns J n) q)).map (·, Z, t)

variable {M : Matrix (Unknowns J n) (Unknowns J n) (ZMod q)}

/-- A real instance becomes one with the uniform secret `s' = M⁻¹ (t, s)`. -/
theorem addExact_real (invertible : IsUnit M) (χ : Law (ι → ZMod q))
    (F : _ → (Fin n → ZMod q) → ℝ) :
    𝔼 s : _, 𝔼 y ← (samples χ s).bind (addExact M), F y s =
      𝔼 s' : _, 𝔼 x ← samples χ s', F (x, M.toRows₁, M.toRows₁ *ᵥ s') ((M *ᵥ s') ∘ .inr) := by
  let G (u : Unknowns J n → ZMod q) (A : Matrix ι (Unknowns J n) (ZMod q)) :=
    𝔼 e ← χ, F ((A * M, A *ᵥ u + e), M.toRows₁, u ∘ .inl) (u ∘ .inr)
  calc 𝔼 s : _, 𝔼 A : _, 𝔼 e ← χ, 𝔼 P : _, 𝔼 t : _, F ((fromCols P A * M, P *ᵥ t + (A *ᵥ s + e)), M.toRows₁, t) s
    _ = 𝔼 t : _, 𝔼 s : _, 𝔼 P : _, 𝔼 A : _, G (Sum.elim t s) (fromCols P A) := by
      unfold G
      fix s A e P t
      simp [fromCols_mulVec, add_assoc]
    _ = 𝔼 u : _, 𝔼 A : _, G u A := by
      simp only [ex_fromCols]
      exact ex_join Sum.elim (fun u => (u ∘ .inl, u ∘ .inr)) (fun _ _ => rfl) Sum.elim_comp_inl_inr
        fun u => 𝔼 A : _, G u A
    _ = 𝔼 s' : _, 𝔼 A : _, G (M *ᵥ s') A :=
      (ex_additive (M *ᵥ ·) (mulVec_add M) (mulVec_surjective_iff_isUnit.2 invertible) fun u => 𝔼 A : _, G u A).symm
    _ = _ := by
      fix s'
      simp only [G, mulVec_mulVec]
      obtain ⟨M', left⟩ := invertible.exists_left_inv
      exact ex_additive (fun A : Matrix ι (Unknowns J n) (ZMod q) => A * M) (Matrix.add_mul · · M)
        (fun A => ⟨A * M', by simp [Matrix.mul_assoc, left]⟩)
        fun A => 𝔼 e ← χ, F ((A, A *ᵥ s' + e), M.toRows₁, M.toRows₁ *ᵥ s') ((M *ᵥ s') ∘ .inr)

/-- Uniform labels stay uniform. -/
theorem addExact_random (invertible : IsUnit M) (F : Samples ι _ q × _ → ℝ) :
    𝔼 y ← (unif _).bind (addExact M), F y = 𝔼 t : _, 𝔼 x : _, F (x, M.toRows₁, t) := by
  have real := addExact_real invertible (unif _) fun y _ => F y
  simp only [samples_unif, Law.ex_const] at real
  exact real.trans (ex_additive (M.toRows₁ *ᵥ ·) (mulVec_add _)
    (Sum.inl_injective.surjective_comp_right.comp (mulVec_surjective_iff_isUnit.2 invertible))
    fun t => 𝔼 x : _, F (x, M.toRows₁, t))

/-- **Lemma 8.1.** -/
theorem error_free_samples (le : J ≤ n) (χ : Law (ι → ZMod q)) :
    ReducesBoth (unif (Fin n → ZMod q)) (samples χ) (unif (Unknowns J n → ZMod q))
      (twoBlocks χ (.pure (0 : Fin J → ZMod q)))
      q (4 * (card ι + J + 1) * (n + J + 1) ^ 2) (2 * J * ν q ^ (n - J + 1)) where
  decision := by
    refine (Reduces.of_close (δ := J * ν q ^ (n - J + 1)) (δ' := J * ν q ^ (n - J + 1))
      (fun x => (randomBasis J n q).bind (addExact · x)) (by program; cost) ?_ ?_).mono le_rfl
      fun ε => le_of_eq (by ring)
    · convert (topRows_close le).bind_left (realWith χ) using 1
      · rw [Law.bind_comm, Law.map_bind]
        exact Law.bind_congr_support _ fun M mem => Law.ext' fun F =>
          addExact_real (randomBasis_invertible M mem) χ fun y _ => F y
      · refine Law.ext' fun F => ?_
        show 𝔼 s' : _, 𝔼 x ← samples χ s', 𝔼 Z : _, F (x, Z, Z *ᵥ s' + 0) =
          𝔼 Z : _, 𝔼 s' : _, 𝔼 x ← samples χ s', F (x, Z, Z *ᵥ s')
        simp only [add_zero]
        fix Z
    · convert (topRows_close (q := q) le).bind_left (randomWith ι) using 1
      · rw [Law.bind_comm, Law.map_bind]
        exact Law.bind_congr_support _ fun M mem => Law.ext' (addExact_random (randomBasis_invertible M mem))
      · exact Law.ext' fun F => by rw [ex_unif_pair, Law.ex_comm, ex_unif_pair]; rfl
  search := by
    refine .intro
      (fun D x => (randomBasis J n q).bind fun M => ((addExact M x).bind D).map fun s' => M.toRows₂ *ᵥ s')
      (by program; cost) fun D ε h => ?_
    let success (Z : Matrix (Fin J) (Unknowns J n) (ZMod q)) :=
      𝔼 s' : _, ((samples χ s').bind fun x => D (x, Z, Z *ᵥ s')).mass s'
    have target : search (unif _) (twoBlocks χ (.pure 0)) D = 𝔼 Z : _, success Z := by
      show 𝔼 s' : _, 𝔼 x ← samples χ s', 𝔼 Z : _, (D (x, Z, Z *ᵥ s' + 0)).mass s' = _
      simp only [add_zero]
      fix Z
      rfl
    have near : |𝔼 M ← randomBasis J n q, success M.toRows₁ - 𝔼 Z : _, success Z| ≤ J * ν q ^ (n - J + 1) :=
      (topRows_close le).abs_ex_sub_le (φ := success) (fun _ => Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _)
        fun _ => Law.ex_le_const _ fun _ => Law.mass_le_one _ _
    have found : 𝔼 M ← randomBasis J n q, success M.toRows₁ ≤ ε :=
      calc _ ≤ 𝔼 M ← randomBasis J n q, 𝔼 s : _, 𝔼 y ← (samples χ s).bind (addExact M),
            ((D y).map fun s' => (M *ᵥ s') ∘ .inr).mass s := Law.ex_mono_support _ fun M mem => by
            rw [addExact_real (randomBasis_invertible M mem) χ fun y s => ((D y).map fun s' => (M *ᵥ s') ∘ .inr).mass s]
            exact Law.ex_mono _ fun s' => Law.ex_mono (samples χ s') fun x => mass_le_mass_map _ _ rfl
        _ = 𝔼 s : _, 𝔼 x ← samples χ s, 𝔼 M ← randomBasis J n q, 𝔼 y ← addExact M x,
            ((D y).map fun s' => (M *ᵥ s') ∘ .inr).mass s := by fix M s; rfl
        _ ≤ ε := h
    linarith [(abs_le.1 near).1, (abs_nonneg _).trans near]

end OneUnknown
