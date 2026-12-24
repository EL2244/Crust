import RankBarrier.Limits.FiniteFields
import RankBarrier.Limits.Lists
import RankBarrier.Programs

/-!
# Section 8 for branching programs

The parameters of a program are the coefficients on its edges. This gives the random program of Corollary 8.4. For Theorem
8.5, a program over an extension of degree `k` becomes one over the base field when each vertex is split into its `k`
coordinates.
-/

namespace RankBarrier

open MvPolynomial Module

variable {F L σ : Type} [Field F] [Field L] {n d w a e : ℕ} {δ s : ℝ}

/-! ## The parameters of a program -/

theorem exists_coefficients_of_linear {g : MvPolynomial (Fin n) F} (hg : g ∈ homogeneousSubmodule (Fin n) F 1) :
    ∃ c : Fin n → F, ∑ t, c t • X t = g :=
  (Submodule.mem_span_range_iff_exists_fun F).1 (homogeneousSubmodule_one_eq_span_X.le hg)

section

variable [NeZero w]

theorem hasProgram_programOutput (ξ : Fin d × Fin w × Fin w × Fin n → F) : HasProgram d w (programOutput ξ) := by
  refine ⟨w, List.ofFn _, 0, 0, le_rfl, List.length_ofFn, ?_, rfl⟩
  exact List.forall_mem_ofFn_iff.2 fun l i j =>
    IsHomogeneous.sum .univ _ 1 fun t _ => (isHomogeneous_X F t).smul (ξ (l, i, j, t))

/-- Every program of width at most `w` arises from some parameters. -/
theorem HasProgram.exists_parameters {f : MvPolynomial (Fin n) F} (h : HasProgram d s f) (hd : 1 ≤ d) (hw : ⌊s⌋₊ ≤ w) :
    ∃ ξ : Fin d × Fin w × Fin w × Fin n → F, programOutput ξ = f := by
  obtain ⟨_, -, le, program⟩ := h.exists_isProgram hd
  obtain ⟨layers, rfl, linear, rfl⟩ := (program.mono ((Nat.le_floor le).trans hw)).exists_corner () ()
  choose ξ hξ using fun (l : Fin layers.length) i j => exists_coefficients_of_linear (linear _ (layers.get_mem l) i j)
  refine ⟨fun (l, i, j, t) => ξ l i j t, ?_⟩
  simp only [programOutput, hξ]
  exact congrArg (fun layers : List (Matrix (Fin w) (Fin w) _) => layers.prod 0 0) (List.ofFn_get layers)

theorem isPolyMap_programOutput : IsPolyMap d (programOutput (F := F) (n := n) (d := d) (w := w)) := by
  have prod {κ A : Type} [Ring A] [Algebra F A] (d : ℕ) (M : Fin d → (κ → F) → A) (h : ∀ l, IsPolyMap 1 (M l)) :
      IsPolyMap d fun ξ => (List.ofFn (M · ξ)).prod := by
    induction d with
    | zero => simpa using IsPolyMap.const (F := F) (ι := κ) (e := 0) (1 : A)
    | succ d ih => simpa [add_comm 1] using (h 0).map₂ (ih _ fun l => h l.succ) (LinearMap.mul F A)
  refine (prod d _ fun l => ?_).map (Matrix.entryLinearMap F (MvPolynomial (Fin n) F) (0 : Fin w) (0 : Fin w))
  exact .linear {
    toFun (ξ : Fin d × Fin w × Fin w × Fin n → F) := Matrix.of fun i j => (∑ t, ξ (l, i, j, t) • X t : MvPolynomial (Fin n) F)
    map_add' _ _ := Matrix.ext (by simp [add_smul, Finset.sum_add_distrib])
    map_smul' _ _ := Matrix.ext (by simp [mul_smul, Finset.smul_sum]) }

theorem map_programOutput (φ : L →+* F) (ξ : Fin d × Fin w × Fin w × Fin n → L) :
    map φ (programOutput ξ) = programOutput (φ ∘ ξ) := by
  refine (congrFun₂ (map_list_prod (map (σ := Fin n) φ).mapMatrix _) (0 : Fin w) 0).trans ?_
  rw [List.map_ofFn, programOutput]
  refine congrArg (fun M : Fin d → Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) => (List.ofFn M).prod 0 0) ?_
  exact _root_.funext fun l => Matrix.ext (by simp [smul_eq_C_mul])

end

theorem isPolynomialFamily_programs (hn : 1 ≤ n) (hd : 2 ≤ d) :
    IsPolynomialFamily (d + 1) fun K _ => {f : MvPolynomial (Fin n) K | HasProgram d (32 * n * d ^ 6) f} := by
  intro L K _ _ φ
  have : NeZero (32 * n * d ^ 6) := ⟨by positivity⟩
  rw [mapRingHom_eq_map]
  exact ⟨_, inferInstance, programOutput (d := d) (w := 32 * n * d ^ 6), isPolyMap_programOutput.mono d.le_succ,
    fun f hf => HasProgram.exists_parameters hf (by omega) (Nat.floor_le_of_le (by simp)),
    fun ξ => ⟨_, (hasProgram_programOutput ξ).mono (by simp), map_programOutput φ ξ⟩⟩

/-- **Corollary 8.4 for branching programs.** -/
theorem random_program : Statements.RandomProgram := by
  intro F _ _ n d a w _ δ h wide N A
  obtain ⟨f, -, program, attains⟩ := programs F n d a δ h N
  obtain ⟨ξ, rfl⟩ := program.exists_parameters (Nat.le_of_succ_le h.two_le_d) wide
  exact attains.le_expectedRank (sub_nonneg.2 h.δ_lt_one.le) isPolyMap_programOutput

/-! ## Finite fields -/

/-- Any coordinates of the outputs of a program over `L` have a program over `F` that is `[L : F]` times as wide. -/
theorem IsProgram.coordinates [Algebra F L] [FiniteDimensional F L] {α β : Type} {T : Matrix α β (MvPolynomial σ L)}
    (h : IsProgram w e T) : IsProgram (w * finrank F L) e
      (.of fun (i : α × (L →ₗ[F] F)) j => (AddMonoidAlgebra.map i.2.toAddMonoidHom (T i.1 j) : MvPolynomial σ F)) := by
  classical
  let b := finBasis F L
  have coeff_eq (π : L →ₗ[F] F) (g : MvPolynomial σ L) (u) :
      (AddMonoidAlgebra.map π.toAddMonoidHom g).coeff u = π (g.coeff u) := rfl
  have linear (π : L →ₗ[F] F) {g : MvPolynomial σ L} (hg : IsHomogeneous g 1) :
      IsHomogeneous (AddMonoidAlgebra.map π.toAddMonoidHom g) 1 :=
    fun u ne => hg fun zero => ne (by rw [coeff_eq, zero, map_zero])
  have product (π : L →ₗ[F] F) (x y : L) : π (x * y) = ∑ c, π (x * b c) * b.coord c y := by
    conv_lhs => rw [← b.sum_repr y, Finset.mul_sum]
    simp [mul_comm]
  induction h with
  | layer hM => exact .layer fun i j => linear _ (hM _ _)
  | @cons α ι _ _ M T card hM _ ih =>
    convert IsProgram.cons (ι := ι × Fin (finrank F L)) (by simpa using Nat.mul_le_mul_right (finrank F L) card)
      (M := .of fun (i : α × (L →ₗ[F] F)) k =>
        AddMonoidAlgebra.map (i.2 ∘ₗ LinearMap.mulRight F (b k.2)).toAddMonoidHom (M i.1 k.1))
      (fun _ _ => linear _ (hM _ _)) (ih.submatrix (fun k => (k.1, b.coord k.2)) id)
    refine Matrix.ext fun i j => MvPolynomial.ext _ _ fun u => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, coeff_eq, coeff_sum, coeff_mul, map_sum,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun _ _ => product _ _ _).trans Finset.sum_comm

/-- **Theorem 8.5 for branching programs.** -/
theorem finiteBarrier_programs [Fintype F] (h : Statements.Standing n d a δ) (hq : a < Fintype.card F) :
    FiniteBarrier F a δ (forms n d) (HasProgram d (288 * Real.logb 2 (a * d / δ) * kappa F a δ * n * d ^ 6)) := by
  refine IsEasyCone.finiteBarrier (W := forms n d) (family := isPolynomialFamily_programs h.n_pos h.two_le_d)
    (isEasyCone_programs h) h hq fun L _ _ _ π small f hf => ?_
  obtain ⟨hn, hd, ha, hδ, hδ'⟩ := h
  have := four_le_kappa (F := F) ha hδ hδ'
  obtain ⟨w, pos, width, program⟩ := (HasProgram.of_mem_sums hf (by omega) (by linarith)
    (by exact_mod_cast (by positivity : 0 < 32 * n * d ^ 6))).exists_isProgram (by omega)
  have split := (program.coordinates (F := F)).hasProgram (Nat.mul_pos pos finrank_pos) ((), π) ()
  refine ⟨split.isHomogeneous (by omega), split.mono ?_⟩
  push_cast
  linarith [mul_le_mul width small (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans width)]

end RankBarrier
