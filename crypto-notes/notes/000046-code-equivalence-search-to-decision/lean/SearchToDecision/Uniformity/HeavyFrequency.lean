import SearchToDecision.Analysis.Gowers
import SearchToDecision.Cancellation.Shear
import Shared.Probability.RandomLinear

/-!
# Where uniformity fails, one step has a heavy frequency

A large Gowers norm means a large Fourier coefficient. Its frequency has a component for each of the `m` steps, and one of these
is nonzero. After the other `m - 1` steps, the function of the remaining step still has a large coefficient at this component.
The paper reaches the same point by the Cauchy–Schwarz inequality ("From width `m` to width one" in the proof of Lemma 11.2).

The last part shows that a function of codes has almost no weight on any one frequency `(0, w)`.
-/

noncomputable section
namespace SearchToDecision
open Matrix ComplexConjugate
open Fintype (card)
open Cancellation (Step rankOne rankOne_apply derivative cex_step fourier_eq_zero_of_periodic)

variable {F ρ ι : Type} [Field F] [Fintype F]

section
variable {V W : Type} [AddCommGroup V] [Module F V] [Paired F V] [Fintype V]
  [AddCommGroup W] [Module F W] [Paired F W] [Fintype W]

theorem gowers_eq_sum (φ : V → ℝ) : gowers φ = ∑ b, fourierWeight φ b ^ 2 := by
  have shift (y : V) : 𝔼 y' : V, (𝔼 x : V, φ (x + y) * φ (x + y')) ^ 2 = 𝔼 a : V, (𝔼 x, φ x * φ (x + a)) ^ 2 := by
    refine (mean_add_left y _).symm.trans (Law.ex_congr _ fun a => ?_)
    simp only [← add_assoc, mean_add_right y fun x => φ x * φ (x + a)]
  simp only [gowers, shift, Law.ex_const]
  rw [← sum_fourierWeight fun a : V => 𝔼 x, φ x * φ (x + a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fourierWeight, fourier_autocorrelation, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A bounded function with a large Gowers norm has a large Fourier coefficient. -/
theorem exists_heavy_of_gowers {ψ : V → ℝ} (bound : ∀ x, |ψ x| ≤ 1) {θ : ℝ} (nonneg : 0 ≤ θ)
    (large : θ < gowers fun x => ψ x - 𝔼 z, ψ z) : ∃ b ≠ 0, θ ≤ fourierWeight ψ b := by
  classical
  by_contra none
  have light (b : V) : fourierWeight (fun x => ψ x - 𝔼 z, ψ z) b ≤ θ := by
    by_cases zero : b = 0
    · rwa [zero, fourierWeight_zero, Law.ex_sub, Law.ex_const, sub_self, zero_pow two_ne_zero]
    have constant : fourier (fun _ : V => 𝔼 z, ψ z) b = 0 := by
      rw [fourier, Law.cex_const_mul, ← Law.conj_cex, cex_χ_pair, ite_eq_right zero, _root_.map_zero, mul_zero]
    rw [fourierWeight, fourier_sub, constant, sub_zero]
    exact le_of_not_ge fun heavy => none ⟨b, zero, heavy⟩
  refine large.not_ge ?_
  calc (gowers fun x => ψ x - 𝔼 z, ψ z)
      ≤ ∑ b, θ * fourierWeight (fun x => ψ x - 𝔼 z, ψ z) b := (gowers_eq_sum _).trans_le <|
        Finset.sum_le_sum fun b _ => (sq _).trans_le (mul_le_mul_of_nonneg_right (light b) (fourierWeight_nonneg _ _))
    _ ≤ θ := by
        rw [← Finset.mul_sum, sum_fourierWeight]
        exact mul_le_of_le_one_right nonneg (variance_le_one _ bound)

theorem fourierWeight_prod_le (ψ : V × W → ℝ) (b : V × W) :
    fourierWeight ψ b ≤ 𝔼 x : V, fourierWeight (fun z => ψ (x, z)) b.2 := by
  have iterated : fourier ψ b = (unif V).cex fun x => conj (χ (pair b.1 x)) * fourier (fun z => ψ (x, z)) b.2 := by
    simp only [fourier, ← Law.cex_const_mul, pair_prod, AddChar.map_add_eq_mul, _root_.map_mul, mul_left_comm (ψ _ : ℂ)]
    exact Complex.ext (ex_unif_pair _) (ex_unif_pair _)
  grw [fourierWeight, iterated, Law.norm_cex_le, Law.ex_sq_le]
  simp [fourierWeight]

end

variable [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] {f : Matrix ρ ι F → ℝ} {n : ℕ}

/-- Separates the step `j` from the other `n`. -/
def splitSteps (j : Fin (n + 1)) (x : Matrix ρ (Fin (n + 1)) F × Matrix (Fin (n + 1)) ι F) :
    (Matrix ρ (Fin n) F × Matrix (Fin n) ι F) × Step F ρ ι :=
  ((x.1.submatrix id j.succAbove, x.2.submatrix j.succAbove id), fun r => x.1 r j, x.2 j)

omit [Field F] [Fintype F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
theorem splitSteps_bijective (j : Fin (n + 1)) : (splitSteps (F := F) (ρ := ρ) (ι := ι) j).Bijective := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => (of fun r => j.insertNth (α := fun _ => F) (x.2.1 r) (x.1.1 r),
    of (j.insertNth (α := fun _ => ι → F) x.2.2 fun i => x.1.2 i)), fun x => Prod.ext ?_ ?_, fun x => ?_⟩
  · exact funext fun r => j.insertNth_self_removeNth (x.1 r)
  · exact j.insertNth_self_removeNth (α := fun _ => ι → F) x.2
  · ext <;> simp [splitSteps]

theorem fourierWeight_steps_le (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) (j : Fin (n + 1))
    (β : Matrix ρ (Fin (n + 1)) F × Matrix (Fin (n + 1)) ι F) :
    fourierWeight (fun x : Matrix ρ (Fin (n + 1)) F × Matrix (Fin (n + 1)) ι F => f (Y + x.1 * x.2)) β ≤
      T n (fun Z => ‖derivative f Z (splitSteps j β).2‖ ^ 2) Y := by
  let ψ (x : (Matrix ρ (Fin n) F × Matrix (Fin n) ι F) × Step F ρ ι) := f (Y + x.1.1 * x.1.2 + rankOne x.2)
  have same (x : Matrix ρ (Fin (n + 1)) F × Matrix (Fin (n + 1)) ι F) : f (Y + x.1 * x.2) = ψ (splitSteps j x) := by
    refine congrArg f (Matrix.ext fun r c => ?_)
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succAbove _ j, splitSteps, submatrix_apply, rankOne_apply, id]
    ring
  have adjoint (x) : pair (splitSteps j β) (splitSteps j x) = pair β x := by
    simp only [pair_prod, pair_matrix, pair_vector, dotProduct, Fin.sum_univ_succAbove _ j, splitSteps, submatrix_apply, id,
      Finset.sum_add_distrib]
    ring
  simp only [same]
  rw [fourierWeight, fourier_comp ψ _ (splitSteps_bijective j) adjoint]
  exact (fourierWeight_prod_le ψ _).trans_eq (ex_unif_pair _)

/-- Where `f` is not uniform of width `m`, some frequency of a single step is heavy, on average over `m - 1` earlier steps. -/
theorem exists_heavy_of_not_uniform (bound : ∀ Y, |f Y| ≤ 1) {θ : ℝ} {m : ℕ} {Y : Matrix ρ ι F} (fails : ¬UniformAt θ m f Y) :
    ∃ b : Step F ρ ι, b ≠ 0 ∧ θ ^ 4 ≤ T (m - 1) (fun Z => ‖derivative f Z b‖ ^ 2) Y := by
  obtain ⟨β, nonzero, heavy⟩ := exists_heavy_of_gowers (ψ := fun x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F => f (Y + x.1 * x.2))
    (fun _ => bound _) (θ := θ ^ 4) (by positivity) (by rw [ex_unif_pair]; exact not_le.1 fails)
  obtain ⟨j, component⟩ : ∃ j, ((fun r => β.1 r j, β.2 j) : Step F ρ ι) ≠ 0 := not_forall.1 fun zero =>
    nonzero (Prod.ext (Matrix.ext fun r j => congrArg (·.1 r) (zero j)) (Matrix.ext fun j c => congrArg (·.2 c) (zero j)))
  cases m with
  | zero => exact j.elim0
  | succ n => exact ⟨_, component, heavy.trans (fourierWeight_steps_le f Y j β)⟩

/-! ## Frequencies without a codeword -/

/-- Unless `Z w` is a multiple of `d`, a row operation shifts `v` in `Z + d v` so as to change the character of `w`. -/
theorem RowInvariant.fourier_row_eq_zero (hf : RowInvariant f) {Z : Matrix ρ ι F} {d : ρ → F} {w : ι → F}
    (generic : Z *ᵥ w ∉ F ∙ d) : fourier (fun v => f (Z + vecMulVec d v)) w = 0 := by
  obtain ⟨t, kills, one⟩ : ∃ t, t ⬝ᵥ d = 0 ∧ t ⬝ᵥ Z *ᵥ w = 1 := exists_pair_separating generic
  have unit : IsUnit (1 + vecMulVec d t) := IsNilpotent.isUnit_one_add ⟨2, by simp [sq, vecMulVec_mul_vecMulVec, kills]⟩
  refine fourier_eq_zero_of_periodic (t ᵥ* Z) (fun v => .trans (congrArg f ?_) (hf _ _ unit)) ?_
  · simp [Matrix.add_mul, vecMulVec_mul, vecMul_add, vecMul_vecMulVec, kills, vecMulVec_add, add_assoc]
  · rw [pair_vector, dotProduct_comm, ← dotProduct_mulVec, one]

theorem RowInvariant.mean_sq_derivative_le (hf : RowInvariant f) (bound : ∀ Y, |f Y| ≤ 1) {w : ι → F} (nonzero : w ≠ 0) :
    𝔼 Z, ‖derivative f Z (0, w)‖ ^ 2 ≤ card F / (card F : ℝ) ^ card ρ := by
  classical
  have pointwise (Z : Matrix ρ ι F) : ‖derivative f Z (0, w)‖ ≤ ℙ[d : ρ → F, ∃ a : F, Z *ᵥ w = a • d] := by
    have iterated : derivative f Z (0, w) = (unif (ρ → F)).cex fun d => fourier (fun v => f (Z + vecMulVec d v)) w := by
      simp only [derivative, fourier, cex_step, pair_prod, LinearMap.map_zero₂, zero_add, rankOne]
    rw [iterated, Law.pr_eq]
    refine (Law.norm_cex_le _ _).trans (Law.ex_mono _ fun d => ?_)
    split_ifs with special
    · exact (Law.norm_cex_le _ _).trans (Law.ex_le_const _ fun v => by simpa [AddChar.norm_apply] using bound _)
    · rw [hf.fourier_row_eq_zero (by simpa only [Submodule.mem_span_singleton, eq_comm] using special), norm_zero]
  calc 𝔼 Z, ‖derivative f Z (0, w)‖ ^ 2
      ≤ 𝔼 Z : Matrix ρ ι F, ℙ[d : ρ → F, ∃ a : F, Z *ᵥ w = a • d] := Law.ex_mono _ fun Z =>
        (pow_le_of_le_one (norm_nonneg _) ((pointwise Z).trans (Law.pr_le_one _ _)) two_ne_zero).trans (pointwise Z)
    _ = 𝔼 d : ρ → F, ℙ[Z : Matrix ρ ι F, ∃ a : F, Z *ᵥ w = a • d] := Law.ex_comm ..
    _ ≤ card F * (1 / card (ρ → F)) := Law.ex_le_const _ fun d => Law.pr_exists_le_card_mul_const _ fun a =>
        ((pr_unif_comp (law_mulVec nonzero) (· = a • d)).trans (pr_unif_eq _)).le
    _ = _ := by rw [Fintype.card_fun, Nat.cast_pow, mul_one_div]

end SearchToDecision
