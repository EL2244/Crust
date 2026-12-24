import PlantedClique.TensorPca.Turns.Definitions
import PlantedClique.TensorPca.Turns.Typical
import PlantedClique.Gaussians.Concentration
import PlantedClique.Gaussians.RareEvents
import PlantedClique.Gaussians.SingularValues

/-!
# What Bob's reply keeps of ξ (Lemma 14.8(d))

Bob sends X = s d ξᵀ + G, and `F` is its polar factor. By the file `Typical`, the number ⟨d, Fξ⟩ is about s √M and is a
Lipschitz function of the Gaussians ξ and G, as long as these are typical. They nearly always are, so the number hardly
fluctuates.

The paper extends the function to a Lipschitz function on the whole space, and finds the mean up to a factor 1 + o(1) by
symmetry. We use concentration on the typical event itself, and the rough value there gives the mean within a factor 2.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Finset Matrix MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J] {s : ℝ} {d : J → ℝ}

/-- The law of ⟨d, Fξ⟩, where ξ is Gaussian and `F` is the polar factor of Bob's reply `s d ξᵀ + G`. -/
def alignment {J : Type} (I : Type) [Fintype I] [Fintype J] [DecidableEq I] (s : ℝ) (d : J → ℝ) : Random ℝ :=
  (gaussian I).bind fun ξ => (gaussianMatrix J I).map fun G => d ⬝ᵥ polar (s • vecMulVec d ξ + G) *ᵥ ξ

/-- The direction of Bob's vector does not matter, since `G` can be rotated along with it. -/
theorem alignment_congr [DecidableEq I] [DecidableEq J] {d' : J → ℝ} (same : l2Norm d = l2Norm d') :
    alignment I s d = alignment I s d' := by
  obtain ⟨R, hR, rfl⟩ := exists_orthonormal_mulVec le_rfl same
  refine Random.bind_congr _ fun ξ => ?_
  conv_lhs => rw [← gaussianMatrix_map_rotation hR]
  rw [Random.map_map]
  refine congrArg _ (funext fun G => ?_)
  rw [← mul_vecMulVec, ← Matrix.mul_smul, ← Matrix.mul_add, polar_isometry_mul hR, ← mulVec_mulVec,
    ← adjoint_dotProduct, transpose_orthonormal_mulVec hR]

namespace Alignment

/-! ## All the noise as one Gaussian vector -/

/-- The first part of the noise is ξ, which we divide by √M. -/
def vector (g : I ⊕ I × J → ℝ) : I → ℝ := (√(Fintype.card I))⁻¹ • fun i => g (.inl i)

/-- The second part is the transpose of G, divided likewise. -/
def matrix (g : I ⊕ I × J → ℝ) : Matrix I J ℝ := (√(Fintype.card I))⁻¹ • of fun i j => g (.inr (i, j))

omit [Fintype J] in
@[fun_prop] theorem measurable_vector : Measurable (vector : (I ⊕ I × J → ℝ) → _) := by unfold vector; fun_prop

@[fun_prop] theorem measurable_matrix : Measurable (matrix : (I ⊕ I × J → ℝ) → _) := by unfold matrix; fun_prop

/-- The two parts are independent. -/
theorem gaussian_map_parts : ((gaussian (I ⊕ I × J)).map fun g => (vector g, matrix g)) =
    ((gaussian I).prod (gaussianMatrix I J)).map fun p =>
      ((√(Fintype.card I))⁻¹ • p.1, (√(Fintype.card I))⁻¹ • p.2) := by
  have join : Measurable fun p : (I → ℝ) × (I × J → ℝ) => Sum.elim p.1 p.2 :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm.measurable
  have parts : ((gaussian I).prod (gaussian (I × J))).map (fun p => Sum.elim p.1 p.2) = gaussian _ :=
    Random.ext ((Random.toMeasure_map _ join).trans stdGaussian_map_sumElim)
  rw [← parts, Random.map_map _ join, gaussianMatrix]
  flatten
  rfl

theorem l2Norm_vector_le (g : I ⊕ I × J → ℝ) : l2Norm (vector g) ≤ (√(Fintype.card I))⁻¹ * l2Norm g := by
  rw [vector, l2Norm_smul_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (l2Norm_comp_le g Sum.inl_injective) (by positivity)

theorem opNorm_matrix_le (g : I ⊕ I × J → ℝ) : (matrix g).opNorm ≤ (√(Fintype.card I))⁻¹ * l2Norm g := by
  rw [matrix, opNorm_real_smul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((opNorm_le_frobeniusNorm _).trans
    ((frobeniusNorm_eq_l2Norm _).trans_le (l2Norm_comp_le g Sum.inr_injective))) (by positivity)

variable [DecidableEq J]

/-- The number ⟨d, Fξ⟩, as a function of all the noise. -/
def ofNoise (s : ℝ) (d : J → ℝ) (g : I ⊕ I × J → ℝ) : ℝ := √(Fintype.card I) * component s d (vector g) (matrix g)

@[fun_prop] theorem measurable_ofNoise : Measurable (ofNoise (I := I) s d) := by unfold ofNoise; fun_prop

/-- It has the right law, because the polar factor commutes with transposing and ignores the scale. -/
theorem alignment_eq [DecidableEq I] [Nonempty I] (s : ℝ) (d : J → ℝ) :
    alignment I s d = (gaussian (I ⊕ I × J)).map (ofNoise s d) := by
  have same {c : ℝ} (pos : 0 < c) (ξ : I → ℝ) (Z : Matrix I J ℝ) :
      c * component s d (c⁻¹ • ξ) (c⁻¹ • Z) = d ⬝ᵥ polar (s • vecMulVec d ξ + Zᵀ) *ᵥ ξ := by
    rw [component, tallReply, smul_vecMulVec, smul_comm s, ← smul_add, polar_smul (inv_pos.2 pos), smul_dotProduct,
      smul_eq_mul, mul_inv_cancel_left₀ pos.ne', ← adjoint_dotProduct _ ξ, ← polar_transpose, dotProduct_comm]
    simp
  calc _ = ((gaussian (I ⊕ I × J)).map fun g => (vector g, matrix g)).map
        fun p => √(Fintype.card I) * component s d p.1 p.2 := by
        rw [gaussian_map_parts, alignment, ← gaussianMatrix_map_transpose]
        flatten
        simp only [same (c := √(Fintype.card I)) (by positivity)]
    _ = _ := Random.map_map _

/-- The noise is typical except with negligible probability, if the signal is not too faint. -/
theorem eventually_typical (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J],
    n * Fintype.card J ≤ Fintype.card I → ∀ (s : ℝ) (d : J → ℝ), l2Norm d = 1 → n ≤ s * √(Fintype.card I) →
      ((gaussian (I ⊕ I × J)).pr fun g => ¬Typical s d (vector g) (matrix g)) ≤ 4 * (1 / (n : ℝ) ^ C) := by
  have estimates : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ Real.exp (-(n / 100 : ℝ) ^ 2 / 2) ≤ 1 / (n : ℝ) ^ C := by growth
  filter_upwards [estimates, eventually_gaussian_length (ε := 0.01) (by norm_num) C,
    eventually_nearlyOrthonormal (ε := 0.01) (by norm_num) C, eventually_image_short (ε := 0.005) (by norm_num) C]
    with n ⟨hn, small⟩ length columns apart I J _ _ _ tall s d hd strong
  have := nonempty_of_unit hd
  have large : n ≤ Fintype.card I := (Nat.le_mul_of_pos_right n Fintype.card_pos).trans tall
  have : Nonempty I := Fintype.card_pos_iff.1 (hn.trans large)
  generalize 1 / (n : ℝ) ^ C = δ at *
  -- Each of the four conditions fails with probability at most `δ`.
  rw [← Random.pr_map _ (f := fun g => (vector g, matrix g)) (E := fun p => ¬Typical s d p.1 p.2), gaussian_map_parts,
    Random.pr_map, show 4 * δ = δ + (δ + (δ + δ)) by ring]
  simp only [typical_iff, not_and_or, not_le]
  grw [Random.pr_or_le, Random.pr_or_le, Random.pr_or_le]
  refine add_le_add ?length (add_le_add ?columns (add_le_add ?apart ?chance))
  case length => exact Random.pr_prod_le_symm fun _ => by simpa only [lt_abs_scaled_length_iff] using length I large
  case columns => exact Random.pr_prod_le fun _ => by dsimp only; exact columns I J (by omega)
  case apart => exact Random.pr_prod_le fun _ => by dsimp only; exact apart I J tall _ (l2Norm_unit_le _)
  case chance =>
    -- For fixed `G`, this is the component of `ξ` along a vector `a` of length at most 1.
    refine Random.pr_prod_le_symm fun G => ?_
    have root : 0 < √(Fintype.card I) := by positivity
    have short := (opNorm_le_one_iff.1 (opNorm_polar_le ((√(Fintype.card I))⁻¹ • G)) d).trans_eq hd
    dsimp only
    generalize polar ((√(Fintype.card I))⁻¹ • G) *ᵥ d = a at short
    calc _ ≤ (gaussian I).pr fun ξ => n / 100 * 1 ≤ |a ⬝ᵥ ξ| := Random.pr_mono _ fun ξ far => by
          rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos root, lt_div_iff₀ root] at far
          linarith [dotProduct_comm ξ a ▸ far]
      _ ≤ Real.exp (-(n / 100 : ℝ) ^ 2 / 2) :=
          stdGaussian_abs_dotProduct_ge_le one_pos (by rw [dotProduct_self_eq_l2Norm_sq]; gcongr) (by positivity)
      _ ≤ δ := small

/-! ## Concentration -/

section

variable [Nonempty I] (hd : l2Norm d = 1) {g g' : I ⊕ I × J → ℝ}
include hd

/-- The crude bound that holds even if the noise is not typical. -/
theorem abs_ofNoise_le (g : I ⊕ I × J → ℝ) : |ofNoise s d g| ≤ l2Norm g := by
  have root : 0 < √(Fintype.card I) := by positivity
  rw [ofNoise, abs_mul, abs_of_pos root, ← le_inv_mul_iff₀ root]
  grw [component, abs_dotProduct_mulVec_le, opNorm_polar_le, l2Norm_vector_le, hd, one_mul, mul_one]

variable (pos : 0 < s) (faint : s ≤ 0.01)
include pos faint

/-- On typical noise the number is near s √M. -/
theorem Typical.ofNoise_between (h : Typical s d (vector g) (matrix g)) :
    3 / 4 * (s * √(Fintype.card I)) < ofNoise s d g ∧ ofNoise s d g ≤ 5 / 4 * (s * √(Fintype.card I)) := by
  have root : 0 < √(Fintype.card I) := by positivity
  obtain ⟨low, high⟩ := abs_le.1 (h.abs_component_sub_le hd pos faint)
  rw [ofNoise, mul_comm √_, ← mul_assoc, ← mul_assoc]
  constructor <;> gcongr <;> linarith

/-- It is also Lipschitz there, since the two factors √M cancel. -/
theorem Typical.ofNoise_sub_le (h : Typical s d (vector g) (matrix g)) (h' : Typical s d (vector g') (matrix g')) :
    ofNoise s d g - ofNoise s d g' ≤ 26 * l2Norm (g - g') := by
  have root : 0 < √(Fintype.card I) := by positivity
  rw [ofNoise, ofNoise, ← mul_sub, ← le_inv_mul_iff₀ root, mul_left_comm]
  refine h.component_sub_le hd pos faint h' ?_ ?_
  · rw [vector, vector, ← smul_sub]
    exact l2Norm_vector_le (g - g')
  · rw [matrix, matrix, ← smul_sub]
    exact opNorm_matrix_le (g - g')

/-- If the noise is typical except with probability δ, then ⟨d, Fξ⟩ is close in mean square to a constant near s √M. The
bound cuts the Gaussian tail at the distance `r`. -/
theorem exists_center [DecidableEq I] {δ r : ℝ}
    (likely : ((gaussian (I ⊕ I × J)).pr fun g => ¬Typical s d (vector g) (matrix g)) ≤ δ) (small : δ ≤ 1 / 4)
    (hr : 0 ≤ r) : ∃ m, |m - s * √(Fintype.card I)| ≤ s * √(Fintype.card I) / 4 ∧
      (alignment I s d).MeanLE (fun Q => (Q - m) ^ 2)
        ((26 * r + 1) ^ 2 + Fintype.card (I ⊕ I × J) ^ 2 * (δ + 8 * Real.exp (-r ^ 2 / 4)) + 8) := by
  obtain ⟨m, low, high, tails⟩ := gaussian_concentration (f := ofNoise (I := I) s d)
    (good := fun g => Typical s d (vector g) (matrix g)) (by norm_num : (0 : ℝ) < 26)
    (fun _ _ h h' => h.ofNoise_sub_le hd pos faint h') (likely.trans small) fun _ h => h.ofNoise_between hd pos faint
  refine ⟨m, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have tail : ((gaussian (I ⊕ I × J)).pr fun g => 26 * r + 1 < |ofNoise s d g - m|) ≤ δ + 8 * Real.exp (-r ^ 2 / 4) :=
    (tails r hr).trans (add_le_add likely le_rfl)
  -- The exceptions add little to the mean square, because even there the deviation grows at most linearly.
  have center : |m| ≤ √(Fintype.card (I ⊕ I × J)) := by
    have larger : √(Fintype.card I) ≤ √(Fintype.card (I ⊕ I × J)) := by gcongr; simp
    have root := Real.sqrt_nonneg (Fintype.card I)
    rw [abs_of_nonneg (by linarith [mul_nonneg pos.le root])]
    linarith [mul_le_mul_of_nonneg_right faint root]
  have crude (g : I ⊕ I × J → ℝ) : |ofNoise s d g - m| ≤ l2Norm g + √(Fintype.card (I ⊕ I × J)) :=
    (abs_sub _ _).trans (add_le_add (abs_ofNoise_le hd g) center)
  rw [alignment_eq]
  exact .map (meanLE_sq_of_tail (by fun_prop) crude tail)

end

/-- For large `n` the mean square is at most `n`. We take `r = n ^ (1 / 4)`, and a δ far below `M ^ (-4)`. -/
theorem eventually_center (t : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s ≤ 1 / n → n ≤ s * √((n : ℝ) ^ (t + 1)) →
    ∀ d : Vec n t, l2Norm d = 1 → ∃ m, |m - s * √((n : ℝ) ^ (t + 1))| ≤ s * √((n : ℝ) ^ (t + 1)) / 4 ∧
      (alignment (Fin (n ^ (t + 1))) s d).MeanLE (fun Q => (Q - m) ^ 2) n := by
  have estimates : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧ 4 * (1 / (n : ℝ) ^ (4 * t + 5)) ≤ 1 / 4 ∧
      (26 * √(√n) + 1) ^ 2 + ((n : ℝ) ^ (t + 1) + (n : ℝ) ^ (t + 1) * (n : ℝ) ^ t) ^ 2 *
        (4 * (1 / (n : ℝ) ^ (4 * t + 5)) + 8 * Real.exp (-√(√n) ^ 2 / 4)) + 8 ≤ n := by growth
  filter_upwards [estimates, eventually_typical (4 * t + 5)] with n ⟨hn, small, total⟩ typical s faint strong d hd
  have : NeZero n := ⟨by omega⟩
  have large : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < s := pos_of_mul_pos_left (by linarith) (Real.sqrt_nonneg ((n : ℝ) ^ (t + 1)))
  have faint : s ≤ 0.01 := by grw [faint, ← large]; norm_num
  have likely := typical (Fin (n ^ (t + 1))) _ (by simp [pow_succ']) s d hd (by simpa using strong)
  obtain ⟨m, near, close⟩ := exists_center hd pos faint likely small (Real.sqrt_nonneg √n)
  exact ⟨m, by simpa only [Fintype.card_fin, Nat.cast_pow] using near, close.mono (by simpa using total)⟩

end Alignment

/-- **Lemma 14.8(d),** in the weaker form that Propositions 14.13 and 14.14 need. Let `M = n ^ (t + 1)`, and let the
strength `s` be between `n / √M` and `1 / n`. Then `⟨d, Fξ⟩` has a mean `θ √M` with `θ` within a factor 2 of `s`, and a
variance of at most `n`. The paper has `θ = (1 + o(1)) s`, and a deviation of `O(1)` in every `L^q`. -/
theorem alignment_concentrates (t : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s ≤ 1 / n → n ≤ s * √((n : ℝ) ^ (t + 1)) →
    ∃ θ, s / 2 ≤ θ ∧ θ ≤ 2 * s ∧ ∀ d : Vec n t, l2Norm d = 1 →
      (alignment (Fin (n ^ (t + 1))) s d).ex (fun Q => Q) = θ * √((n : ℝ) ^ (t + 1)) ∧
      ((alignment (Fin (n ^ (t + 1))) s d).ex fun Q => (Q - θ * √((n : ℝ) ^ (t + 1))) ^ 2) ≤ n := by
  have estimates : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ √n ≤ n / 4 := by growth
  filter_upwards [estimates, Alignment.eventually_center t] with n ⟨hn, room⟩ center s faint strong
  have : NeZero n := ⟨by omega⟩
  have root : 0 < √((n : ℝ) ^ (t + 1)) := by positivity
  -- It is enough to look at one unit vector `d₀`. The mean is within `√n` of the center `m`, which is near `s √M`.
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : Vec n t, l2Norm d₀ = 1 := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨m, near, close⟩ := center s faint strong d₀ hd₀
  obtain ⟨mean, variance⟩ := close.mean_and_variance
  rw [abs_le] at near mean
  refine ⟨(alignment (Fin (n ^ (t + 1))) s d₀).ex (fun Q => Q) / √((n : ℝ) ^ (t + 1)), ?_, ?_, fun d hd => ?_⟩
  · exact (le_div_iff₀ root).2 (by linarith [near.1, mean.1, Real.sqrt_nonneg n])
  · exact (div_le_iff₀ root).2 (by linarith [near.2, mean.2, Real.sqrt_nonneg n])
  · rw [alignment_congr (hd.trans hd₀.symm), div_mul_cancel₀ _ root.ne']
    exact ⟨rfl, variance⟩

end PlantedClique.Pca
