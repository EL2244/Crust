import PlantedClique.TensorPca.Turns.Definitions
import PlantedClique.TensorPca.Tame
import PlantedClique.Gaussians.RareEvents

/-!
# Redrawing the directions in the blocks

Here the messages are fixed. A redrawn vector has the same length and the same last number as before, its mean lies on
the last line, and it is tame if its projections are short. A spherical vector does not notice when its directions
inside and outside a subspace are drawn again, which is what the listener needs in each turn.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix MeasureTheory

/-! ## One block -/

section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {U : Matrix I J ℝ}

omit [DecidableEq I] in
/-- The theorem of Pythagoras. -/
theorem l2Norm_sq_eq_add_outside (hU : Uᵀ * U = 1) (x : I → ℝ) :
    l2Norm x ^ 2 = l2Norm (Uᵀ *ᵥ x) ^ 2 + l2Norm (outside U x) ^ 2 := by
  rw [outside, l2Norm_sub_sq_real, l2Norm_isometry_mulVec hU, ← adjoint_dotProduct, dotProduct_self_eq_l2Norm_sq]
  ring

/-- In an orthonormal basis `V` of the block, the fresh part is a uniform vector of the right length. -/
theorem exists_block_basis (hU : Uᵀ * U = 1) : ∃ (k : ℕ) (V : Matrix I (Fin k) ℝ),
    k + Fintype.card J = Fintype.card I ∧ Vᵀ * V = 1 ∧ Uᵀ * V = 0 ∧ (∀ x, l2Norm (outside U x) = l2Norm (Vᵀ *ᵥ x)) ∧
      ∀ x x', lift U x x' = (shell (Fin k) (l2Norm (Vᵀ *ᵥ x))).map fun z => U *ᵥ x' + V *ᵥ z := by
  obtain ⟨k, V, count, hV, apart, spans⟩ := exists_orthonormal_completion hU
  have coordinates (x : I → ℝ) : outside U x = V *ᵥ Vᵀ *ᵥ x := by
    simp only [outside, mulVec_mulVec, spans, sub_mulVec, one_mulVec]
  refine ⟨k, V, count, hV, apart, fun x => by rw [coordinates, l2Norm_isometry_mulVec hV], fun x x' => ?_⟩
  rw [shell, sphere_eq, ← gaussian_map_orthonormal_rows (F := Vᵀ) hV, lift]
  flatten
  simp only [coordinates, l2Norm_isometry_mulVec hV, unit_orthonormal_mulVec hV, mulVec_smul]

/-- A lift has the given coordinates in the subspace, and the given length outside it. -/
theorem ae_lift (hU : Uᵀ * U = 1) (x : I → ℝ) (x' : J → ℝ) :
    ∀ᵐ z ∂(lift U x x').toMeasure, Uᵀ *ᵥ z = x' ∧ l2Norm (outside U z) = l2Norm (outside U x) := by
  obtain ⟨k, V, -, hV, apart, length, law⟩ := exists_block_basis hU
  rw [law, Random.ae_map]
  filter_upwards [ae_shell_l2Norm (Vᵀ *ᵥ x)] with z same
  have inside : Uᵀ *ᵥ (U *ᵥ x' + V *ᵥ z) = x' := by simp [mulVec_add, hU, apart]
  exact ⟨inside, by rw [outside, inside, add_sub_cancel_left, l2Norm_isometry_mulVec hV, same, length]⟩

theorem ae_lift_l2Norm (hU : Uᵀ * U = 1) {x : I → ℝ} {x' : J → ℝ} (same : l2Norm x' = l2Norm (Uᵀ *ᵥ x)) :
    ∀ᵐ z ∂(lift U x x').toMeasure, l2Norm z = l2Norm x := by
  filter_upwards [ae_lift hU x x'] with z ⟨inside, rest⟩
  rw [← sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _), l2Norm_sq_eq_add_outside hU z, inside, same, rest,
    ← l2Norm_sq_eq_add_outside hU]

omit [DecidableEq I] in
private theorem integrable_dotProduct {μ : Random (I → ℝ)} {r : ℝ} (length : ∀ᵐ x ∂μ.toMeasure, l2Norm x = r)
    (v : I → ℝ) : Integrable (· ⬝ᵥ v) μ.toMeasure :=
  .of_bound (by fun_prop) (r * l2Norm v) (length.mono fun x same => same ▸ abs_dotProduct_le x v)

/-- The fresh part of a lift has mean zero. -/
theorem ex_lift (hU : Uᵀ * U = 1) (x v : I → ℝ) (x' : J → ℝ) : (lift U x x').ex (· ⬝ᵥ v) = x' ⬝ᵥ Uᵀ *ᵥ v := by
  obtain ⟨k, V, -, -, -, -, law⟩ := exists_block_basis hU
  let fresh := shell (Fin k) (l2Norm (Vᵀ *ᵥ x))
  calc _ = fresh.ex fun z => x' ⬝ᵥ Uᵀ *ᵥ v + z ⬝ᵥ Vᵀ *ᵥ v := by
        rw [law, Random.ex_map]
        simp only [fresh, add_dotProduct, ← adjoint_dotProduct, transpose_transpose]
    _ = (fresh.ex fun _ => x' ⬝ᵥ Uᵀ *ᵥ v) + fresh.ex (· ⬝ᵥ Vᵀ *ᵥ v) :=
        integral_add (integrable_const _) (integrable_dotProduct (ae_shell_l2Norm _) _)
    _ = _ := by
        simp only [fresh, Random.ex_const, dotProduct_comm _ (Vᵀ *ᵥ v), (spherical_shell _).ex_dotProduct, add_zero]

/-- Given their lengths, the two parts of a spherical vector have independent uniform directions. -/
theorem bind_lift_of_spherical {μ : Random (I → ℝ)} (spherical : Spherical μ) (hU : Uᵀ * U = 1) :
    (μ.bind fun x => (shell J (l2Norm (Uᵀ *ᵥ x))).bind fun x' => lift U x x') = μ := by
  obtain ⟨k, V, -, -, -, -, law⟩ := exists_block_basis hU
  let step (x : I → ℝ) : Random (I → ℝ) := (shell J (l2Norm (Uᵀ *ᵥ x))).bind fun x' => lift U x x'
  have length (x : I → ℝ) : ∀ᵐ z ∂(step x).toMeasure, l2Norm z = l2Norm x :=
    Random.ae_bind ((ae_shell_l2Norm _).mono fun _ => ae_lift_l2Norm hU)
  -- A component of the new vector is a sum of two independent terms, and each is symmetric in `a` and `x`.
  have marginal (a x : I → ℝ) : (step x).map (a ⬝ᵥ ·)
      = ((shell J (l2Norm (Uᵀ *ᵥ x))).map ((Uᵀ *ᵥ a) ⬝ᵥ ·)).bind fun s =>
        ((shell (Fin k) (l2Norm (Vᵀ *ᵥ x))).map ((Vᵀ *ᵥ a) ⬝ᵥ ·)).map (s + ·) := by
    simp only [step, law]
    flatten
    simp only [dotProduct_add, adjoint_dotProduct]
  exact spherical.bind_eq length fun a x => by rw [marginal, marginal, shell_adjoint, shell_adjoint (Vᵀ *ᵥ a)]

end

variable {n t : ℕ} {Us : Bases n t} {x : Vec n t} {a Λ : ℝ}

/-! ## The weight of a block -/

theorem one_le_fourth_root (hn : 1 ≤ n) : 1 ≤ √(√n) := by simpa

private theorem block_weight_le (hn : 1 ≤ n) (t : ℕ) : 1 / √n ^ (t / 2) ≤ √n / √(√n) ^ (t + 1) := by
  have root := one_le_fourth_root hn
  have square : √n = √(√n) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg n)).symm
  generalize √(√n) = q at root square ⊢
  rw [square, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ root (by omega)

/-- A block in a space of dimension n^(t+1) adds a weight of about n^(-(t+1)/4) for each unit of length. A factor √n is
lost because the block is smaller than the space, and because legs are contracted in pairs. -/
theorem Tame.bind_lift {μ : Random (Vec n t)} (tame : Tame n t Λ μ) (hn : 2 ≤ n) {U : Basis n t} (hU : Uᵀ * U = 1)
    {x : Vec n (t + 1)} (short : l2Norm x ≤ a) :
    Tame n (t + 1) (Λ + √n * a / √(√n) ^ (t + 1)) (μ.bind fun x' => lift U x x') := by
  obtain ⟨k, V, count, hV, -, -, law⟩ := exists_block_basis hU
  have contracts := opNorm_le_one_of_isometry (V := V) hV
  -- The part inside the subspace keeps its weight.
  have inside : Tame n (t + 1) Λ (μ.map (U *ᵥ ·)) :=
    (tame.mulVec (opNorm_le_one_of_isometry (V := U) hU)).mono t.le_succ (one_mul Λ).le
  -- The part in the block has a uniform direction in a dimension of at least `n ^ t`, and a length of at most `a`.
  have large : n ^ (2 * (t / 2)) ≤ Fintype.card (Fin k) := by
    simp only [Fintype.card_fin, pow_succ] at count ⊢
    linarith [Nat.pow_le_pow_right (n := n) (by omega) (Nat.mul_div_le t 2), Nat.mul_le_mul_left (n ^ t) hn]
  have direction : Tame n (t + 1) (√n / √(√n) ^ (t + 1)) (sphere (Fin k)) :=
    (Tame.sphere large (by omega)).mono (by omega) (block_weight_le (by omega) t)
  have length : l2Norm (Vᵀ *ᵥ x) ≤ a := by grw [l2Norm_mulVec_le, opNorm_transpose, contracts, short, one_mul]
  have block : Tame n (t + 1) (√n * a / √(√n) ^ (t + 1)) ((shell (Fin k) (l2Norm (Vᵀ *ᵥ x))).map (V *ᵥ ·)) := by
    refine ((direction.smul _).mulVec contracts).mono le_rfl ?_
    rw [one_mul, abs_of_nonneg (l2Norm_nonneg _), ← mul_div_assoc, mul_comm]
    gcongr
  have sum := inside.add block
  simp only [law]
  flatten at sum ⊢
  exact sum

/-! ## All blocks -/

namespace Bases.Orthonormal

/-- The vector `e` is a unit vector. -/
theorem l2Norm_line (h : Us.Orthonormal) : l2Norm Us.line = 1 := by
  induction t with
  | zero => rw [line, l2Norm_const, Fintype.card_fin]; simp
  | succ t ih => rw [line, l2Norm_isometry_mulVec (V := Us.head) h.1, ih h.2]

/-- Redrawing keeps the length and the last number. -/
theorem ae_redraw (h : Us.Orthonormal) (x : Vec n t) :
    ∀ᵐ x' ∂(redraw Us x).toMeasure, l2Norm x' = l2Norm x ∧ x' ⬝ᵥ Us.line = x ⬝ᵥ Us.line := by
  induction t with
  | zero => exact Random.ae_pure ⟨rfl, rfl⟩
  | succ t ih =>
    rw [redraw]
    refine Random.ae_bind ((ih h.2 _).mono fun x' ⟨length, number⟩ => ?_)
    filter_upwards [ae_lift_l2Norm h.1 length, ae_lift h.1 x x'] with z same ⟨inside, _⟩
    exact ⟨same, by rw [line, ← adjoint_dotProduct, inside, number, adjoint_dotProduct]⟩

/-- The mean of the redrawn vector is the projection onto the last line. -/
theorem ex_redraw (h : Us.Orthonormal) (x v : Vec n t) :
    (redraw Us x).ex (· ⬝ᵥ v) = (x ⬝ᵥ Us.line) * (Us.line ⬝ᵥ v) := by
  induction t with
  | zero =>
    rw [redraw, Random.ex_pure]
    exact (Us.dotProduct_line_zero x v).symm.trans (by rw [dotProduct_comm v])
  | succ t ih =>
    have integrable := integrable_dotProduct ((h.ae_redraw x).mono fun _ => And.left) v
    calc _ = (redraw Us.tail (Us.headᵀ *ᵥ x)).ex (· ⬝ᵥ Us.headᵀ *ᵥ v) := by
          rw [redraw] at integrable ⊢
          rw [Random.ex_bind _ integrable]
          simp only [ex_lift h.1]
      _ = _ := by rw [ih h.2, adjoint_dotProduct, ← adjoint_dotProduct Us.headᵀ, transpose_transpose, line]

end Bases.Orthonormal

/-- The last number is the last of the projections. -/
theorem StaysBelow.abs_dotProduct_line_le (low : StaysBelow a Us x) : |x ⬝ᵥ Us.line| ≤ a / √(√n) ^ t := by
  induction t generalizing a with
  | zero =>
    refine (abs_dotProduct_le _ _).trans ?_
    rwa [Bases.Orthonormal.l2Norm_line (Us := Us) trivial, mul_one, pow_zero √(√n), div_one]
  | succ t ih =>
    rw [Bases.line, ← adjoint_dotProduct, pow_succ' √(√n), ← div_div]
    exact ih low.2

/-- The bound on the length of a block falls as fast as the fourth root of its dimension, so the weights of all blocks
have the same bound. -/
theorem StaysBelow.tame (low : StaysBelow a Us x) (h : Us.Orthonormal) (hn : 2 ≤ n) :
    Tame n t ((t + 1) * (√n * a / √(√n) ^ t)) (redraw Us x) := by
  induction t generalizing a with
  | zero =>
    have root : 1 ≤ √n := by simpa using one_le_two.trans hn
    refine (Tame.pure x).mono le_rfl (le_trans low ?_)
    simpa using le_mul_of_one_le_left ((l2Norm_nonneg x).trans low) root
  | succ t ih => exact ((ih low.2 h.2).bind_lift hn h.1 low.1).mono le_rfl (le_of_eq (by push_cast; ring))

/-- A hidden vector has a small last number. -/
theorem Hides.abs_dotProduct_line_le (h : Hides Us x) : |x ⬝ᵥ Us.line| ≤ √n / √(√n) ^ t :=
  h.2.abs_dotProduct_line_le.trans (by gcongr; exact div_le_self (Real.sqrt_nonneg _) (by simp))

/-- A hidden vector is tame, once it has been redrawn. Its weight is at most `n` times that of a uniform unit vector,
which is about `n ^ (-t / 4)`. -/
theorem Hides.tame (h : Hides Us x) (hn : 2 ≤ n) : Tame n t (n / √(√n) ^ t) (redraw Us x) :=
  (h.2.tame h.1 hn).mono le_rfl <| le_of_eq <| by
    rw [← mul_div_assoc, ← mul_div_assoc √n, Real.mul_self_sqrt n.cast_nonneg, mul_div_cancel₀ _ (by positivity)]

end PlantedClique.Pca
