import Superlinear.Quantum.LocalOperators
import Superlinear.Quantum.Paths
import Shared.LinearAlgebra.Frobenius

/-! # Randomized rounding (Lemma 20.2, Step 3)

Shrink each local operator by the factor 1 - 2⁻ʲ, and round its entries up or down at random to O(j) binary digits. The
shrinking keeps the norms at most one, and the rounding keeps the mean of the product. So the shrunken product lies in
the convex hull of the rounded ones, and for any one linear functional some rounding is at least as good. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function

/-- Linear maps preserve averages, and an average of averages is an average. -/
theorem map_mem_convexHull {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {S : Set V}
    {S' : Set W} {v : V} (f : V →ₗ[ℝ] W) (h : v ∈ convexHull ℝ S) (each : ∀ u ∈ S, f u ∈ convexHull ℝ S') :
    f v ∈ convexHull ℝ S' :=
  convexHull_min each ((convex_convexHull ℝ S').linear_preimage f) h

/-- A complex number is an average of the grid points around it. -/
theorem mem_convexHull_dyadic (h : ℕ) (z : ℂ) : z ∈ convexHull ℝ {z' | IsDyadic h z' ∧ ‖z' - z‖ ≤ 2 / 2 ^ h} := by
  have grid : (0 : ℝ) < 2 ^ h := by positivity
  let near (r : ℝ) : Set ℝ := {r' | (∃ n : ℤ, r' = n / 2 ^ h) ∧ |r' - r| ≤ 1 / 2 ^ h}
  have round (r : ℝ) : r ∈ convexHull ℝ (near r) := by
    have below : (⌊r * 2 ^ h⌋ : ℝ) / 2 ^ h ≤ r := (div_le_iff₀ grid).2 (Int.floor_le _)
    have above : r ≤ (⌊r * 2 ^ h⌋ : ℝ) / 2 ^ h + 1 / 2 ^ h := by
      rw [← add_div, le_div_iff₀ grid]
      exact (Int.lt_floor_add_one _).le
    refine segment_subset_convexHull ?_ ?_ (Icc_subset_segment ⟨below, above⟩)
    · exact ⟨⟨_, rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨⌊r * 2 ^ h⌋ + 1, by simp [add_div]⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have both : z ∈ convexHull ℝ (near z.re ×ℂ near z.im) := (Complex.convexHull_reProdIm _ _).ge ⟨round _, round _⟩
  refine convexHull_mono ?_ both
  rintro z' ⟨⟨⟨m, re⟩, nearRe⟩, ⟨n, im⟩, nearIm⟩
  exact ⟨⟨m, n, re, im⟩, (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add nearRe nearIm).trans_eq (by ring))⟩

/-- A matrix of norm at most one stays so if it is shrunk a little and its entries are then moved by much less. -/
theorem opNorm_le_one_of_near {n : Type} [Fintype n] {M R : Op n} {ε η : ℝ} (hM : M.opNorm ≤ 1) (hε : ε ≤ 1)
    (hη : 0 ≤ η) (small : Fintype.card n * η ≤ ε) (near : ∀ a b, ‖R a b - (1 - ε) • M a b‖ ≤ η) : R.opNorm ≤ 1 := by
  have change : (R - (1 - ε) • M).frobeniusNorm ≤ Fintype.card n * η := by
    rw [← Real.sqrt_mul_self (Fintype.card n).cast_nonneg]
    exact frobeniusNorm_le_of_norm_apply_le hη near
  have shrunk : ((1 - ε) • M).opNorm ≤ 1 - ε := by
    rw [opNorm_real_smul, abs_of_nonneg (sub_nonneg.2 hε)]
    exact mul_le_of_le_one_right (sub_nonneg.2 hε) hM
  linarith [opNorm_sub_opNorm_le R ((1 - ε) • M), opNorm_le_frobeniusNorm (R - (1 - ε) • M)]

variable {α : Type} [Bits α] {ι : Type} [Fintype ι] [DecidableEq ι] {k m : ℕ}

/-- The operators `T x` have norm at most one, and they are a sum over paths that a circuit of `s` gates follows. -/
structure IsRounded (s : ℕ) (T : α → Op (ι → Bool)) : Prop where
  norm : ∀ x, (T x).opNorm ≤ 1
  paths : HasPaths T s

/-- Rounding one local operator. -/
theorem IsLocal.mem_convexHull {F : α → Op (ι → Bool)} (h : IsLocal k F) (j : ℕ) :
    (1 - 1 / 2 ^ j : ℝ) • F ∈ convexHull ℝ {F' | IsRounded (pathCost k (j + k + 1)) F'} := by
  obtain ⟨κ, _, _, w, control, M, small, isBit, norm, hF⟩ := h
  -- The operator is a linear function of the entries, and these are rounded independently.
  let operator : (F2 → (κ → Bool) → (κ → Bool) → ℂ) →ₗ[ℂ] α → Op (ι → Bool) :=
    { toFun R x := onWires w (of (R (control x)))
      map_add' R R' := funext fun x => onWires_add w (of (R (control x))) (of (R' (control x)))
      map_smul' c R := funext fun x => onWires_smul w (of (R (control x))) c }
  let shrunken := (1 - 1 / 2 ^ j : ℝ) • fun b u v => M b u v
  have entries : shrunken ∈ convexHull ℝ (Set.univ.pi fun b => Set.univ.pi fun u => Set.univ.pi fun v =>
      {z | IsDyadic (j + k + 1) z ∧ ‖z - shrunken b u v‖ ≤ 2 / 2 ^ (j + k + 1)}) := by
    simp only [convexHull_pi, Set.mem_univ_pi, mem_convexHull_dyadic, implies_true]
  rw [show F = operator.restrictScalars ℝ fun b u v => M b u v from funext hF, ← LinearMap.map_smul]
  refine map_mem_convexHull _ entries fun R rounded => subset_convexHull ℝ _ ?_
  simp only [Set.mem_univ_pi] at rounded
  have contraction (b : F2) : (of (R b)).opNorm ≤ 1 := by
    refine opNorm_le_one_of_near (norm b) ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) (by positivity) ?_
      fun u v => (rounded b u v).2
    calc (Fintype.card (κ → Bool) : ℝ) * (2 / 2 ^ (j + k + 1)) = 2 ^ Fintype.card κ * (2 / 2 ^ (j + k + 1)) := by simp
      _ ≤ 2 ^ k * (2 / 2 ^ (j + k + 1)) := by gcongr; exact one_le_two
      _ = 1 / 2 ^ j := by rw [pow_succ, pow_add]; field_simp
  exact ⟨fun x => (opNorm_onWires_le w _).trans (contraction _), hasPaths_onWires w small isBit (fun b => of (R b))
    (fun b u v => (rounded b u v).1) fun b u v => (norm_apply_le_opNorm _ u v).trans (contraction b)⟩

/-- **Step 3.** A product is linear in each factor, so the factors can be rounded one after the other. -/
theorem IsLocalProduct.mem_convexHull {T : α → Op (ι → Bool)} (h : IsLocalProduct k T m) (j : ℕ) :
    (1 - 1 / 2 ^ j : ℝ) ^ m • T ∈ convexHull ℝ {T' | IsRounded (m * (pathCost k (j + k + 1) + 5)) T'} := by
  induction h with
  | one => rw [pow_zero, one_smul]; exact subset_convexHull ℝ _ ⟨fun _ => opNorm_one_le, .one⟩
  | @step F T m first _ ih =>
    rw [← Pi.mul_def, pow_succ', mul_smul_mul_comm]
    refine map_mem_convexHull (.mulRight ℝ ((1 - 1 / 2 ^ j : ℝ) ^ m • T)) (first.mem_convexHull j) fun F' hF' => ?_
    refine map_mem_convexHull (.mulLeft ℝ F') ih fun T' hT' => ?_
    refine subset_convexHull ℝ _ ⟨fun x => opNorm_mul_le_one (hF'.norm x) (hT'.norm x), ?_⟩
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (m * _)]
    exact hF'.paths.mul hT'.paths

/-- Shrinking `q = 2 ^ (j + 1)` operators by 1 - 1/q each loses at most a factor 4. -/
theorem quarter_le_shrinking (j : ℕ) : 1 / 4 ≤ (1 - 1 / 2 ^ (j + 1) : ℝ) ^ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have half : (1 / 2 ^ (j + 1 + 1) : ℝ) = 1 / 2 ^ (j + 1) / 2 := by rw [pow_succ _ (j + 1), div_div]
    rw [half, pow_succ' (2 : ℕ) (j + 1), pow_mul]
    refine ih.trans (pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))) ?_ _)
    generalize (1 / 2 ^ (j + 1) : ℝ) = ε
    nlinarith [sq_nonneg ε]

end Superlinear.Quantum
