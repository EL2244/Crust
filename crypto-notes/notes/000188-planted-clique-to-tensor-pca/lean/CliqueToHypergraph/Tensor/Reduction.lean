import CliqueToHypergraph.Tensor.FromTable
import CliqueToHypergraph.Tensor.Digits
import CliqueToHypergraph.Clique.Subsets

/-!
# A planted table is essentially an instance of tensor PCA

We turn the table into a Gaussian tensor. Then, as in the proof of Theorem 5.1, we rotate it, run the solver, rotate
the answer back, and output its large coordinates. The noise and the rotation are fixed and built into the circuit.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset MeasureTheory

namespace Pca

variable {P n : ℕ}

/-- The solver for tables that is made from a solver `A` for tensors, with its noise fixed. -/
def tableSolver (A : Tensor P n ℝ → Fin n → ℝ) (s : ℕ) (noise : Tensor P n ℝ) (x : Tensor (P + 2 * (P + 1)) n Bool) :
    Fin n → Bool :=
  largeCoordinates s (A (tensorOfTable x noise))

/-- It has a small circuit, whatever real numbers the noise and the rotation consist of. -/
theorem localCirc_tableSolver (P : ℕ) : ∃ K : ℕ, ∀ n s W Z : ℕ, 2 ≤ Z → n ≤ Z → W ≤ Z →
    ∀ solve : Tensor P n (Numeral W) → Fin n → Numeral W, HasCirc solve W → ∀ O noise,
      LocalCirc (tableSolver (rotated (answer solve) O) s noise) (Z ^ K) := by
  apply Exists.intro
  intro n s W Z hZ hn hW solve small O noise
  refine .pi fun v => Easy.localCirc ?_
  simp only [rotated, Matrix.mulVec, dotProduct, answer, tensorOfTable]
  easy [EasyReal.value, EasyReal.numeral, localCirc_call (localCirc_apply small.localCirc _)]

open Classical in
theorem isTest_rich {A : Tensor P n ℝ → Fin n → ℝ} (hA : Measurable A) (T : ℝ) (S : Finset (Fin n)) (s : ℕ) :
    IsTest fun t => if Rich T S (marked (largeCoordinates s (A t))) then 1 else 0 := by
  have : Measurable fun t => largeCoordinates s (A t) := by unfold largeCoordinates; fun_prop
  exact .indicator ((Measurable.of_discrete (f := fun V => Rich T S (marked V))).comp this)

/-- It finds a rich set nearly as often as `A` finds the indicator of the hidden set. -/
theorem success_le_tableSolver : ∃ K : ℕ, ∀ (P n : ℕ) (A : Tensor P n ℝ → Fin n → ℝ) (S : Finset (Fin n)) (θ T : ℝ),
    K ≤ n → Measurable A → 0 < S.card → 200 * T ≤ S.card → S.card ≤ √n → |θ| ≤ 1 →
      success A (θ * gain P n S.card) (signal S) - 0.01 ≤ ∫ noise,
        (plantedTable _ θ S).pr (fun x => Rich T S (marked (tableSolver A S.card noise x))) ∂stdGaussian _ := by
  classical
  obtain ⟨K, close⟩ := tensorOfTable_close
  refine ⟨K, fun P n A S θ T large hA pos dense sparse hθ => ?_⟩
  have test := isTest_rich hA T S S.card
  have close := (abs_sub_le_iff.1 (close P n S θ large pos sparse hθ _ test)).2
  rw [ex_integral _ _ fun x => test.comp (measurable_tensorOfTable x)] at close
  refine le_trans (sub_le_sub_right (integral_mono (isTest_overlaps hA _ _).integrable
    (test.comp (measurable_spiked _ _)).integrable fun noise => ?_) _) (sub_le_comm.1 close)
  dsimp only
  split_ifs with overlaps rich
  exacts [le_rfl, (rich (rich_largeCoordinates pos overlaps dense)).elim, zero_le_one, le_rfl]

theorem gain_eq (P n s : ℕ) : gain P n s = 3 / 5 * ((s / √n) ^ (2 * (P + 1)) * √s ^ P) := by
  rw [gain, div_pow, pow_mul (√n), Real.sq_sqrt n.cast_nonneg]
  ring

end Pca

open Pca in
/-- A solver for tensor PCA of order `P` solves planted tables of some order `P + m`. A bias `θ₀` on a set of size `s`
is enough for the strength `θ₀ (s / √n) ^ m s ^ (P / 2) / 2`. -/
theorem tableSolvable_of_pcaSolvable (P : ℕ) : ∃ m K : ℕ, ∀ (n s W Z : ℕ) (strength θ₀ p : ℝ),
    K ≤ n → n ≤ Z → W ≤ Z → K * √(√n) ≤ s → s ≤ √n → θ₀ ≤ 1 →
    0 ≤ strength → strength ≤ θ₀ * (s / √n) ^ m * √s ^ P / 2 → PcaSolvable P n strength W p →
      ∃ θ, |θ| ≤ θ₀ ∧ TableSolvable (P + m) n s θ (Z ^ K) (p - 0.01) := by
  obtain ⟨K₁, circuit⟩ := localCirc_tableSolver P
  obtain ⟨K₂, finds⟩ := success_le_tableSolver
  refine ⟨2 * (P + 1), K₁ + K₂ + 200, ?_⟩
  rintro n s W Z strength θ₀ p large hn hW dense sparse hθ₀ nonneg weak ⟨solve, small, solves⟩
  have : NeZero n := ⟨by omega⟩
  have root : 1 ≤ √n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
  replace dense : 200 * √(√n) ≤ s :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (Real.sqrt_nonneg _)) dense
  have pos : (0 : ℝ) < s := by linarith [Real.one_le_sqrt.2 root]
  have fits : s ≤ n := Nat.cast_le.1 <|
    sparse.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) root).trans_eq (Real.mul_self_sqrt n.cast_nonneg))
  -- Choose the bias that gives exactly the solver's strength.
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ θ₀ ∧ θ * gain P n s = strength := by
    rw [gain_eq]
    rw [mul_assoc] at weak
    have scale : 0 < (s / √n) ^ (2 * (P + 1)) * √s ^ P := by have := one_pos.trans_le root; positivity
    generalize (s / √n) ^ (2 * (P + 1)) * √s ^ P = c at weak scale
    refine ⟨strength / (3 / 5 * c), ?_, by field_simp⟩
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hA := measurable_answer solve
  -- Fix the rotation, and then the noise.
  obtain ⟨O, rotation⟩ := exists_rotated_solver hA (θ * gain P n s) (uniformSubset n s) (x := signal) fun S hS =>
    signal_unit ((card_of_mem_uniformSubset fits hS).symm ▸ Nat.cast_pos.1 pos)
  obtain ⟨noise, fixed⟩ := exists_ex_integral_le (uniformSubset n s) (stdGaussian (Fin P → Fin n)) fun S =>
    .ex (plantedTable _ θ S) fun x =>
      (isTest_rich (measurable_rotated hA O) (√(√n)) S s).comp (measurable_tensorOfTable x)
  refine ⟨θ, hθ, _, (circuit n s W Z (by omega) hn hW solve small O noise).mono
    (Nat.pow_le_pow_right (by omega) (by omega)), le_trans ?_ fixed⟩
  calc p - 0.01
      ≤ (uniformSubset n s).ex fun S => success (rotated (answer solve) O) (θ * gain P n s) (signal S) - 0.01 := by
        rw [Law.ex_sub, Law.ex_const]
        exact sub_le_sub_right ((solves.trans_eq (pr_overlaps_eq hA _)).trans rotation) _
    _ ≤ _ := Law.ex_mono_support _ fun S hS => by
        obtain rfl := card_of_mem_uniformSubset fits hS
        exact finds P n _ S θ _ (by omega) (measurable_rotated hA O) (Nat.cast_pos.1 pos) dense sparse (hθ.trans hθ₀)

end CliqueToHypergraph
