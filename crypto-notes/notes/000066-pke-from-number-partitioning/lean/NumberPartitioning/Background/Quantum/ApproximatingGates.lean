import NumberPartitioning.Background.Quantum.Amplification
import Shared.Complexity.Circuit.Numbers
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# Any real gate, to `t` bits, from `O(t)` Toffoli and Hadamard gates

A real number between `-1` and `1` is nearly the mean of a sign that compares `t` random bits with a threshold. So the
entries of the gate can be had as amplitudes, and amplitude amplification does the rest.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Function Shared.Quantum Complexity
open Fintype (card)
open scoped Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The mean of `2 ^ t` signs, of which the first `θ` are negative, comes near any number between `-1` and `1`. -/
theorem exists_threshold {c : ℝ} (h : |c| ≤ 1) (t : ℕ) :
    ∃ θ < 2 ^ t, |(∑ n : Fin (2 ^ t), if n.val < θ then -1 else 1) / 2 ^ t - c| ≤ 2 / 2 ^ t := by
  have pos : (0 : ℝ) < 2 ^ t := by positivity
  have upper := mul_le_mul_of_nonneg_left (abs_le.1 h).2 pos.le
  have lower := mul_le_mul_of_nonneg_left (abs_le.1 h).1 pos.le
  obtain ⟨θ, lt, below, above⟩ : ∃ θ < 2 ^ t, 2 ^ t * (1 - c) / 2 ≤ (θ : ℕ) + 1 ∧ (θ : ℕ) ≤ 2 ^ t * (1 - c) / 2 + 1 := by
    have top : ⌈2 ^ t * (1 - c) / 2⌉₊ ≤ 2 ^ t := Nat.ceil_le.2 (by push_cast; linarith)
    refine ⟨⌈2 ^ t * (1 - c) / 2⌉₊ - 1, by have := Nat.two_pow_pos t; omega, ?_, ?_⟩
    · rw [← Nat.cast_succ]
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    · exact (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.ceil_lt_add_one (by linarith)).le
  have sign (n : ℕ) : (if n < θ then -1 else 1 : ℝ) = 1 - 2 * if n < θ then 1 else 0 := by split_ifs <;> norm_num
  have total : (∑ n : Fin (2 ^ t), if n.val < θ then -1 else 1 : ℝ) = 2 ^ t - 2 * θ := by
    simp only [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right lt.le]
    simp
  refine ⟨θ, lt, ?_⟩
  rw [total, div_sub' pos.ne', abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) pos.le

/-- A small table of real amplitudes, to `t` bits. -/
theorem exists_near_table {φ : (ι → Bool) → ℝ} (few : card ι ≤ 8) (h : ∀ x, |φ x| ≤ 1) (t : ℕ) :
    ∃ φ' : (ι → Bool) → ℝ, BlockEncoded toffoliHadamard (diagonal fun x => (φ' x : ℂ)) (2 ^ 16 * (t + 1)) ∧
      ∀ x, |φ' x - φ x| ≤ 2 / 2 ^ t := by
  choose θ lt near using fun x => exists_threshold (h x) t
  have coins : IsProj fun (z : ι ⊕ Fin t → Bool) i => F2.ofBool (z (.inr i)) := by fun_prop
  have entry : IsProj fun (z : ι ⊕ Fin t → Bool) i => z (.inl i) := by fun_prop
  have test := (hasCirc_num_lt t).comp
    ((coins.hasCirc (s := 0)).prodMk ((HasCirc.table fun x => bin t (θ x)).comp_proj entry))
  have sign := BlockEncoded.of_implementable (implementable_signOracle subset_rfl test)
  refine ⟨_, (sign.average_diagonal.mono ?_).congr (congrArg diagonal (funext fun x => ?_)), near⟩
  · have table : 2 ^ card ι * (card ι + 2 * t) ≤ 2 ^ 8 * (8 + 2 * t) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right two_pos few) (by omega)
    simp only [len_fun, len_bool, len_F2, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_one]
    omega
  · let digits : Fin (2 ^ t) ≃ (Fin t → Bool) := (binEquiv t).trans
      ⟨fun x i => F2.toBool (x i), fun v i => F2.ofBool (v i), fun _ => by simp, fun _ => by simp⟩
    have value (n : Fin (2 ^ t)) : (num fun i => F2.ofBool (digits n i)) = n :=
      (congrArg num (funext fun i => F2.ofBool_toBool _)).trans (num_bin n.2)
    rw [← digits.sum_comp]
    simp [value, num_bin (lt _), apply_ite Complex.ofReal]

/-- A circuit of `s` Toffoli and Hadamard gates and ancillas applies `U` to within `ε`. -/
def Approximable (U : Op (ι → Bool)) (s : ℕ) (ε : ℝ) : Prop := ∃ B, BlockEncoded toffoliHadamard B s ∧ (B - U).opNorm ≤ ε

/-- **One gate** with real entries, on at most four qubits. -/
theorem approximable_of_real {U : Op (ι → Bool)} (few : card ι ≤ 4) (unitary : IsUnitary U)
    (real : ∀ y x, ∃ c : ℝ, U y x = c) (t : ℕ) : Approximable U (2 ^ 52 * (t + 1)) (2 ^ 25 / 2 ^ t) := by
  choose O hO using real
  have hU := IsPartialIsometry.of_isometry unitary
  have small (y x : ι → Bool) : |2 ^ card ι * faint (card ι) * O y x| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_faint_le _) (abs_nonneg _)
      (by simpa [hO] using (norm_apply_le_opNorm U y x).trans hU.opNorm_le_one)
  obtain ⟨φ, table, near⟩ := exists_near_table (ι := ι ⊕ ι) (by simp; omega) (fun z => small (z ∘ .inr) (z ∘ .inl)) t
  let M : Op (ι → Bool) := of fun y x => (φ (Sum.elim x y) : ℂ)
  have entries (y x : ι → Bool) : ‖(M - ((2 ^ card ι * faint (card ι) : ℝ) : ℂ) • U) y x‖ ≤ 2 / 2 ^ t := by
    rw [Matrix.sub_apply, Matrix.smul_apply, hO, smul_eq_mul, ← Complex.ofReal_mul, show M y x = φ (Sum.elim x y) from rfl,
      ← Complex.ofReal_sub, Complex.norm_real]
    exact near _
  have line {f : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ 2 / 2 ^ t) : ∑ x, f x ≤ 2 ^ 4 * (2 / 2 ^ t) := calc
    _ ≤ 2 ^ card ι * (2 / 2 ^ t) := (Finset.sum_le_sum fun x _ => h x).trans (by simp)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two few) (by positivity)
  obtain ⟨B, circuit, error⟩ := BlockEncoded.of_entries (M := M) (table.congr (by simp [M])) (by omega) hU
    (opNorm_le_of_row_col_sums (by positivity) (fun y => line (entries y)) fun x => line (entries · x))
  refine ⟨B, circuit.mono ?_, error.trans ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : card ι + 1 ≤ 5))).trans (by omega)
  · have rounds : (15 : ℝ) ^ (card ι + 1) ≤ 15 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem opNorm_onWires_le (w : κ ↪ ι) (A : Op (κ → Bool)) : (onWires w A).opNorm ≤ A.opNorm := by
  let split (y : ι → Bool) := (y ∘ w, overwrite w (fun _ => false) y)
  have injective : Injective split := LeftInverse.injective (g := fun p => overwrite w p.1 p.2) fun y => by simp [split]
  have inside : onWires w A = (A ⊗ₖ (1 : Op (ι → Bool))).submatrix split split := by
    ext y x
    have agree : (split y).2 = (split x).2 ↔ ∀ i, i ∉ Set.range w → y i = x i := by
      change overwrite w (fun _ => false) y = overwrite w (fun _ => false) x ↔ _
      rw [eq_overwrite_iff, overwrite_comp, and_iff_left rfl]
      exact forall₂_congr fun i hi => by rw [overwrite_of_notMem _ _ _ hi]
    rw [submatrix_apply, kroneckerMap_apply]
    by_cases h : ∀ i, i ∉ Set.range w → y i = x i
    · rw [onWires_of_agree w A h, agree.2 h, one_apply_eq, mul_one]
    · rw [onWires_of_not_agree w A h, one_apply_ne (mt agree.1 h), mul_zero]
  rw [inside]
  exact (opNorm_submatrix_le _ injective injective).trans (opNorm_kronecker_one_le A)

protected theorem Approximable.onWires {U : Op (κ → Bool)} {s : ℕ} {ε : ℝ} (w : κ ↪ ι) :
    Approximable U s ε → Approximable (onWires w U) s ε
  | ⟨B, circuit, error⟩ => ⟨_, circuit.onWires w, by rw [← onWires_sub]; exact (opNorm_onWires_le w _).trans error⟩

protected theorem Approximable.mul {U V : Op (ι → Bool)} {s t : ℕ} {ε δ : ℝ} (unitary : IsUnitary U) :
    Approximable U s ε → Approximable V t δ → Approximable (U * V) (s + t) (ε + δ)
  | ⟨_, first, hU⟩, ⟨_, second, hV⟩ => ⟨_, first.mul second,
    (opNorm_mul_sub_mul_le (opNorm_le_one_of_isometry unitary) second.opNorm_le_one).trans (add_le_add hU hV)⟩

end NumberPartitioning
