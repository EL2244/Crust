import ThresholdCircuits.Polynomial.Rectangle
import ThresholdCircuits.Networks.Kronecker
import Shared.LinearAlgebra.GrowthTactic

/-!
# A short functional separates the crossing from the short tensors

This is the one place where the theorem on crossings is used. If no integer functional of norm `64 ^ N` separated `N`
copies of the crossing from the symmetric tensors that save `6 N`, then transference would give a binary expansion of
the crossing over polynomially many of these tensors. The theorem forbids that.
-/

noncomputable section

namespace ThresholdCircuits.Auxiliary

open Finset Filter Matrix Transference

variable {α R : Type} {n k N : ℕ}

/-- A tensor whose indices are positions in a matrix is itself a matrix. -/
def toMatrix (T : Tensor N (α × α) R) : Matrix (Fin N → α) (Fin N → α) R := .of fun r c => T fun i => (r i, c i)

/-- The operator norm of that matrix. -/
def matrixNorm [Fintype α] : Seminorm ℝ (Tensor N (α × α) ℝ) :=
  .of (fun T => (toMatrix T).opNorm) (fun T T' => opNorm_add_le (toMatrix T) (toMatrix T'))
    fun t T => opNorm_smul t (toMatrix T)

theorem opNorm_toMatrix_le [Fintype α] {T : Tensor N (α × α) ℤ} {K : ℤ} (hK : 0 ≤ K) (h : ∀ o, |T o| ≤ K ^ N) :
    (toMatrix (toReal T)).opNorm ≤ (Fintype.card α * K) ^ N := by
  have line (o : (Fin N → α) → Fin N → α × α) : ∑ r, ‖(T (o r) : ℝ)‖ ≤ (Fintype.card α * K) ^ N :=
    (sum_le_sum (g := fun _ => (K : ℝ) ^ N) fun r _ => by rw [Real.norm_eq_abs]; exact_mod_cast h _).trans
      (by simp [mul_pow])
  have : (0 : ℝ) ≤ K := mod_cast hK
  exact opNorm_le_of_row_col_sums (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) this) N) (fun _ => line _) fun _ => line _

/-- The entries of the operator that swaps the wires. -/
def swap (n k : ℕ) (p : Position n k) : ℤ := if p.1 = ((p.2.2, p.2.1.2), p.2.1.1) then 1 else 0

/-- `N` copies of the swap are a crossing `X`, once the bits have been numbered. -/
theorem exists_crossing (hn : 4000 ≤ n) (k N : ℕ) :
    ∃ (X : Crossing) (rows columns : (Fin X.n₁ ⊕ Fin X.n₂ → Bool) ≃ (Fin N → TwoWires n k)),
      X.EndsConnectedBy (4 + 4 * η n) ∧ (toMatrix (power N (swap n k))).submatrix rows columns = 1 ∧
      ∀ T, IsShort T → ∃ G : X.Network,
        (G.IsIntegral ∧ G.length ≤ X.length - 6 * N) ∧ G.value = (toMatrix (toReal T)).submatrix rows columns := by
  let X := rectangle hn (Fintype.card (Fin N × (Fin n ⊕ Fin k))) (Fintype.card (Fin N × Fin n))
  let number : Fin N × Wire n k ≃ Fin X.n₁ ⊕ Fin X.n₂ :=
    (Equiv.prodSumDistrib ..).trans ((Fintype.equivFin _).sumCongr (Fintype.equivFin _))
  let copies : (Fin X.n₁ ⊕ Fin X.n₂ → Bool) ≃ (Fin N → Wire n k → Bool) :=
    (number.symm.arrowCongr (.refl Bool)).trans (Equiv.curry ..)
  let columns := copies.trans (Equiv.piCongrRight fun _ => column)
  refine ⟨X, copies.trans (Equiv.piCongrRight fun _ => row), columns, rectangle_connected .., ?_, fun T short => ?_⟩
  · ext r c
    change ∏ i, (if row (copies r i) = row (copies c i) then 1 else 0) = _
    by_cases same : r = c
    · rw [same, one_apply_eq]; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 (copies.injective.ne same)
      rw [one_apply_ne same]
      exact prod_eq_zero (mem_univ i) (ite_eq_right (row.injective.ne hi))
  · obtain ⟨S, y, H, drawing, le⟩ := HasLength.rename (loc' := X.legs) short
      (fun p => p.2.map (fun w => number (p.1, w)) fun w => number (p.1, w)) (by rintro ⟨i, (_ | _) | (_ | _)⟩ <;> rfl)
    obtain ⟨G, integral, length, value⟩ := drawing.exists_network
    refine ⟨G, ⟨integral, (length.trans le).trans_eq ?_⟩, Matrix.ext value⟩
    simp only [X, rectangle_length, crossingLength, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast; ring

/-- The condition on `θ` in the theorem on crossings, for `Γ = 2 ^ N²`, `δ = 4 ^ (-N)` and `θ = 1 / N`. -/
theorem errors_are_small (hN : 4 ≤ N) :
    4 * ((2 : ℝ) ^ (N ^ 2 : ℝ)) ^ (N : ℝ)⁻¹ * ((2 : ℝ) ^ (-2 * N : ℝ)) ^ (1 - (N : ℝ)⁻¹) ≤ 1 := by
  have large : (4 : ℝ) ≤ N := mod_cast hN
  calc _ = (2 : ℝ) ^ (2 + N ^ 2 * (N : ℝ)⁻¹ + -2 * N * (1 - (N : ℝ)⁻¹)) := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_mul two_pos.le (N ^ 2),
          Real.rpow_mul two_pos.le (-2 * N), Real.rpow_two]
        norm_num
    _ = 2 ^ (4 - N : ℝ) := by
      have : (N : ℝ) ≠ 0 := by linarith
      congr 1; field_simp; ring
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

/-- `F` vanishes on the symmetric tensors that have short networks and moderate entries. -/
def VanishesOnShort (F : Tensor N (Position n k) ℤ) : Prop :=
  ∀ T, IsSymmetric T → IsShort T → (∀ o, |T o| ≤ (8 * N ^ 3) ^ N) → pairing F T = 0

/-- **Separation.** Some integer functional of norm at most `64 ^ N` vanishes on the short tensors, and not on the
crossing. -/
theorem exists_separating_functional (crossing : CrossingTheorem) (hn : 4000 ≤ n) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ F : Tensor N (Position n k) ℤ,
      (∀ T : Tensor N _ ℝ, IsSymmetric T → |pairing F T| ≤ 64 ^ N * (toMatrix T).opNorm) ∧
      VanishesOnShort F ∧ pairing F (power N (swap n k)) ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card (TwoWires n k) = d + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  obtain ⟨e, he⟩ : ∃ e, Fintype.card (Position n k) = e := ⟨_, rfl⟩
  have loss : ∀ᶠ N : ℕ in atTop, 4 * (((N + 1) ^ e : ℕ) : ℝ) ^ 4 < 8 ^ N := by growth
  have sizes : ∀ᶠ N : ℕ in atTop,
      3 * N * (3 * (((N + 1) ^ e : ℕ) * ((d + 1) * (8 * N ^ 3)) ^ N)) ≤ (2 : ℝ) ^ (N ^ 2 : ℝ) := by growth
  have errors : ∀ᶠ N : ℕ in atTop, 3 * N * (3 * (8 ^ N)⁻¹) ≤ (2 : ℝ) ^ (-2 * N : ℝ) := by
    filter_upwards [show ∀ᶠ N : ℕ in atTop, (9 * N : ℝ) ≤ 2 ^ N by growth] with N le
    calc (3 * N * (3 * (8 ^ N)⁻¹) : ℝ) = 9 * N * 8⁻¹ ^ N := by rw [inv_pow]; ring
      _ ≤ 2 ^ N * 8⁻¹ ^ N := by gcongr
      _ = _ := by rw [← mul_pow, Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_neg two_pos.le]; norm_num
  have few : ∀ᶠ N : ℕ in atTop, 10 * (Nat.clog 2 ((N + 1) ^ e) : ℝ) ≤ N := by growth
  filter_upwards [eventually_ge_atTop 4, loss, sizes, errors, few] with N hN loss sizes errors few
  by_contra none
  obtain ⟨X, rows, columns, connected, identity, network⟩ := exists_crossing hn k N
  have norm_swap : (toMatrix (toReal (power N (swap n k)))).opNorm = 1 := by
    rw [← opNorm_submatrix_equiv _ rows columns, ← opNorm_one (n := Fin X.n₁ ⊕ Fin X.n₂ → Bool) (𝕜 := ℝ)]
    exact congrArg _ ((congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) identity).trans (by simp))
  -- Transference gives the binary expansion.
  obtain ⟨D, hD, T, Z, Y, mem, sum, digits⟩ := exists_binary_expansion matrixNorm
    (𝒢 := {T | IsSymmetric T ∧ IsShort T ∧ ∀ o, |T o| ≤ (8 * N ^ 3) ^ N}) (w := power N (swap n k))
    (dim := (N + 1) ^ e) (j₀ := 3 * N) (s := 64 ^ N) (δ := (8 ^ N)⁻¹) (B := ((d + 1) * (8 * N ^ 3)) ^ N)
    (by rw [he]) (by positivity) (by positivity) (by omega)
    (loss.trans_eq (by rw [← inv_pow, ← mul_pow]; norm_num))
    (fun T hT => ⟨hT.1, (opNorm_toMatrix_le (by positivity) hT.2.2).trans_eq (by rw [hd]; push_cast; rfl)⟩)
    ⟨isSymmetric_power _, norm_swap.trans_le (by rw [pow_mul]; norm_num)⟩
    fun F short zero => not_not.1 fun ne => none ⟨F, short, fun T h₁ h₂ h₃ => zero T ⟨h₁, h₂, h₃⟩, ne⟩
  choose G short value using fun i => network (T i) (mem i).2.1
  -- The theorem on crossings bounds its saving.
  have large : (4 : ℝ) ≤ N := mod_cast hN
  have total {f : Fin (3 * N) → ℝ} {b : ℝ} (h : ∀ j, f j ≤ b) : ∑ j, f j ≤ 3 * N * b :=
    (sum_le_sum fun j _ => h j).trans (by simp)
  have bound := crossing X _ (6 * N) D (3 * N) G (fun j => (toMatrix (Z j)).submatrix rows columns)
    (fun j => (toMatrix (Y j)).submatrix rows columns) _ _ _ connected short
    (by rw [← identity]; ext r c; simp only [Matrix.sum_apply]; exact sum _)
    (fun j => let ⟨c, hc⟩ := (digits j).1; (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨c, by ext r c; simp only [Matrix.sum_apply, value]; exact (hc _).symm⟩)
    ((total fun j => (opNorm_submatrix_equiv ..).trans_le (digits j).2.1).trans sizes)
    ((total fun j => (opNorm_submatrix_equiv _ rows columns).trans_le (digits j).2.2).trans errors)
    (Real.one_le_rpow one_le_two (by positivity)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)) (inv_pos.2 (by linarith))
    (inv_lt_one_of_one_lt₀ (by linarith)) (errors_are_small hN)
  have allowance : (4 + 4 * η n) * Nat.clog 2 D ≤ 5 * Nat.clog 2 ((N + 1) ^ e) :=
    mul_le_mul (by linarith [η_le hn]) (mod_cast Nat.clog_mono_right 2 hD) (Nat.cast_nonneg _) (by norm_num)
  rw [inv_mul_lt_iff₀ (by linarith)] at bound
  linarith [mul_le_mul_of_nonneg_left (η_le hn) (N.cast_nonneg : (0 : ℝ) ≤ N)]

end ThresholdCircuits.Auxiliary
