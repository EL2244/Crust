import NumberPartitioning.Background.Quantum.Residues

/-!
# The quantum Fourier transform modulo a power of two

This is the textbook circuit. A Hadamard gate turns the highest digit of the input into the lowest digit of the output, a
phase couples that digit to the remaining input, and the remaining digits are transformed in the same way.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Shared.Quantum Complexity Cryptography
open scoped Kronecker Real FourierTransform

/-- The Fourier transform on numbers of `t` bits. -/
def fourierTransform (t : ℕ) : Op (Str t) := of fun y x => (((√2)⁻¹ : ℝ) : ℂ) ^ t * 𝐞 (num x * num y / 2 ^ t)

/-- The Hadamard gate. -/
def hadamardBit : Op F2 := of fun y x => (((√2)⁻¹ : ℝ) : ℂ) * (-1) ^ (x.val * y.val)

theorem isIsometry_hadamardBit : IsIsometry hadamardBit := by
  have orthogonal : ∀ x x' : F2,
      ∑ y : F2, (-1 : ℤ) ^ (x.val * y.val) * (-1) ^ (x'.val * y.val) = if x = x' then 2 else 0 := by
    decide
  ext x x'
  calc (hadamardBitᴴ * hadamardBit) x x'
      = (((√2)⁻¹ : ℝ) : ℂ) * ((√2)⁻¹ : ℝ) * (∑ y : F2, (-1 : ℤ) ^ (x.val * y.val) * (-1) ^ (x'.val * y.val) : ℤ) := by
        rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [hadamardBit]
        ring
    _ = (1 : Op F2) x x' := by
        rw [invSqrtTwo_mul_self, orthogonal, Matrix.one_apply]
        split_ifs <;> norm_num

/-- Splitting off the highest digit only renames qubits. -/
theorem isWiring_snocEquiv (t : ℕ) : IsWiring (Fin.snocEquiv fun _ : Fin (t + 1) => F2).symm := by
  convert ((IsWiring.renumber (α := F2) (Fin.revPerm (n := t + 1))).trans .uncons).trans
    (IsWiring.refl.prod (.renumber Fin.revPerm)) using 1
  ext x <;> simp [Fin.init, Fin.tail, Fin.rev_succ]

theorem num_eq_lowest_add {t : ℕ} (y : Str (t + 1)) : num y = (y 0).val + 2 * num fun i : Fin t => y i.succ := by
  rw [num, num, Fin.sum_univ_succ, Finset.mul_sum]
  exact congrArg₂ (· + ·) (mul_one _) (Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ]; ring)

/-- The recursion of Cooley and Tukey. -/
theorem fourierTransform_succ {t : ℕ} (y x : Str (t + 1)) : fourierTransform (t + 1) y x =
    fourierTransform t (fun i => y i.succ) (Fin.init x) * (𝐞 (1 / 2 ^ (t + 1)) : ℂ) ^ ((y 0).val * num (Fin.init x)) *
      hadamardBit (y 0) (x (Fin.last t)) := by
  simp only [fourierTransform, hadamardBit, of_apply]
  rw [num_succ x, num_eq_lowest_add y]
  generalize (x (Fin.last t)).val = a, num (Fin.init x) = n, (y 0).val = b, (num fun i : Fin t => y i.succ) = k
  have half : (𝐞 2⁻¹ : ℂ) = -1 := by rw [Real.fourierChar_apply, show 2 * π * 2⁻¹ = π by ring, Complex.exp_pi_mul_I]
  have angle : ((2 ^ t * a + n : ℕ) * (b + 2 * k : ℕ) / 2 ^ (t + 1) : ℝ) =
      n * k / 2 ^ t + (b * n) • (1 / 2 ^ (t + 1) : ℝ) + (a * b) • (2⁻¹ : ℝ) + (a * k) • 2 • (2⁻¹ : ℝ) := by
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  simp only [angle, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_mul, Circle.coe_pow, half, neg_one_sq]
  ring

theorem applies_fourierTransform : ∀ t : ℕ, Applies (fourierTransform t) (2 ^ 38 * t ^ 3)
  | 0 => ((Applies.one (Str 0)).mono (by simp)).congr fun y x => by
    rw [Subsingleton.elim y x, one_apply_eq]
    simp [fourierTransform, num]
  | t + 1 => by
    have first := (Applies.of_isometry isIsometry_hadamardBit).kronecker (Applies.one (Str t))
    have masked : HasCirc (fun v : F2 × Str t => v.1 • v.2) _ :=
      (hasCirc_wiring IsProj.id.fst).smul (hasCirc_wiring IsProj.id.snd)
    have phase := (hasAmplitude_pow (𝐞 (1 / 2 ^ (t + 1))).norm_coe t).comp masked
    have rest := (Applies.one F2).kronecker (applies_fourierTransform t)
    refine ((((rest.mul phase).mul first).rewire .uncons (isWiring_snocEquiv t)).mono ?_).congr fun y x => ?_
    · simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
      linarith [Nat.zero_le (t ^ 2), Nat.zero_le t]
    · have mask (b : F2) (x : Str t) : num (b • x) = b.val * num x := by
        have digit : ∀ b c : F2, (b * c).val = b.val * c.val := by decide
        simp only [num, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, digit, mul_assoc]
      rw [fourierTransform_succ, submatrix_apply, Matrix.mul_apply]
      simp [mul_diagonal, Fintype.sum_prod_type, Matrix.one_apply, mask, Fin.tail_def]

end NumberPartitioning
