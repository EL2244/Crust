import LinearLength.Background.Equations

/-!
# Dividing an equation by one of its coefficients

In an instance of 3LIN, we may divide each equation by its first coefficient. The other two remain uniform and
independent, and the noise is unchanged. Multiplying by a random nonzero element goes back.
-/

noncomputable section

namespace LinearLength

variable {K : Type} [Field K] {c : K}

/-- The multiple by `c` of the equation with the coefficients `1`, `r`, `r'` and the right-hand side `y`. -/
def scaled (c : K) : K × K × K → Equation K := fun (r, r', y) => (![c, c * r, c * r'], c * y)

/-- An equation divided by its first coefficient, which is then left out. -/
def divided : Equation K → K × K × K := fun (c, y) => (c 1 / c 0, c 2 / c 0, y / c 0)

theorem divided_scaled (ne : c ≠ 0) (equation : K × K × K) : divided (scaled c equation) = equation := by
  simp [divided, scaled, ne]

variable [Finite K]

/-- A noisy equation whose first coefficient is `1`. -/
def monicEquation (η : ℝ) (x : Fin 3 → K) : Law (K × K × K) := do
  let r ← nonzero K
  let r' ← nonzero K
  let y ← corrupt η (x 0 + r * x 1 + r' * x 2)
  return (r, r', y)

theorem corrupt_mul (ne : c ≠ 0) (η : ℝ) (y : K) : corrupt η (c * y) = (corrupt η y).map (c * ·) := by
  rw [corrupt_eq, corrupt_eq, Law.bind_map]
  refine Law.bind_congr _ fun corrupted => ?_
  cases corrupted
  · simp
  · exact (unif_map_mul ne).symm

theorem iid_fin_three {α : Type} (μ : Law α) :
    μ.iid (Fin 3) = μ.bind fun a => μ.bind fun b => μ.map fun c => ![a, b, c] := by
  simp only [Law.pi_finCons, Law.pi_of_isEmpty (fun _ : Fin 0 => μ) ![]]
  rfl

/-- A noisy equation is a random multiple of a monic one. -/
theorem noisyEquation_eq_scaled (η : ℝ) (x : Fin 3 → K) :
    noisyEquation (nonzero K) η x = (nonzero K).bind fun c => (monicEquation η x).map (scaled c) := by
  rw [noisyEquation_eq, iid_fin_three, Law.bind_bind]
  refine Law.bind_congr_support _ fun c drawn => ?_
  have ne : c ≠ 0 := mem_support_nonzero.1 drawn
  have value (r r' : K) : ∑ i, ![c, c * r, c * r'] i * x i = c * (x 0 + r * x 1 + r' * x 2) := by
    simp [Fin.sum_univ_three, mul_add, mul_assoc]
  conv_lhs => rw [← nonzero_map_mul ne]
  simp only [Law.bind_bind, Law.map_bind, value, corrupt_mul ne]
  rfl

/-- Dividing a noisy equation by its first coefficient leaves the other two uniform and independent. -/
theorem noisyEquation_map_divided (η : ℝ) (x : Fin 3 → K) :
    (noisyEquation (nonzero K) η x).map divided = monicEquation η x := by
  rw [noisyEquation_eq_scaled, Law.bind_map]
  refine (Law.bind_congr_support _ fun c drawn => ?_).trans (Law.bind_const ..)
  simp only [Law.map_map, divided_scaled (mem_support_nonzero.1 drawn), Law.map_id]

end LinearLength
