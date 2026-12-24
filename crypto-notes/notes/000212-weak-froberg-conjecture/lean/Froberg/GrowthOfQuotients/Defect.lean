import Froberg.Dual.Graded
import Froberg.Dual.LeadingCoefficients
/-!
# The defect

For degrees a < b and a growth factor μ, the defect (8.1) of a module M is

    δ(M, μ) = max_Q (dim Q_b - μ dim Q_a),

where Q runs through the quotient modules of M. It vanishes if no quotient grows by more than the factor μ.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-- The inequality δ(M, μ) ≤ b, for two degrees that differ by `j` and for the variables `v`. Here `T` is the
component of M in the higher degree, `P` is that of a quotient, and `lowerBy v j P` is the least that this quotient
can keep in the lower degree. -/
def DefectLE {σ : Type} (v : σ → End F M) (T : Submodule F M) (j : ℕ) (μ b : ℝ) : Prop :=
  ∀ P : Submodule F M, P ≤ T → dim P ≤ μ * dim (lowerBy v j P) + b

section
variable {σ σ' : Type}

theorem DefectLE.nonneg {v : σ → End F M} {T : Submodule F M} {j : ℕ} {μ b : ℝ} (h : DefectLE v T j μ b) : 0 ≤ b := by
  have := h ⊥ bot_le
  rwa [lowerBy_bot, dim_bot, mul_zero, zero_add] at this

theorem DefectLE.mono {v : σ → End F M} {T T' : Submodule F M} {j : ℕ} {μ μ' b b' : ℝ}
    (h : DefectLE v T j μ b) (hT : T' ≤ T) (hμ : μ ≤ μ') (hb : b ≤ b') : DefectLE v T' j μ' b' := fun P hP =>
  (h P (hP.trans hT)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hμ (dim_nonneg _)) hb)

/-- The defect bounds the growth of the quotient with the components `P` and `Q`. -/
theorem DefectLE.dim_le_of_le {v : σ → End F M} {T P Q : Submodule F M} [FiniteDimensional F Q] {j : ℕ} {μ b : ℝ}
    (h : DefectLE v T j μ b) (hμ : 0 ≤ μ) (hP : P ≤ T) (hd : lowerBy v j P ≤ Q) : dim P ≤ μ * dim Q + b := by
  grw [h P hP, dim_mono hd]

/-- With more variables there are fewer quotient modules. -/
theorem DefectLE.more_variables [Finite σ'] {v : σ → End F M} {v' : σ' → End F M} {T : Submodule F M}
    [FiniteDimensional F T] {j : ℕ} {μ b : ℝ} (h : DefectLE v T j μ b) (hμ : 0 ≤ μ) (hv : ∀ i, ∃ i', v i = v' i') :
    DefectLE v' T j μ b := fun P hP =>
  have := Submodule.finiteDimensional_of_le hP
  h.dim_le_of_le hμ hP (lowerBy_le_of_subfamily hv j P)

/-- At μ = 0 the defect is the dimension in the higher degree. -/
theorem defectLE_zero_iff {v : σ → End F M} {T : Submodule F M} [FiniteDimensional F T] {j : ℕ} {b : ℝ} :
    DefectLE v T j 0 b ↔ dim T ≤ b := by
  simp only [DefectLE, zero_mul, zero_add]
  exact ⟨fun h => h T le_rfl, fun h P hP => (dim_mono hP).trans h⟩

end

variable {G : ℕ → Submodule F M}

/-- A quotient of a module has no larger a defect than the module. -/
theorem DefectLE.of_embedding {σ : Type} [Finite σ] {Θ : M →ₗ[F] M'} {v : σ → End F M} {v' : σ → End F M'}
    {T : Submodule F M} [FiniteDimensional F T] {T' : Submodule F M'} {j : ℕ} {μ b : ℝ} (h : DefectLE v' T' j μ b)
    (hμ : 0 ≤ μ) (hv : ∀ i, Intertwines G Θ (v i) (v' i)) {s : ℕ} (hT : T ≤ G s) (hm : ∀ m ∈ T, Θ m ∈ T')
    (hi : ∀ m ∈ T, Θ m = 0 → m = 0) : DefectLE v T j μ b := by
  intro P hP
  have := Submodule.finiteDimensional_of_le hP
  calc dim P = dim (P.map Θ) := (dim_map_eq Θ fun m h => hi m (hP h)).symm
    _ ≤ μ * dim (lowerBy v' j (P.map Θ)) + b := h _ (Submodule.map_le_iff_le_comap.2 fun m h => hm m (hP h))
    _ = μ * dim ((lowerBy v j P).map Θ) + b := by rw [map_lowerBy_of_intertwines hv (hP.trans hT)]
    _ ≤ μ * dim (lowerBy v j P) + b := by grw [dim_map_le]

/-- The defect of a direct sum of `r` copies is at most `r` times that of one. -/
theorem DefectLE.copies {σ : Type} [Finite σ] {v : σ → End F M} {T : Submodule F M} [FiniteDimensional F T] {j : ℕ}
    {μ b : ℝ} (h : DefectLE v T j μ b) (hμ : 0 ≤ μ) (r : ℕ) :
    DefectLE (fun i => diag (Fin r) (v i)) (vectors (Fin r) T) j μ (r * b) := by
  intro P hP
  have := Submodule.finiteDimensional_of_le hP
  let v' (i : σ) : End F (Fin r → M) := diag (Fin r) (v i)
  -- The leading coefficients at each index form a quotient of one copy.
  have isModule (a : Fin r) : lowerBy v j (leading P a) ≤ leading (lowerBy v' j P) a :=
    lowerBy_le (fun j => leading (lowerBy v' j P) a) le_rfl
      (fun j i m hm => leading_diag (fun φ hφ => mem_lowerOnce v' i hφ) hm) j
  calc dim P ≤ ∑ a, dim (leading P a) := dim_le_sum_leading P _ (by simp)
    _ ≤ ∑ a, (μ * dim (leading (lowerBy v' j P) a) + b) := Finset.sum_le_sum fun a _ =>
      h.dim_le_of_le hμ (leading_le fun φ hφ => mem_vectors.1 (hP hφ) a) (isModule a)
    _ = μ * ∑ a, dim (leading (lowerBy v' j P) a) + r * b := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ μ * dim (lowerBy v' j P) + r * b := by grw [sum_leading_le_dim]

end Froberg.Dual
