import KRW.Certificates.Quadratic
import Shared.Probability.Uniform

/-!
# The proofs of Groth and Sahai, in vector spaces (Definition 12.1 and Lemma 12.2)

The reference string is a matrix `A` and a vector `v`. The commitments `ξᵢ = zᵢ v + A ρᵢ` are the columns of one matrix `Ξ`.
If `v` lies outside the column space of `A` they bind, and if it lies inside they hide. Where the paper sets `ξ₀ = v`, the
prover here opens the commitment to the linear form `e`.
-/

noncomputable section

namespace KRW.GrothSahai

open Complexity Matrix

/-- The commitments `Ξ`, the opening, and a pair `(Π, Θ)` for each equation. -/
abbrev Proof (C Λ V H : Type) : Type := Matrix C V F2 × (Λ → F2) × (H → Matrix Λ C F2 × Matrix C Λ F2)

/-- The randomness `ρ` of the commitments, and a matrix `T` for each equation. -/
abbrev Coins (Λ V H : Type) : Type := Matrix Λ V F2 × (H → Matrix Λ Λ F2)

variable {C Λ V H : Type} [Fintype Λ] [Fintype V] (A : Matrix C Λ F2) (v : C → F2) (e : V → F2) (K : H → Matrix V V F2)

/-- The opening is right, and `Ξ K Ξᵀ = A Π + Θ Aᵀ` for every equation. -/
def Accepts (π : Proof C Λ V H) : Prop :=
  π.1 *ᵥ e = v + A *ᵥ π.2.1 ∧ ∀ h, π.1 * K h * π.1ᵀ = A * (π.2.2 h).1 + (π.2.2 h).2 * Aᵀ

def commit (z : V → F2) (ρ : Matrix Λ V F2) : Matrix C V F2 := vecMulVec v z + A * ρ

def prove (z : V → F2) (r : Coins Λ V H) : Proof C Λ V H :=
  (commit A v z r.1, r.1 *ᵥ e,
    fun h => (r.1 * K h * (commit A v z r.1)ᵀ + r.2 h * Aᵀ, vecMulVec v z * K h * r.1ᵀ - A * r.2 h))

variable {e K} {z : V → F2}

/-- The term in `v vᵀ` vanishes because `z` is a solution. -/
theorem outer_eq_zero {K : Matrix V V F2} (h : form K z = 0) : vecMulVec v z * (K * (vecMulVec v z)ᵀ) = 0 := by
  rw [transpose_vecMulVec, mul_vecMulVec, mul_vecMulVec, vecMulVec_mulVec, ← form, h]
  simp

/-- **Lemma 12.2(a).** -/
theorem complete (hz : Solves e K z) (r : Coins Λ V H) : Accepts A v e K (prove A v e K z r) := by
  refine ⟨by simp [prove, commit, add_mulVec, vecMulVec_mulVec, hz.1], fun h => ?_⟩
  simp only [prove, commit, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, transpose_add, transpose_mul, Matrix.mul_assoc,
    outer_eq_zero v (hz.2 h)]
  abel

variable {A v} in
/-- **Lemma 12.2(b).** A row `θ` that kills `A` but not `v` extracts a solution from the commitments. -/
theorem sound [Fintype C] {θ : C → F2} (hA : θ ᵥ* A = 0) (hv : θ ⬝ᵥ v = 1) {π : Proof C Λ V H} (h : Accepts A v e K π) :
    Solves e K (θ ᵥ* π.1) := by
  have kill (w : Λ → F2) : θ ⬝ᵥ A *ᵥ w = 0 := by rw [dotProduct_mulVec, hA, zero_dotProduct]
  refine ⟨by rw [← dotProduct_mulVec, h.1, dotProduct_add, kill, hv, add_zero], fun i => ?_⟩
  have := congrArg (fun X => θ ⬝ᵥ X *ᵥ θ) (h.2 i)
  simp only [add_mulVec, ← mulVec_mulVec, mulVec_transpose, hA, mulVec_zero, add_zero, kill] at this
  rwa [dotProduct_mulVec] at this

/-- When `v = A t`, a proof can be made without any solution. -/
def simulate (t : Λ → F2) (e : V → F2) (K : H → Matrix V V F2) (r : Coins Λ V H) : Proof C Λ V H :=
  (A * r.1, r.1 *ᵥ e - t, fun h => (r.2 h * Aᵀ, A * (r.1 * K h * r.1ᵀ - r.2 h)))

/-- **Lemma 12.2(c).** When `v = A t`, the real proof is the simulated one with shifted coins, so its law does not depend on the
solution. -/
theorem law_prove [Finite H] (t : Λ → F2) (hz : Solves e K z) : law (prove A (A *ᵥ t) e K z) = law (simulate A t e K) := by
  let shift (r : Coins Λ V H) : Coins Λ V H := (vecMulVec t z + r.1, fun h => r.1 * K h * (vecMulVec t z + r.1)ᵀ + r.2 h)
  have injective : shift.Injective := by
    rintro ⟨ρ, T⟩ ⟨ρ', T'⟩ h
    obtain rfl : ρ = ρ' := add_left_cancel (congrArg Prod.fst h)
    exact congrArg _ (funext fun i => add_left_cancel (congrFun (congrArg Prod.snd h) i))
  rw [← law_comp (law_bijective (Finite.injective_iff_bijective.1 injective)) (simulate A t e K)]
  refine law_congr fun r => ?_
  have hidden : commit A (A *ᵥ t) z r.1 = A * (vecMulVec t z + r.1) := by rw [commit, Matrix.mul_add, mul_vecMulVec]
  refine Prod.ext hidden (Prod.ext ?_ (funext fun h => Prod.ext ?_ ?_))
  · simp [prove, simulate, shift, add_mulVec, vecMulVec_mulVec, hz.1]
  · simp only [prove, simulate, shift, hidden, transpose_mul, Matrix.add_mul, Matrix.mul_assoc]
  · simp only [prove, simulate, shift, ← mul_vecMulVec, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, transpose_add,
      Matrix.mul_assoc, outer_eq_zero t (hz.2 h), Matrix.mul_zero]
    abel

end KRW.GrothSahai
