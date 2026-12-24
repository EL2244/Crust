import CollisionMemory.Clusters.Sensitivity
import CollisionMemory.Surroundings.Exponent

/-!
# The coefficients of the surroundings

The surroundings of a segment are the product of two states, contracted over their common record. The squared norm of
that product is a sum over four characters. This file describes the coefficients of the sum.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset Shared.Quantum ComplexConjugate
variable {X Γ L O E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Fintype L] [Fintype O] [Fintype E]

/-- The contraction of `conj ψ'` with `ψ` over the record `E`. -/
def contract (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : Ket (O × L) := fun p => ∑ e, conj (ψ' (p.1, e)) * ψ (p.2, e)

theorem normSq_contract_le (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : normSq (contract ψ' ψ) ≤ normSq ψ' * normSq ψ := by
  rw [normSq_eq_sum_fst ψ', normSq_eq_sum_fst ψ, sum_mul_sum, normSq, Fintype.sum_prod_type]
  refine sum_le_sum fun o _ => sum_le_sum fun l _ => ?_
  rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_braket_le (fun e => ψ' (o, e)) fun e => ψ (l, e)) 2

theorem contract_smul (c' c : ℂ) (ψ' : Ket (O × E)) (ψ : Ket (L × E)) :
    contract (c' • ψ') (c • ψ) = (conj c' * c) • contract ψ' ψ := by
  ext p
  simp only [contract, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The coefficient of a character in the expansion of a state. -/
def hatKet (G : (X → Γ) → Ket E) (a : X → Γ) : Ket E := fun e => hat (fun g => G g e) a

omit [Fintype E] in
theorem hatKet_raise (G : (X → Γ) → Ket E) (j : X) (y : Γ) (a : X → Γ) :
    hatKet (fun g => G (raise j y g)) a = (1 - indicator (exposed a y) j) • hatKet G a := by
  ext e
  refine (hat_raise (fun g => G g e) j y a).trans ?_
  by_cases h : j ∈ exposed a y <;> simp [indicator, hatKet, h]

omit [Fintype E] in
theorem hatKet_difference (G : (X → Γ) → Ket E) (j : X) (y : Γ) (a : X → Γ) :
    hatKet (difference j y G) a = (-indicator (exposed a y) j) • hatKet G a := by
  have sub (v w : (X → Γ) → ℂ) : hat (v - w) a = hat v a - hat w a := by simp [hat]
  ext e
  refine (sub (fun g => G (raise j y g) e) fun g => G g e).trans ?_
  rw [hat_raise fun g => G g e]
  by_cases h : j ∈ exposed a y <;> simp [indicator, hatKet, h]

/-- The thresholds of two characters. -/
abbrev Two (X Γ : Type) := (X → Γ) × (X → Γ)

/-- The coefficient of two characters in the contracted product of two states. -/
def productHat (G' : (X → Γ) → Ket (O × E)) (G : (X → Γ) → Ket (L × E)) (a : Two X Γ) : Ket (O × L) :=
  contract (hatKet G' a.1) (hatKet G a.2)

omit [Fintype L] [Fintype O] in
theorem sum_productHat (G' : (X → Γ) → Ket (O × E)) (G : (X → Γ) → Ket (L × E)) (g : X → Γ) :
    ∑ a : Two X Γ, character (a.1 ⊓ a.2) g • productHat G' G a = contract (G' g) (G g) := by
  ext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productHat, contract, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_hat_mul (fun g => G' g (p.1, e)) g, ← sum_hat_mul (fun g => G g (p.2, e)) g, map_sum, sum_mul_sum,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun a _ => ?_
  simp only [← character_mul, Pi.mul_apply, hatKet, map_mul, conj_character]
  ring

variable (G₁ : (X → Γ) → Ket (O × E)) (G₂ : (X → Γ) → Ket (L × E)) (G₃ : (X → Γ) → Ket (O × E))
  (G₄ : (X → Γ) → Ket (L × E))

/-- The coefficient of four characters in the inner product of `G₃ * G₄` with `G₁ * G₂`. -/
def coefficient (a : Two X Γ × Two X Γ) : ℂ := braket (productHat G₃ G₄ a.1) (productHat G₁ G₂ a.2)

/-- The thresholds of the product of the four characters. -/
def meet (a : Two X Γ × Two X Γ) : X → Γ := a.1.1 ⊓ a.1.2 ⊓ (a.2.1 ⊓ a.2.2)

/-- At a fixed input the sum is an ordinary inner product, and the Cauchy–Schwarz inequality applies. -/
theorem norm_sum_coefficient_le (g : X → Γ) :
    ‖∑ a, coefficient G₁ G₂ G₃ G₄ a * character (meet a) g‖ ≤
      √(normSq (G₁ g)) * √(normSq (G₂ g)) * (√(normSq (G₃ g)) * √(normSq (G₄ g))) := by
  have eq : ∑ a, coefficient G₁ G₂ G₃ G₄ a * character (meet a) g =
      braket (contract (G₃ g) (G₄ g)) (contract (G₁ g) (G₂ g)) := by
    rw [← sum_productHat G₃ G₄, ← sum_productHat G₁ G₂, braket_sum_left, Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => ?_
    rw [braket_sum_right]
    refine sum_congr rfl fun a _ => ?_
    rw [braket_smul_left, braket_smul_right, meet, ← character_mul, Pi.mul_apply, coefficient,
      show star (character (a'.1 ⊓ a'.2) g) = _ from conj_character _ _]
    ring
  have bound (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : ‖contract ψ' ψ‖₂ ≤ √(normSq ψ') * √(normSq ψ) := by
    rw [← Real.sqrt_mul (normSq_nonneg _), norm₂_eq_sqrt]
    exact Real.sqrt_le_sqrt (normSq_contract_le ψ' ψ)
  rw [eq, norm_braket_comm]
  exact (norm_braket_le _ _).trans (mul_le_mul (bound _ _) (bound _ _) (norm₂_nonneg _) (by positivity))

end CollisionMemory.Surroundings
