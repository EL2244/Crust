import OptimalRounds.Sparse.Trails.Definitions
import Shared.Probability.Fourier.Binary

/-!
# Fourier analysis on states

The characters of the masks are an orthonormal basis of the functions on states. The correlation matrix of a map is its
matrix in this basis.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset

variable {Pos : Type} {b : ℕ}

theorem state_add_eq_zero {x y : State Pos b} : x + y = 0 ↔ x = y := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

theorem state_add_eq_iff {x y z : State Pos b} : x + y = z ↔ y = x + z := by
  rw [← eq_neg_add_iff_add_eq, ZModModule.neg_eq_self]

variable [Fintype Pos]

/-! ## Characters -/

theorem character_comm (α x : State Pos b) : character α x = character x α := by
  simp only [character, dotProduct_comm]

@[simp] theorem character_zero_left (x : State Pos b) : character 0 x = 1 := by simp [character]

@[simp] theorem character_zero_right (α : State Pos b) : character α 0 = 1 := by simp [character]

theorem character_add_right (α x y : State Pos b) : character α (x + y) = character α x * character α y := by
  simp only [character, Pi.add_apply, dotProduct_add, sum_add_distrib, bitSign_add]

theorem character_add_left (α β x : State Pos b) : character (α + β) x = character α x * character β x := by
  simp only [character_comm _ x, character_add_right]

@[simp] theorem character_mul_self (α x : State Pos b) : character α x * character α x = 1 := bitSign_mul_self _

@[simp] theorem character_sq (α x : State Pos b) : character α x ^ 2 = 1 := bitSign_sq _

@[simp] theorem abs_character (α x : State Pos b) : |character α x| = 1 := abs_bitSign _

theorem exists_dotProduct_eq_one {α : Word b} (nonzero : α ≠ 0) : ∃ w, α ⬝ᵥ w = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 nonzero
  exact ⟨Pi.single j 1, by rw [dotProduct_single, mul_one]; exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hj⟩

variable [DecidableEq Pos]

theorem character_single (α : State Pos b) (i : Pos) (w : Word b) :
    character α (Pi.single i w) = bitSign (α i ⬝ᵥ w) := by
  rw [character, sum_eq_single i (fun j _ ne => by simp [ne]) (by simp), Pi.single_eq_same]

/-! ## Orthogonality, inversion and Parseval's identity -/

theorem ex_character (α : State Pos b) : (unif (State Pos b)).ex (character α) = if α = 0 then 1 else 0 := by
  -- Read the state as one vector of bits.
  let words := Equiv.curry Pos (Fin b) (ZMod 2)
  have bits (x) : character α (words x) = bitSign (words.symm α ⬝ᵥ x) :=
    congrArg bitSign (Fintype.sum_prod_type fun i => words.symm α i * x i).symm
  rw [← ex_unif_equiv words]
  simp only [bits, Cube.ex_bitSign_dotProduct]
  exact if_congr words.symm_apply_eq rfl rfl

theorem ex_character_mul (α β : State Pos b) :
    ((unif (State Pos b)).ex fun x => character α x * character β x) = if α = β then 1 else 0 := by
  simp only [← character_add_left, ex_character, state_add_eq_zero]

theorem sum_character_mul (x y : State Pos b) :
    ∑ α, character α x * character α y = if x = y then (Fintype.card (State Pos b) : ℝ) else 0 := by
  simp only [character_comm _ x, character_comm _ y]
  rw [sum_eq_card_mul_ex_unif, ex_character_mul, mul_ite, mul_one, mul_zero]

/-- The Fourier coefficient of `f` at the mask `α`. -/
def maskCoeff (f : State Pos b → ℝ) (α : State Pos b) : ℝ := (unif (State Pos b)).ex fun x => character α x * f x

theorem sum_maskCoeff_mul_character (f : State Pos b → ℝ) (x : State Pos b) :
    ∑ α, maskCoeff f α * character α x = f x := by
  simp only [maskCoeff, ← Law.ex_mul_const, mul_right_comm _ (f _)]
  rw [← Law.ex_sum]
  simp only [← sum_mul, sum_character_mul, ex_unif, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem ex_sum_character_mul (c d : State Pos b → ℝ) :
    ((unif (State Pos b)).ex fun x => (∑ α, c α * character α x) * ∑ β, d β * character β x) = ∑ α, c α * d α := by
  simp only [sum_mul_sum, mul_mul_mul_comm (c _), Law.ex_sum, Law.ex_const_mul, ex_character_mul]
  simp

theorem ex_sum_character_sq (c : State Pos b → ℝ) :
    ((unif (State Pos b)).ex fun x => (∑ α, c α * character α x) ^ 2) = ∑ α, c α ^ 2 := by
  simp only [sq, ex_sum_character_mul]

theorem sum_maskCoeff_mul (f g : State Pos b → ℝ) :
    ∑ α, maskCoeff f α * maskCoeff g α = (unif (State Pos b)).ex fun x => f x * g x := by
  rw [← ex_sum_character_mul]
  simp only [sum_maskCoeff_mul_character]

theorem sum_maskCoeff_sq (f : State Pos b → ℝ) : ∑ α, maskCoeff f α ^ 2 = (unif (State Pos b)).ex fun x => f x ^ 2 := by
  simp only [sq, sum_maskCoeff_mul]

/-! ## Correlation matrices -/

variable (e : State Pos b → State Pos b) (α β : State Pos b)

theorem character_apply_eq_sum (x : State Pos b) : character β (e x) = ∑ α, correlation e α β * character α x :=
  (sum_maskCoeff_mul_character (fun x => character β (e x)) x).symm

theorem sum_correlation_sq : ∑ α, correlation e α β ^ 2 = 1 :=
  (sum_maskCoeff_sq fun x => character β (e x)).trans (by simp only [character_sq, Law.ex_const])

theorem correlation_sq_le_one : correlation e α β ^ 2 ≤ 1 :=
  sum_correlation_sq e β ▸ single_le_sum (f := fun α => correlation e α β ^ 2) (fun _ _ => sq_nonneg _) (mem_univ α)

/-- Correlation matrices multiply under composition. -/
theorem correlation_comp (g : State Pos b → State Pos b) :
    correlation (fun x => g (e x)) α β = ∑ γ, correlation e α γ * correlation g γ β := by
  rw [correlation]
  simp only [character_apply_eq_sum g, mul_sum, Law.ex_sum, mul_comm (correlation g _ _), ← mul_assoc, Law.ex_mul_const]
  rfl

omit [DecidableEq Pos] in
/-- A key after the map changes only signs. -/
theorem correlation_add_key (u : State Pos b) :
    correlation (fun x => e x + u) α β = correlation e α β * character β u := by
  simp only [correlation, character_add_right, ← mul_assoc, Law.ex_mul_const]

omit [DecidableEq Pos] in
/-- So does a key before it. -/
theorem correlation_key_add (u : State Pos b) :
    correlation (fun x => e (x + u)) α β = correlation e α β * character α u := by
  rw [correlation, ← ex_unif_comp (law_add_right u)]
  simp only [add_assoc, ZModModule.add_self, add_zero, character_add_right, mul_right_comm _ (character α u)]
  exact Law.ex_mul_const ..

omit [DecidableEq Pos] in
theorem correlation_inv (R : Perm (State Pos b)) : correlation ⇑R⁻¹ α β = correlation R β α := by
  rw [correlation, ← ex_unif_equiv R]
  exact Law.ex_congr _ fun x => by simp [mul_comm]

end OptimalRounds.Sparse
