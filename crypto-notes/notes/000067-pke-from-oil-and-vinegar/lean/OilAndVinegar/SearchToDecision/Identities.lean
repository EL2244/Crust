import OilAndVinegar.Forms
import Shared.LinearAlgebra.Blocks

/-!
# The two identities of the secret map (Section 6.1)

They let a reduction enlarge the inputs and shift the key without knowing it.
-/

noncomputable section
namespace OilAndVinegar.Search
open Matrix

variable {F S V V' T : Type} [Field F] [Fintype S] (σ : F)

theorem Φ_add (κ : Key F S T) (x y : Input F S T) : Φ σ κ (x + y) = Φ σ κ x + Φ σ κ y := by
  simp only [Φ, Pi.add_apply, bar_add, Fintype.sum_bool, Matrix.mul_add, Matrix.add_mul]
  abel

/-! ## Enlarging the inputs -/

/-- The input `x|_J`. -/
def restrict (J : Matrix S V F) : Input F S T → Input F V T
  | (L, Γ, H) => (fun w => Jᵀ * L w * J, fun w => Jᵀ * Γ w, H * J)

/-- The key `(A_w Jᵀ, J B)`. -/
def enlarge [Fintype V] (J : Matrix S V F) : Key F V T → Key F S T
  | (A, B) => (fun w => A w * Jᵀ, J * B)

/-- **The first identity.** The output at `x|_J` is also the output at `x`, under a larger key. -/
theorem Φ_enlarge [Fintype V] (J : Matrix S V F) (κ : Key F V T) (x : Input F S T) :
    Φ σ (enlarge J κ) x = Φ σ κ (restrict J x) := by
  simp only [Φ, enlarge, restrict, bar_conj]
  simp only [Matrix.mul_assoc]

theorem restrict_add (J : Matrix S V F) (x y : Input F S T) : restrict J (x + y) = restrict J x + restrict J y := by
  simp [restrict, Matrix.mul_add, Matrix.add_mul, Pi.add_def]

theorem restrict_restrict [Fintype V] (J : Matrix S V F) (J' : Matrix V V' F) (x : Input F S T) :
    restrict J' (restrict J x) = restrict (J * J') x := by
  simp only [restrict, transpose_mul, Matrix.mul_assoc]

@[simp] theorem restrict_one [DecidableEq S] (x : Input F S T) : restrict 1 x = x := by
  simp [restrict]

@[simp] theorem restrict_zero (x : Input F S T) : restrict (0 : Matrix S V F) x = 0 := by
  simp [restrict, Pi.zero_def]

/-! ## Shifting the key -/

/-- The input `𝒮_κ' x`, which goes with a shift of the key by `κ'`. -/
def shift : Key F S T → Input F S T → Input F S T
  | (A', B'), (L, Γ, H) => (L, fun w => Γ w - bar σ (L w) * B', H - ∑ w, A' w * bar σ (L w))

/-- What a shift by `κ'` adds to the output. It does not depend on the secret key. -/
def correction : Key F S T → Input F S T → Matrix T T F
  | (A', B'), (L, Γ, H) => ∑ w, (A' w * Γ w - A' w * bar σ (L w) * B') + H * B'

/-- **The second identity.** Shifting the key and the input changes the output by a known matrix. -/
theorem Φ_shift (κ κ' : Key F S T) (x : Input F S T) :
    Φ σ (κ + κ') (shift σ κ' x) = Φ σ κ x + correction σ κ' x := by
  simp only [Φ, shift, correction, Pi.add_apply, Fintype.sum_bool, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]
  abel

@[simp] theorem shift_neg_shift (κ : Key F S T) (x : Input F S T) : shift σ (-κ) (shift σ κ x) = x := by
  simp only [shift, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    sub_add_cancel]

@[simp] theorem shift_shift_neg (κ : Key F S T) (x : Input F S T) : shift σ κ (shift σ (-κ) x) = x := by
  simpa only [neg_neg] using shift_neg_shift σ (-κ) x

theorem shift_add (κ : Key F S T) (x y : Input F S T) : shift σ κ (x + y) = shift σ κ x + shift σ κ y := by
  simp only [shift, Prod.mk_add_mk, Pi.add_def, bar_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
    add_sub_add_comm]

/-- What a shift adds to an input depends on the matrices `L_w` alone. -/
theorem shift_eq_self (κ : Key F S T) {x : Input F S T} (h : x.1 = 0) : shift σ κ x = x := by
  simp [shift, Prod.ext_iff, h]

/-! ## Lists of samples -/

/-- A list of `k` inputs of format `(s, t)`. -/
abbrev Inputs (F : Type) (s t k : ℕ) : Type := Fin k → Input F (Fin s) (Fin t)

/-- A list of `k` samples `(x, Y)` of format `(s, t)`. -/
abbrev Samples (F : Type) (s t k : ℕ) : Type := Fin k → Input F (Fin s) (Fin t) × Matrix (Fin t) (Fin t) F

variable {s t k : ℕ}

/-- The inputs `d`, each with its output under the key `κ`. -/
def labeled (κ : Key F (Fin s) (Fin t)) (d : Inputs F s t k) : Samples F s t k := fun u => (d u, Φ σ κ (d u))

theorem decisionProblem_eq_law [Fintype F] :
    decisionProblem σ s t k = law fun ω : Key F (Fin s) (Fin t) × Inputs F s t k => labeled σ ω.1 ω.2 := by
  rw [law_prod]
  rfl

end OilAndVinegar.Search
