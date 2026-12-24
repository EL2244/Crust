import Toolkit.StandardForms
/-!
# One round of the construction

A round takes a matrix `M` of `a` rows to one of `b` rows. Each new row is `eᵀ (M ; I)` for a fresh sparse vector `e`. Its
transpose is the syndrome `[Mᵀ | I] e`, so for a uniform `M` it looks uniform by the systematic form of decoding.
-/
namespace Toolkit.FastProduct
noncomputable section
open Classical Law Matrix
variable {B : Operations} {F α : Type} [Field F] [Finite F] {n a b c c' : ℕ}

/-- The rows of `M`, followed by those of the identity matrix. -/
def withIdentity (M : Matrix (Fin a) (Fin n) F) : Matrix (Fin (a + n)) (Fin n) F :=
  Fin.append M (1 : Matrix (Fin n) (Fin n) F)

/-- A new row `eᵀ (M ; I)`, for `e` drawn from `χ`. -/
def newRow (χ : Law (Fin (a + n) → F)) (M : Matrix (Fin a) (Fin n) F) : Law (Fin n → F) := χ.map (· ᵥ* withIdentity M)

/-- Extend `a` rows, or `a` entries, to `b`. -/
def extend (b : ℕ) (old : Fin a → α) (new : Fin (b - a) → α) (row : Fin b) : α :=
  if h : row < a then old ⟨row, h⟩ else new ⟨row - a, by omega⟩

/-- One round: extend `M` to `b` rows by independent new rows. -/
def addRows (b : ℕ) (χ : Law (Fin (a + n) → F)) (M : Matrix (Fin a) (Fin n) F) : Law (Matrix (Fin b) (Fin n) F) :=
  ((newRow χ M).iid _).map fun rows => of (extend b M rows)

omit [Finite F] in
/-- A new row is the syndrome `[Mᵀ | I] e`. -/
theorem vecMul_withIdentity (M : Matrix (Fin a) (Fin n) F) (e : Fin (a + n) → F) :
    e ᵥ* withIdentity M = Mᵀ *ᵥ (e ∘ Fin.castAdd n) + e ∘ Fin.natAdd a := by
  have upper (i) : withIdentity M (Fin.castAdd n i) = M i := Fin.append_left _ _ i
  have lower (i) : withIdentity M (Fin.natAdd a i) = (1 : Matrix (Fin n) (Fin n) F) i := Fin.append_right _ _ i
  ext j
  simp [vecMul, mulVec, dotProduct, Fin.sum_univ_add, upper, lower, Matrix.one_apply, mul_comm]

/-- Uniform rows, extended by uniform rows, are uniform. -/
theorem extend_uniform (grows : a ≤ b) (G : Matrix (Fin b) (Fin n) F → ℝ) :
    ((unif (Matrix (Fin a) (Fin n) F)).ex fun M => (unif _).ex fun rows => G (of (extend b M rows)))
      = (unif _).ex G := by
  rw [← ex_unif_pair fun x : Matrix (Fin a) (Fin n) F × (Fin (b - a) → Fin n → F) => G (of (extend b x.1 x.2))]
  refine ex_unif_onto (fun x : Matrix (Fin a) (Fin n) F × (Fin (b - a) → Fin n → F) => of (extend b x.1 x.2))
    (fun x y => ?_) (fun M => ⟨(of fun i => M ⟨i, by omega⟩, fun i => M ⟨i + a, by omega⟩), ?_⟩) G
  · ext row j
    by_cases old : row < a <;> simp [extend, old]
  · ext row j
    by_cases old : row < a
    · simp [extend, old]
    · simp [extend, old, Nat.sub_add_cancel (not_lt.1 old)]

/-! ## The steps -/

theorem append_program [Layout α] : Computes B (fun x : (Fin a → α) × (Fin n → α) => Fin.append x.1 x.2) (a + n) := by
  refine (Computes.array (c := 0) fun i => ?_).le (by simp)
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  exacts [Computes.id.fst.get, Computes.id.snd.get]

theorem extend_program [Layout α] : Computes B (fun x : (Fin a → α) × (Fin (b - a) → α) => extend b x.1 x.2) b := by
  refine (Computes.array (c := 0) fun row => ?_).le (by simp)
  by_cases old : row < a <;> simp only [extend, old, dite_true, dite_false]
  exacts [Computes.id.fst.get, Computes.id.snd.get]

/-- The steps in which a reduction makes a new row. It draws `e` at cost `c'`, and treats it as a dense vector. -/
def rowSteps (n a c' : ℕ) : ℕ := c' + 3 * (n + 1) * (a + n + 1)

variable [Arith B F] {χ : Law (Fin (a + n) → F)}

theorem newRow_program (draws : Draws B χ c') : Program B (newRow χ) (rowSteps n a c') := by
  have stacked : Computes B (withIdentity : Matrix (Fin a) (Fin n) F → _) _ :=
    Program.call₂ (append_program (α := Fin n → F)) Computes.id (Computes.const (y := (1 : Matrix (Fin n) (Fin n) F)))
  exact (Program.map (g := fun (M : Matrix (Fin a) (Fin n) F) e => e ᵥ* withIdentity M) (Program.draw draws)
    (Computes.id.snd.vecMul (Program.call stacked Computes.id.fst))).le (by unfold rowSteps; cost)

/-- The steps of a round. -/
def roundSteps (n a b c' : ℕ) : ℕ := (b - a) * (rowSteps n a c' + 1) + b

theorem addRows_program (draws : Draws B χ c') : Program B (addRows b χ) (roundSteps n a b c') :=
  (Program.map (g := fun (M : Matrix (Fin a) (Fin n) F) rows => of (extend b M rows))
    (Program.pi (f := fun M (_ : Fin (b - a)) => newRow χ M) fun _ => newRow_program draws)
    (extend_program (α := Fin n → F))).le (by simp [roundSteps])

/-- A round and one elimination take a cubic number of steps, apart from the draws. -/
theorem steps_le {p : ℕ} (grows : a ≤ b) (fits : b ≤ p) :
    SystematicForm.steps a n c + a * (n + 1) + roundSteps n a b c' ≤ (b - a) * c' + 30 * (p + n + c + 5) ^ 3 := by
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left (n := b + n + c + 5) (by omega) 3)) _)
  obtain ⟨new, rfl⟩ := Nat.exists_eq_add_of_le grows
  unfold roundSteps rowSteps SystematicForm.steps gaussCost
  rw [Nat.add_sub_cancel_left]
  ring_nf; omega

end
end Toolkit.FastProduct
