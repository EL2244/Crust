import AdviceCollisions.Memory.Branches
import Shared.Cryptography.Ideal.Simulation

/-!
# Reading the input (Step 6 of Section 5.2)

A run needs two things from the input: the answers to the adversary's queries, and the verdict on its output. Each is a classical
function of a few positions. A branch computes it, uses it and uncomputes it, at two queries for each position.

The paper adds the value of a position to the answer register, and later subtracts it. We exchange the value with a mark for
"empty", so that the query is its own inverse.
-/

noncomputable section
namespace AdviceCollisions.Memory
open Matrix Shared.Quantum Cryptography
open scoped Kronecker
variable {X Y α : Type} {c t t' : ℕ}

/-! ## The query -/

variable [DecidableEq X] [DecidableEq Y]

/-- What a query does at a position with the value `y`. If the control bit is set, it fills an empty answer register with `y`,
and empties one that holds `y`. -/
def answer (y : Y) : Op (Bool × Option Y) := controlled fun on => if on then basisMap (Equiv.swap none (some y)) else 1

/-- A query to the input `f`. Its register holds a position, a control bit and an answer. -/
def inputOracle (f : X → Y) : Op (X × Bool × Option Y) := controlled fun j => answer (f j)

theorem conjTranspose_inputOracle (f : X → Y) : (inputOracle f)ᴴ = inputOracle f := by
  simp only [inputOracle, answer, conjTranspose_controlled, apply_ite conjTranspose, conjTranspose_basisMap, Equiv.symm_swap,
    conjTranspose_one]

variable [Fintype Y]

theorem isUnitary_answer (y : Y) : IsUnitary (answer y) :=
  isIsometry_controlled fun | true => isIsometry_basisMap (Equiv.injective _) | false => isUnitary_one

/-! ## Branches that read -/

variable [Fintype X] {In Out : Type} [Fintype In] [Fintype Out]

/-- One query appends a register that holds the value at the position `j`. -/
theorem isBranch_fetch [DecidableEq In] (j : X) : IsBranch inputOracle 1 fun f : X → Y => basisMap fun a : In => (f j, a) := by
  have filled : Function.Injective fun p : Y × In => ((j, true, some p.1), p.2) := fun p q eq => by simpa [Prod.ext_iff] using eq
  refine ((IsBranch.query In).submatrix filled (Prod.mk_right_injective (j, true, none))).congr fun f => ?_
  ext ⟨y, a⟩ b
  by_cases same : a = b <;> simp [inputOracle, answer, controlled_apply, basisMap_apply, same]

/-- Fetch a value, let it choose a branch, and put it back. -/
theorem IsBranch.read (j : X) {E : Y → (X → Y) → Matrix Out In ℂ} (h : ∀ y, IsBranch inputOracle t (E y)) :
    IsBranch inputOracle (t + 2) fun f => E (f j) f := by
  classical
  rw [show t + 2 = 1 + (t + 1) by omega]
  refine (((isBranch_fetch j).conjTranspose conjTranspose_inputOracle).mul
    ((IsBranch.controlled h).mul (isBranch_fetch j))).congr fun f => ?_
  rw [mul_basisMap]
  ext a b
  simp [Matrix.mul_apply, basisMap_apply, controlled_apply, Fintype.sum_prod_type]

variable [Nonempty X]

/-- A query whose control bit is not set does nothing. -/
theorem IsBranch.mono {E : (X → Y) → Matrix Out In ℂ} (h : IsBranch inputOracle t E) (le : t ≤ t') :
    IsBranch inputOracle t' E := by
  classical
  have off := Prod.mk_right_injective (β := In) (Classical.arbitrary X, false, (none : Option Y))
  have dummy : IsBranch inputOracle 1 fun _ : X → Y => (1 : Op In) := ((IsBranch.query In).submatrix off off).congr fun f => by
    ext a b
    simp [inputOracle, answer, controlled_apply]
  induction t', le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact (ih.mul dummy).congr fun _ => Matrix.mul_one _

/-- **Compute, use and uncompute** a value `v f` that a classical algorithm finds by reading `c` positions. -/
theorem isBranch_of_hasQueries {v : (X → Y) → α} (h : HasQueries v c) {C : α → Matrix Out In ℂ} (hC : ∀ a, (C a).opNorm ≤ 1) :
    IsBranch inputOracle (2 * c) fun f => C (v f) := by
  obtain ⟨A, queries, runs⟩ := h
  obtain rfl := funext runs
  clear runs
  induction A generalizing c with
  | ret a => exact (IsBranch.const (hC a)).mono (Nat.zero_le _)
  | ask j next ih =>
    cases c with
    | zero => exact queries.elim
    | succ c => exact IsBranch.read j fun y => ih y (queries y)

/-- A quantum query to a function whose values can be read from the input. -/
theorem isBranch_standardOracle [DecidableEq In] [DecidableEq Out] [AddCommGroup Out] {H : (X → Y) → In → Out}
    (h : ∀ x, HasQueries (H · x) c) : IsBranch inputOracle (2 * c) fun f => standardOracle (H f) := by
  have add (v : Out) : (basisMap fun z => z + v).opNorm ≤ 1 :=
    opNorm_le_one_of_isometry (isIsometry_basisMap (add_left_injective v))
  refine (IsBranch.controlled fun x => isBranch_of_hasQueries (h x) add).congr fun f => ?_
  ext ⟨x, z⟩ ⟨x', z'⟩
  by_cases same : x = x' <;> simp [controlled_apply, basisMap_apply, standardOracle, same]

/-- Keeping the basis states that pass a test. -/
theorem isBranch_proj [DecidableEq In] {test : (X → Y) → In → Prop} (h : ∀ a, HasQueries (test · a) c) :
    IsBranch inputOracle (2 * c) fun f => proj (test f) := by
  have keep (passed : Prop) : (proj fun _ : Unit => passed).opNorm ≤ 1 := (isProjection_proj _).opNorm_le_one
  refine ((IsBranch.controlled fun a => isBranch_of_hasQueries (h a) keep).submatrix (Prod.mk_left_injective ())
    (Prod.mk_left_injective ())).congr fun f => ?_
  ext a b
  simp [controlled_apply, proj, diagonal_apply]

end AdviceCollisions.Memory
