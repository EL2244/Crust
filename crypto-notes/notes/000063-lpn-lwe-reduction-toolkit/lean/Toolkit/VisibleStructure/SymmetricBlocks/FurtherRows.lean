import Toolkit.Statements.VisibleStructure
import Toolkit.VisibleStructure.Factoring
import Toolkit.VisibleStructure.SymmetricBlocks.Blocks
/-!
# The `t` further rows

The rows below the two blocks impose no condition on `X`. Once the blocks are factored, a uniform `T` is corrected so that
`T X` gives those rows, and it stays uniform.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
variable {R : Type} {n d k t : ℕ}

/-- The number of a row: first come the two blocks, and then the further rows. -/
def rowNumber : Bool × Fin n ⊕ Fin t → Fin (2 * n + t)
  | .inl (false, x) => ⟨x, by omega⟩
  | .inl (true, x) => ⟨n + x, by omega⟩
  | .inr x => ⟨2 * n + x, by omega⟩

/-- This numbers all the rows. -/
def rows : Bool × Fin n ⊕ Fin t ≃ Fin (2 * n + t) := .ofBijective rowNumber <| by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
  rintro (⟨_ | _, x⟩ | x) (⟨_ | _, y⟩ | y) <;> simp [rowNumber, Fin.ext_iff] <;> omega

/-- The two blocks of a matrix. -/
def topBlocks (M : Matrix (Fin (2 * n + t)) (Fin d) R) : Blocks R n d := M.submatrix (fun x => rows (.inl x)) id

/-- Its further rows. -/
def furtherRows (M : Matrix (Fin (2 * n + t)) (Fin d) R) : Mat R t d := M.submatrix (fun x => rows (.inr x)) id

/-- The matrix with the blocks `A` and the further rows `T`. -/
def stack (A : Blocks R n d) (T : Mat R t d) : Matrix (Fin (2 * n + t)) (Fin d) R :=
  of fun x y => Sum.elim (A · y) (T · y) (rows.symm x)

@[simp] theorem topBlocks_stack (A : Blocks R n d) (T : Mat R t d) : topBlocks (stack A T) = A := by
  ext; simp [topBlocks, stack]

@[simp] theorem furtherRows_stack (A : Blocks R n d) (T : Mat R t d) : furtherRows (stack A T) = T := by
  ext; simp [furtherRows, stack]

@[simp] theorem stack_parts (M : Matrix (Fin (2 * n + t)) (Fin d) R) : stack (topBlocks M) (furtherRows M) = M := by
  ext x y
  obtain ⟨x | x, rfl⟩ := rows.surjective x <;> simp [topBlocks, furtherRows, stack]

theorem stack_inj {A A' : Blocks R n d} {T T' : Mat R t d} : stack A T = stack A' T' ↔ A = A' ∧ T = T' :=
  ⟨fun same => ⟨by simpa using congrArg topBlocks same, by simpa using congrArg furtherRows same⟩, fun h => by rw [h.1, h.2]⟩

variable [CommRing R]

theorem stack_mul (A : Blocks R n k) (T : Mat R t k) (X : Mat R k d) :
    stack A T * X = stack (A * X) (T * X) := by
  ext x y
  obtain ⟨x | x, rfl⟩ := rows.surjective x <;> simp [stack, Matrix.mul_apply]

variable [Finite R]

/-- Two blocks from `𝒜`, and `t` uniform rows below them. -/
def withRows (t : ℕ) (𝒜 : Law (Blocks R n d)) : Law (Matrix (Fin (2 * n + t)) (Fin d) R) := do
  let A ← 𝒜
  let T ← unif (Mat R t d)
  pure (stack A T)

/-- The matrix of the plain problem has this form. -/
theorem withRows_uniform : withRows t (unif (Blocks R n d)) = unif _ := Law.ext' fun F => by
  simp only [withRows, ex_bind', ex_pure']
  rw [← ex_unif_pair fun x : Blocks R n d × Mat R t d => F (stack x.1 x.2)]
  exact ex_unif_equiv
    ⟨fun x : _ × _ => stack x.1 x.2, fun M => (topBlocks M, furtherRows M), fun _ => by simp, fun _ => by simp⟩ F

/-- So has the matrix of the target. -/
theorem withRows_symmetricPair : withRows t (symmetricPair R n) = symmetricBlocks R n t := by
  let sample (coins : Blocks R n n × Mat R t n) := stack (mirror coins.1) coins.2
  have sampled : withRows t (symmetricPair R n) = (unif _).map sample := Law.ext' fun F => by
    simp only [withRows, symmetricPair, sample, ex_bind', ex_map, ex_pure', ex_unif_pair]
  have target : symmetricBlocks R n t = (unif _).cond fun M => BothSymmetric (topBlocks M) :=
    congrArg _ (funext fun M => propext (Bool.forall_bool (p := fun i => (block (topBlocks M) i).IsSymm)).symm)
  rw [sampled, target]
  refine map_eq_uniform_cond (fun coins _ => by simp [sample, bothSymmetric_mirror]) fun M M' symm symm' => ?_
  -- A shift of the coins takes the outcome `M` to the outcome `M'`.
  have difference : mirror (topBlocks M' - topBlocks M) = topBlocks M' - topBlocks M :=
    BothSymmetric.mirror_eq fun i => congrArg₂ (· - ·) (symm' i) (symm i)
  refine ⟨(· + (topBlocks M' - topBlocks M, furtherRows M' - furtherRows M)), law_add_right _, ?_⟩
  intro coins outcome
  simp only [sample, Prod.fst_add, Prod.snd_add, mirror_add, difference]
  simp [← outcome, sample]

/-- A program that factors the two blocks extends to the whole matrix. -/
theorem findsFactors_withRows {B : Operations} [Arith B R] {𝒜 : Law (Blocks R n d)} {ℳ : Law (Blocks R n k)} {steps : ℕ}
    {p δ : ℝ} (t : ℕ) (h : FindsFactors B 𝒜 ℳ steps p δ) :
    FindsFactors B (withRows t 𝒜) (withRows t ℳ) (steps + (4 * n + 8 * t) * (d + 1) * (k + 1)) p δ := by
  obtain ⟨factor, program, into⟩ := h
  refine ⟨fun A => do
    let y ← factor (topBlocks A)
    let T ← unif (Mat R t k)
    pure (stack y.1 ((furtherRows A - T * y.2.1) * y.2.2 + T), y.2), ?_, fun F bounded => ?_⟩
  · have stacked : Computes B (fun x : Blocks R n k × Mat R t k => stack x.1 x.2) _ :=
      Computes.matrix (c := 0) fun x y => by
        simp only [stack, of_apply]
        cases rows.symm x
        exacts [Computes.id.fst.entry, Computes.id.snd.entry]
    unfold topBlocks furtherRows; wire [program, stacked]; cost
  refine le_of_eq_of_le ?_
    (into (fun S => (unif _).ex fun T => F (stack S T)) fun _ => abs_ex_le_const _ fun _ => bounded _)
  simp only [withRows, IsFactoring, ex_bind', ex_pure', topBlocks_stack, furtherRows_stack, ex_comm _ (factor _), ind_and,
    mul_assoc, ex_const_mul]
  refine congrArg (|· - _|) (ex_congr _ fun A => ex_congr _ fun y => ind_mul_congr fun inverse => ?_)
  simp only [stack_mul, stack_inj, Matrix.add_mul, Matrix.mul_assoc, inverse, Matrix.mul_one, sub_add_cancel, and_true,
    ex_const_mul]
  rw [ex_unif_lift (G := Mat R t k) (· * y.2.1) (· * y.2.2) fun T => F (stack y.1 T)]

end
end Toolkit.SymmetricBlocks
