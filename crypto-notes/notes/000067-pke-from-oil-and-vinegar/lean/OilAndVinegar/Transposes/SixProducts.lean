import OilAndVinegar.Operators.Sizes
import OilAndVinegar.Transposes.Reduction

/-!
# The operator with six products (Sections 4 and 6.3)

The operator extracts three disjoint blocks `Z`, `Γ` and `H` from a square matrix and returns
`A₀ Γ + H B₀ + A₁ Z B₁ + ⋯ + A₄ Z B₄`, where all ten secret matrices are uniform. This is the map Ψ, since each of its
sums over `w` is one product with a stacked matrix.
-/

noncomputable section
namespace OilAndVinegar.Transposes
open Complexity Cryptography Matrix

-- The types here are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 1024

section OneLength
variable {F R C S T X I J : Type} [Field F] [Fintype R] [Fintype C] [Fintype S] [Fintype T]
  [Fintype X] [Fintype I] [Fintype J]

/-- The side of the operator's input: the rows of the three blocks, and then their columns. -/
abbrev Side (R C S T : Type) : Type := ((Bool × R) ⊕ (Bool × S) ⊕ T) ⊕ (C ⊕ T ⊕ S)

/-- The three blocks of an input. -/
def getBlocks (X : Matrix (Side R C S T) (Side R C S T) F) : Blocks F R C S T :=
  (fun w => of fun i j => X (.inl (.inl (w, i))) (.inr (.inl j)),
    fun w => of fun i j => X (.inl (.inr (.inl (w, i)))) (.inr (.inr (.inl j))),
    of fun i j => X (.inl (.inr (.inr i))) (.inr (.inr (.inr j))))

/-- The input that has the given blocks and is zero elsewhere. -/
def putBlocks : Blocks F R C S T → Matrix (Side R C S T) (Side R C S T) F
  | (Z, Γ, H) => fromBlocks 0 (fromBlocks (stacked Z) 0 0 (fromBlocks (stacked Γ) 0 0 H)) 0 0

/-- The pair of matrices that multiplies the block in the given rows and columns by `A` and `B`. -/
def onBlock [DecidableEq X] (A : Matrix T I F) (rows : I → X) (columns : J → X) (B : Matrix J T F) :
    Matrix T X F × Matrix X T F :=
  (A * (1 : Matrix X X F).submatrix rows id, (1 : Matrix X X F).submatrix id columns * B)

omit [Fintype T] in
theorem onBlock_apply [DecidableEq X] (A : Matrix T I F) (rows : I → X) (columns : J → X) (B : Matrix J T F)
    (M : Matrix X X F) :
    (onBlock A rows columns B).1 * M * (onBlock A rows columns B).2 = A * M.submatrix rows columns * B := by
  have block : M.submatrix rows columns =
      (1 : Matrix X X F).submatrix rows id * M * (1 : Matrix X X F).submatrix id columns := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [block]
  simp only [onBlock, Matrix.mul_assoc]

variable [DecidableEq R] [DecidableEq C] [DecidableEq S] [DecidableEq T]

/-- **The final operator.** -/
def sixProducts : Key F S T × Factors F R C T → Operator F (Side R C S T) T
  | ((A, B), (μ, ν)) =>
    vecCons (onBlock (sideBySide A) (fun i => .inl (.inr (.inl i))) (fun j => .inr (.inr (.inl j))) 1) <|
    vecCons (onBlock 1 (fun i => .inl (.inr (.inr i))) (fun j => .inr (.inr (.inr j))) B) fun k =>
      onBlock (sideBySide fun w => μ w k) (fun i => .inl (.inl i)) (fun j => .inr (.inl j)) (ν k)

theorem sixProducts_apply (key : Key F S T × Factors F R C T) :
    (sixProducts key).apply = fun X => Ψ key (getBlocks X) := by
  ext1 X
  rw [Operator.apply, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  simp only [sixProducts, cons_val_zero, cons_val_succ, onBlock_apply, Matrix.mul_one, Matrix.one_mul, Ψ, getBlocks,
    ← Matrix.sum_mul]
  simp only [← sideBySide_mul_stacked (I := Bool)]
  rfl

end OneLength

variable {F : Type} [Field F] [Fintype F] [Coded F]

section Time
variable {α : Type} {e : α → Tree} {R C S T : α → Type} [∀ a, Fintype (R a)] [∀ a, Coded (R a)] [∀ a, Fintype (C a)]
  [∀ a, Coded (C a)] [∀ a, Fintype (S a)] [∀ a, Coded (S a)] [∀ a, Fintype (T a)] [∀ a, Coded (T a)]

omit [Field F] [Fintype F] in
@[ptime] theorem ptime_getBlocks {X : ∀ a, Matrix (Side (R a) (C a) (S a) (T a)) (Side (R a) (C a) (S a) (T a)) F}
    (hR : Listed e R) (hC : Listed e C) (hS : Listed e S) (hT : Listed e T) (hX : PTime e X) :
    PTime e fun a => getBlocks (X a) := by
  polytime

@[ptime] theorem ptime_putBlocks {x : ∀ a, Blocks F (R a) (C a) (S a) (T a)} (hR : Listed e R) (hC : Listed e C)
    (hS : Listed e S) (hT : Listed e T) (hx : PTime e x) : PTime e fun a => putBlocks (x a) := by
  polytime

theorem ptime_lift_blocks {x : ∀ a, Blocks F (R a) (C a) (S a) (T a)}
    {X : ∀ a, Matrix (Side (R a) (C a) (S a) (T a)) (Side (R a) (C a) (S a) (T a)) F} (hR : Listed e R) (hC : Listed e C)
    (hS : Listed e S) (hT : Listed e T) (hx : PTime e x) (hX : PTime e X) :
    PTime e fun a => lift getBlocks putBlocks (x a) (X a) :=
  have difference := PTime.sub' (by polytime) (by polytime) hx (ptime_getBlocks hR hC hS hT hX)
  .add (by polytime) hX (ptime_putBlocks hR hC hS hT difference)

@[ptime] theorem ptime_sixProducts [∀ a, DecidableEq (R a)] [∀ a, DecidableEq (C a)] [∀ a, DecidableEq (S a)]
    [∀ a, DecidableEq (T a)] {key : ∀ a, Key F (S a) (T a) × Factors F (R a) (C a) (T a)} (hR : Listed e R)
    (hC : Listed e C) (hS : Listed e S) (hT : Listed e T) (h : PTime e key) :
    PTime e fun a => sixProducts (key a) := by
  have side : Listed e fun a => Side (R a) (C a) (S a) (T a) := by polytime
  polytime

end Time

variable [Bits F] [Faithful F] {R C S T : ℕ → Type} [∀ n, Fintype (R n)] [∀ n, Coded (R n)] [∀ n, Fintype (C n)]
  [∀ n, Coded (C n)] [∀ n, Fintype (S n)] [∀ n, Coded (S n)] [∀ n, Fintype (T n)] [∀ n, Coded (T n)] {k : ℕ → ℕ}

/-- Ψ still looks random when its blocks are read from one square matrix. The other entries are filled in at random. -/
theorem looksRandom_getBlocks (hR : Listed enc R) (hC : Listed enc C) (hS : Listed enc S) (hT : Listed enc T)
    (hk : PTime enc k) {keys : ∀ n, Law (Key F (S n) (T n) × Factors F (R n) (C n) (T n))}
    (random : LooksRandom fun n => (keys n).bind fun key => samples (Fin (k n)) (Ψ key)) :
    LooksRandom fun n => (keys n).bind fun key => samples (Fin (k n)) fun X => Ψ key (getBlocks X) :=
  random.larger_inputs (.fin hk) (fun _ => getBlocks) (fun _ => putBlocks) (fun _ Y => Y) (fun _ _ _ => rfl)
    (.of_forall fun _ _ => rfl) (.of_forall fun _ => law_id) (by ptime [ptime_lift_blocks])

/-- If Ψ looks random, so does the operator. -/
theorem hasOperators_of_Ψ (hR : Listed enc R) (hC : Listed enc C) (hS : Listed enc S) (hT : Listed enc T)
    (hk : PTime enc k)
    (random : LooksRandom fun n => (unif (Key F (S n) (T n) × Factors F (R n) (C n) (T n))).bind fun key =>
      samples (Fin (k n)) (Ψ key)) :
    HasOperators F (fun n => Side (R n) (C n) (S n) (T n)) T k := by
  classical
  refine ⟨fun n => law sixProducts, by polytime, ?_⟩
  simpa only [law_bind, sixProducts_apply] using looksRandom_getBlocks hR hC hS hT hk random

end OilAndVinegar.Transposes
