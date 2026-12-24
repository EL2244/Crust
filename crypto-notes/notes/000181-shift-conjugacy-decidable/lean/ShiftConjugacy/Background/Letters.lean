import ShiftConjugacy.Background.Norm
/-!
As in the paper, a *letter* is an elementary matrix e_ij(a) and a *word* is a product of letters. All matrices of the
proof have entries in one large ring, and `MatrixIn T` and `Word T` say that the entries lie in a subring, such as the
polynomials. The tactic `mem`, at the end, proves such memberships.
-/
namespace ShiftConjugacy
open Matrix Finset
noncomputable section

-- A product whose sizes are left to inference is a product of ordinary matrices.
attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {R R' : Type} [CommRing R] [CommRing R'] {ι κ μ ν : Type} {T T' : Subring R}

/-! ## Entries in a subring -/

/-- A vector with entries in a subring. -/
def VectorIn (T : Subring R) (a : ι → R) : Prop := ∀ i, a i ∈ T
/-- A matrix with entries in a subring. -/
def MatrixIn (T : Subring R) (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ T

section closure
variable {a b : ι → R} {A B : Matrix ι κ R} {z : R}

theorem ite_mem' {p : Prop} [Decidable p] {x y : R} (hx : x ∈ T) (hy : y ∈ T) : (if p then x else y) ∈ T :=
  ite_mem.2 ⟨fun _ => hx, fun _ => hy⟩
theorem VectorIn.entry (h : VectorIn T a) (i) : a i ∈ T := h i
theorem VectorIn.zero : VectorIn T (0 : ι → R) := fun _ => zero_mem _
theorem VectorIn.add (h : VectorIn T a) (h' : VectorIn T b) : VectorIn T (a + b) := fun i => add_mem (h i) (h' i)
theorem VectorIn.sub (h : VectorIn T a) (h' : VectorIn T b) : VectorIn T (a - b) := fun i => sub_mem (h i) (h' i)
theorem VectorIn.neg (h : VectorIn T a) : VectorIn T (-a) := fun i => neg_mem (h i)
theorem VectorIn.smul (hz : z ∈ T) (h : VectorIn T a) : VectorIn T (z • a) := fun i => mul_mem hz (h i)
theorem VectorIn.single [DecidableEq ι] {i : ι} (hz : z ∈ T) : VectorIn T (Pi.single i z) := fun j => by
  rw [Pi.single_apply]; exact ite_mem' hz (zero_mem _)
theorem VectorIn.dot [Fintype ι] (h : VectorIn T a) (h' : VectorIn T b) : a ⬝ᵥ b ∈ T :=
  sum_mem fun i _ => mul_mem (h i) (h' i)
theorem VectorIn.vecMul [Fintype ι] (h : VectorIn T a) (h' : MatrixIn T A) : VectorIn T (a ᵥ* A) :=
  fun j => h.dot fun i => h' i j
theorem MatrixIn.mulVec [Fintype κ] {b : κ → R} (h : MatrixIn T A) (h' : VectorIn T b) : VectorIn T (A *ᵥ b) :=
  fun i => VectorIn.dot (h i) h'
theorem MatrixIn.entry (h : MatrixIn T A) (i j) : A i j ∈ T := h i j
theorem MatrixIn.zero : MatrixIn T (0 : Matrix ι κ R) := fun _ _ => zero_mem _
theorem MatrixIn.diagonal [DecidableEq ι] (h : VectorIn T a) : MatrixIn T (diagonal a) :=
  fun i _ => ite_mem' (h i) (zero_mem _)
theorem MatrixIn.one [DecidableEq ι] : MatrixIn T (1 : Matrix ι ι R) := MatrixIn.diagonal fun _ => one_mem _
theorem MatrixIn.add (h : MatrixIn T A) (h' : MatrixIn T B) : MatrixIn T (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem MatrixIn.sub (h : MatrixIn T A) (h' : MatrixIn T B) : MatrixIn T (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem MatrixIn.neg (h : MatrixIn T A) : MatrixIn T (-A) := fun i j => neg_mem (h i j)
theorem MatrixIn.smul (hz : z ∈ T) (h : MatrixIn T A) : MatrixIn T (z • A) := fun i j => mul_mem hz (h i j)
theorem MatrixIn.transpose (h : MatrixIn T A) : MatrixIn T Aᵀ := fun i j => h j i
theorem MatrixIn.mul [Fintype κ] {B : Matrix κ μ R} (h : MatrixIn T A) (h' : MatrixIn T B) : MatrixIn T (A * B) :=
  fun i j => VectorIn.dot (h i) fun k => h' k j
theorem MatrixIn.single [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ} (hz : z ∈ T) : MatrixIn T (single i j z) :=
  fun _ _ => ite_mem' hz (zero_mem _)
theorem MatrixIn.vecMulVec {b : κ → R} (h : VectorIn T a) (h' : VectorIn T b) : MatrixIn T (vecMulVec a b) :=
  fun i j => mul_mem (h i) (h' j)
theorem matrixIn_blocks {B : Matrix ι ν R} {C : Matrix μ κ R} {D : Matrix μ ν R} :
    MatrixIn T (fromBlocks A B C D) ↔ MatrixIn T A ∧ MatrixIn T B ∧ MatrixIn T C ∧ MatrixIn T D := by
  simp [MatrixIn, forall_and]; tauto
theorem MatrixIn.blocks {B : Matrix ι ν R} {C : Matrix μ κ R} {D : Matrix μ ν R}
    (hA : MatrixIn T A) (hB : MatrixIn T B) (hC : MatrixIn T C) (hD : MatrixIn T D) : MatrixIn T (fromBlocks A B C D) :=
  matrixIn_blocks.2 ⟨hA, hB, hC, hD⟩
theorem VectorIn.to𝒪 [Radius] {a : ι → Series} (h : VectorIn polys a) : VectorIn 𝒪 a := fun i => mem_𝒪_of_polys (h i)
theorem MatrixIn.to𝒪 [Radius] {A : Matrix ι κ Series} (h : MatrixIn polys A) : MatrixIn 𝒪 A :=
  fun i j => mem_𝒪_of_polys (h i j)

end closure

/-! ## Letters -/

variable [DecidableEq ι] {i j : ι} {a b : R}

/-- `𝐞 i j a` is the letter e_ij(a), which Mathlib calls a transvection. -/
scoped notation "𝐞" => Matrix.transvection

theorem MatrixIn.letter (h : a ∈ T) : MatrixIn T (𝐞 i j a) := MatrixIn.one.add (MatrixIn.single h)

theorem letter_apply (k l : ι) : 𝐞 i j a k l = (if k = l then 1 else 0) + if i = k ∧ j = l then a else 0 := rfl

theorem letter_transpose : (𝐞 i j a)ᵀ = 𝐞 j i a := by simp [transvection]

theorem letter_map (f : R →+* R') : (𝐞 i j a).map f = 𝐞 i j (f a) := by
  ext k l; simp [letter_apply, apply_ite f]

theorem map_one_matrix (f : R →+* R') : (1 : Matrix ι ι R).map f = 1 := Matrix.map_one f (map_zero f) (map_one f)

variable [Fintype ι]

theorem letter_mulVec (v : ι → R) (k : ι) : (𝐞 i j a *ᵥ v) k = v k + if k = i then a * v j else 0 := by
  simp [transvection, add_mulVec, single_mulVec, Function.update_apply]

theorem vecMul_letter (v : ι → R) (l : ι) : (v ᵥ* 𝐞 i j a) l = v l + if l = j then a * v i else 0 := by
  rw [← mulVec_transpose, letter_transpose, letter_mulVec]

theorem letter_mul_apply (M : Matrix ι κ R) (k : ι) (l : κ) :
    (𝐞 i j a * M) k l = M k l + if k = i then a * M j l else 0 := letter_mulVec (fun k => M k l) k

theorem mul_letter_apply (M : Matrix κ ι R) (k : κ) (l : ι) :
    (M * 𝐞 i j a) k l = M k l + if l = j then a * M k i else 0 := vecMul_letter (M k) l

theorem letter_inv (h : i ≠ j) : (𝐞 i j a)⁻¹ = 𝐞 i j (-a) :=
  inv_eq_right_inv (by simp [transvection_mul_transvection_same _ _ h])

/-! ## Words -/

/-- The values of words whose letters have entries that satisfy `p`. -/
inductive WordWith (p : R → Prop) : Matrix ι ι R → Prop
  | one : WordWith p 1
  | step {i j : ι} {a : R} {P : Matrix ι ι R} : i ≠ j → p a → WordWith p P → WordWith p (𝐞 i j a * P)

/-- The values of words over a subring. -/
abbrev Word (T : Subring R) (P : Matrix ι ι R) : Prop := WordWith (· ∈ T) P

variable {p q : R → Prop} {P Q x : Matrix ι ι R}

theorem WordWith.letter (h : i ≠ j) (ha : p a) : WordWith p (𝐞 i j a) :=
  mul_one (𝐞 i j a) ▸ WordWith.one.step h ha

theorem WordWith.mul (hP : WordWith p P) (hQ : WordWith p Q) : WordWith p (P * Q) := by
  induction hP with
  | one => rwa [one_mul]
  | step h ha _ ih => rw [mul_assoc]; exact ih.step h ha

theorem WordWith.map {q : R' → Prop} (hP : WordWith p P) (f : R →+* R') (h : ∀ a, p a → q (f a)) :
    WordWith q (P.map f) := by
  induction hP with
  | one => rw [Matrix.map_one f (map_zero f) (map_one f)]; exact .one
  | step hij ha _ ih => rw [Matrix.map_mul, letter_map]; exact ih.step hij (h _ ha)

theorem WordWith.mono (hP : WordWith p P) (h : ∀ a, p a → q a) : WordWith q P := hP.map (RingHom.id R) h

theorem WordWith.transpose (hP : WordWith p P) : WordWith p Pᵀ := by
  induction hP with
  | one => rw [transpose_one]; exact .one
  | step h ha _ ih => rw [transpose_mul, letter_transpose]; exact ih.mul (.letter h.symm ha)

theorem WordWith.det (hP : WordWith p P) : P.det = 1 := by
  induction hP with
  | one => exact det_one
  | step h _ _ ih => rw [det_mul, ih, det_transvection_of_ne _ _ h, mul_one]

theorem WordWith.unit (hP : WordWith p P) : IsUnit P.det := hP.det ▸ isUnit_one

theorem WordWith.mul_inv (hP : WordWith p P) : P * P⁻¹ = 1 := mul_nonsing_inv _ hP.unit

theorem WordWith.inv_mul (hP : WordWith p P) : P⁻¹ * P = 1 := nonsing_inv_mul _ hP.unit

theorem WordWith.inv' (hP : WordWith p P) (hp : ∀ a, p a → p (-a)) : WordWith p P⁻¹ := by
  induction hP with
  | one => rw [inv_one]; exact .one
  | step h ha _ ih => rw [Matrix.mul_inv_rev, letter_inv h]; exact ih.mul (.letter h (hp _ ha))

theorem WordWith.inv (hP : WordWith (· ∈ T) P) : Word T P⁻¹ := hP.inv' fun _ => neg_mem

theorem WordWith.matrixIn (hP : WordWith (· ∈ T) P) : MatrixIn T P := by
  induction hP with
  | one => exact .one
  | step _ ha _ ih => exact (MatrixIn.letter ha).mul ih

/-! ## Several moves at once -/

/-- The rows and the columns in which `x` has entries are disjoint. Multiplication by `1 + x` then makes several moves
at once. -/
def Separated (x : Matrix ι ι R) : Prop := ∃ s : ι → Prop, ∀ i j, x i j ≠ 0 → s i ∧ ¬ s j

theorem Separated.transpose (h : Separated x) : Separated xᵀ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨fun i => ¬ s i, fun i j h => ⟨(hs j i h).2, not_not.2 (hs j i h).1⟩⟩

theorem separated_single (h : i ≠ j) : Separated (single i j a) :=
  ⟨(· = i), fun k l => by rw [single_apply]; grind⟩

theorem separated_upper (B : Matrix κ μ R) : Separated (fromBlocks 0 B 0 0 : Matrix (κ ⊕ μ) (κ ⊕ μ) R) :=
  ⟨fun i => i.isLeft, by rintro (i | i) (j | j) <;> simp⟩

theorem separated_lower (B : Matrix μ κ R) : Separated (fromBlocks 0 0 B 0 : Matrix (κ ⊕ μ) (κ ⊕ μ) R) :=
  ⟨fun i => i.isRight, by rintro (i | i) (j | j) <;> simp⟩

/-- The moves do not interfere, so `1 + x` is the product of one letter for each entry of `x`. -/
theorem Separated.word (h : Separated x) (hp : ∀ i j, p (x i j)) : WordWith p (1 + x) := by
  obtain ⟨s, hs⟩ := h
  have key : ∀ u : Finset (ι × ι), WordWith p (1 + of fun i j => if (i, j) ∈ u then x i j else 0) := fun u => by
    induction u using Finset.induction_on with
    | empty => convert WordWith.one (p := p) (ι := ι); ext i j; simp
    | insert c u hc ih =>
      obtain ⟨i, j⟩ := c
      by_cases h0 : x i j = 0
      · convert ih using 2; ext k l; simp only [of_apply, Finset.mem_insert]; grind
      · have hj : ∀ l, x j l = 0 := fun l => by_contra fun h => (hs i j h0).2 (hs j l h).1
        convert ih.step (i := i) (j := j) (by rintro rfl; exact h0 (hj _)) (hp i j) using 1
        ext k l
        simp only [letter_mul_apply, Matrix.add_apply, of_apply, Finset.mem_insert, Matrix.one_apply, hj]; grind
  convert key univ using 2; ext i j; simp

theorem word_upper [Fintype κ] [DecidableEq κ] {B : Matrix ι κ R} (h : MatrixIn T B) : Word T (fromBlocks 1 B 0 1) := by
  simpa [← fromBlocks_one, fromBlocks_add] using
    (separated_upper B).word (p := (· ∈ T)) (MatrixIn.blocks .zero h .zero .zero)

theorem word_lower [Fintype κ] [DecidableEq κ] {B : Matrix κ ι R} (h : MatrixIn T B) : Word T (fromBlocks 1 0 B 1) := by
  simpa [fromBlocks_transpose] using (word_upper h.transpose).transpose

theorem blocks_sub {ι : Type} (A A' : Matrix ι κ R) (B B' : Matrix ι ν R) (C C' : Matrix μ κ R) (D D' : Matrix μ ν R) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

/-! ## The tactic -/

/-- One step of `mem`; more can be added with `macro_rules`. -/
syntax "mem_step" : tactic
macro_rules | `(tactic| mem_step) => `(tactic| with_reducible first
  | assumption
  | (refine MatrixIn.entry ?_ _ _; assumption) | (refine VectorIn.entry ?_ _; assumption)
  | (apply WordWith.matrixIn; assumption)
  | (apply mem_𝒪_of_polys; assumption) | (apply VectorIn.to𝒪; assumption) | (apply MatrixIn.to𝒪; assumption)
  | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub
  | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.smul
  | apply MatrixIn.transpose | apply MatrixIn.single | apply MatrixIn.letter
  | apply MatrixIn.diagonal | apply MatrixIn.vecMulVec | apply MatrixIn.blocks
  | apply VectorIn.zero | apply VectorIn.add | apply VectorIn.sub | apply VectorIn.neg | apply VectorIn.smul
  | apply VectorIn.single | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot
  | apply X_mem_polys | apply C_mem_polys | apply truncate_mem_polys | apply X_mem_𝒪 | apply C_mem_𝒪
  | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem | apply Subring.sub_mem
  | apply Subring.neg_mem | apply Subring.mul_mem | apply pow_mem | apply ite_mem'
  | (apply sum_mem; intro _ _) | (apply prod_mem; intro _ _))

/-- Reduces `x ∈ T`, `VectorIn T a` and `MatrixIn T A` along the shape of the term, using hypotheses; it leaves what it
cannot close. -/
macro "mem" : tactic => `(tactic| focus repeat' mem_step)

end
end ShiftConjugacy
