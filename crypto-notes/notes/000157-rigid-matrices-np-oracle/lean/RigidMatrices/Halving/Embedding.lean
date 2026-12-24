import RigidMatrices.Halving.System
import RigidMatrices.Universal.BitSystem

/-!
# Constraints on bits as matrix equations

A stack is cut into `2 ^ h` families of `2 ^ j` matrices of zeros and ones. A matrix has such entries if it is its own
entrywise square. A NAND is one minus an entrywise product, and a flip of the index translates each family.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {K : Type} [Field K] {q ν n h j w : ℕ}

variable (K n) in
/-- The family number `a` of a stack. -/
def Stack.family (X : Stack (h + j) ν) (a : BitVec h) : Family K ν n j :=
  fun ℓ => .of fun u v _ => (X (a ++ ℓ, u, v)).toNat

/-- The entrywise product. -/
def Family.hadamard (X Y : Family K ν n j) : Family K ν n j := fun ℓ => X ℓ ⊙ Y ℓ

/-- The family whose entries are all one. -/
def Family.ones : Family K ν n j := fun _ => .of fun _ _ => 1

/-- The family number `a` of a stack whose index is flipped by `c`. -/
def flipped (X : BitVec h → Family K ν n j) (c : Position (h + j) ν) (a : BitVec h) : Family K ν n j :=
  fun ℓ => .of fun u v => X (a ^^^ c.1.extractLsb' j h) (ℓ ^^^ c.1.extractLsb' 0 j) (u ^^^ c.2.1) (v ^^^ c.2.2)

/-- The NAND, the product, and the zeros below the input, as equations for the families number `a`. Here `times` is to
be the entrywise product, and `ones` the family of all ones. -/
def BitConstraints.Equations (e : BitConstraints (h + j) ν w) (X : Fin w → BitVec h → Family K ν n j)
    (times : Family K ν n j → Family K ν n j → Family K ν n j) (ones : Family K ν n j) (a : BitVec h) : Prop :=
  X e.nand a + times (X e.first a) (flipped (X e.second) e.offset a) = ones ∧
    ∑ t ∈ range (ν + 1), ((2 ^ t : ℕ) : K) • X (e.digit (.ofNat _ t)) a = X e.left a * X e.right a ∧
    (a = 0 ∨ X e.input a = 0)

/-- Some families of zeros and ones begin with the inputs of `s` and satisfy its equations. -/
def BitSystem.SolvableWith (s : BitSystem (h + j) ν w) (times : Family K ν n j → Family K ν n j → Family K ν n j) :
    Prop :=
  ∃ (X : Fin w → BitVec h → Family K ν n j) (ones : Family K ν n j), ones = .ones ∧
    (∀ i, X (s i).input 0 = (Stack.single (s i).value).family K n (0 : BitVec h)) ∧
    ∀ a i, times (X i a) (X i a) = X i a ∧ (s i).Equations X times ones a

theorem BitVec.forall_append {P : BitVec (h + j) → Prop} : (∀ l, P l) ↔ ∀ (a : BitVec h) (ℓ : BitVec j), P (a ++ ℓ) :=
  ⟨fun all _ _ => all _, fun all l => BitVec.extractLsb'_append_extractLsb' (x := l) ▸ all ..⟩

omit [Field K] in
theorem Family.ext_iff {X Y : Family K ν n j} : X = Y ↔ ∀ ℓ u v P, X ℓ u v P = Y ℓ u v P :=
  ⟨by simp +contextual, fun same => by ext ℓ u v P; exact same ..⟩

/-! ## The three kinds of constraints -/

variable [NeZero n]

namespace Stack

variable (K n) (X Y Z : Stack (h + j) ν)

theorem eq_iff_family : X = Y ↔ ∀ a, X.family K n a = Y.family K n a := by
  have table (x y : Bool) : (x.toNat : K) = y.toNat ↔ x = y := by cases x <;> cases y <;> simp
  rw [funext_iff]
  simp only [Family.ext_iff, family, of_apply, table, forall_const, Prod.forall, BitVec.forall_append]

theorem eq_nand_iff (c : Position (h + j) ν) :
    Z = .nand c X Y ↔ ∀ a, Z.family K n a + (X.family K n a).hadamard (flipped (Y.family K n) c a) = .ones := by
  have table (x y z : Bool) : (z.toNat : K) + x.toNat * y.toNat = 1 ↔ z = !(x && y) := by
    cases x <;> cases y <;> cases z <;> simp
  rw [funext_iff]
  simp only [Family.ext_iff, Family.hadamard, Family.ones, flipped, family, Matrix.hadamard, Pi.add_apply,
    Pi.mul_apply, Pi.one_apply, Matrix.add_apply, of_apply, table, forall_const, ← BitVec.xor_append,
    BitVec.extractLsb'_append_extractLsb', Prod.forall, BitVec.forall_append, nand, Position.shift]

theorem multiplies_iff [CharP K q] (digit : Fin (ν + 1) → Stack (h + j) ν) : Multiplies q X Y (ofDigits digit) ↔
    ∀ a, ∑ t ∈ range (ν + 1), ((2 ^ t : ℕ) : K) • (digit (.ofNat _ t)).family K n a =
      X.family K n a * Y.family K n a := by
  simp only [Multiplies, BitVec.forall_append, ← CharP.natCast_eq_natCast K q, Family.ext_iff, sum_range]
  simp [ofDigits, family, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_apply]

omit [NeZero n] in
theorem family_single (M : BitMatrix ν) {a : BitVec h} (ne : a ≠ 0) :
    (single M).family K n a = (0 : Family K ν n j) := by
  refine Family.ext_iff.2 fun ℓ u v P => ?_
  have : ¬a ++ ℓ = 0 := fun zero => ne <| by
    simpa [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' j h) zero
  simp only [family, single, of_apply, decide_eq_false this]
  simp

end Stack

variable [CharP K q]

theorem BitConstraints.hold_iff (e : BitConstraints (h + j) ν w) (X : Fin w → Stack (h + j) ν) :
    e.Hold q X ↔ (X e.input).family K n 0 = (Stack.single e.value).family K n (0 : BitVec h) ∧
      ∀ a, e.Equations (fun i => (X i).family K n) Family.hadamard .ones a := by
  have nand := Stack.eq_nand_iff K n (X e.first) (X e.second) (X e.nand) e.offset
  have product := Stack.multiplies_iff K n (X e.left) (X e.right) fun i => X (e.digit i)
  have input := Stack.eq_iff_family K n (X e.input) (.single e.value)
  have empty {a : BitVec h} := Stack.family_single K n (j := j) (a := a) e.value
  constructor
  · exact fun holds => ⟨input.1 holds.input 0, fun a => ⟨nand.1 holds.nand a, product.1 holds.product a,
      or_iff_not_imp_left.2 fun ne => (input.1 holds.input a).trans (empty ne)⟩⟩
  · refine fun ⟨top, all⟩ => ⟨nand.2 fun a => (all a).1, product.2 fun a => (all a).2.1, input.2 fun a => ?_⟩
    by_cases zero : a = 0
    exacts [zero ▸ top, ((all a).2.2.resolve_left zero).trans (empty zero).symm]

/-! ## Solutions -/

/-- Each entry takes at all places the value that it had at the first. -/
def Family.firstPlace (X : Family K ν n j) : Family K ν n j := fun ℓ => .of fun u v _ => X ℓ u v 0

/-- Families that are their own entrywise squares hold a stack of bits at the first place. -/
theorem Stack.exists_family_eq {X : BitVec h → Family K ν n j} (square : ∀ a, (X a).hadamard (X a) = X a) :
    ∃ Y : Stack (h + j) ν, Y.family K n = fun a => (X a).firstPlace := by
  classical
  have bit {x : K} (square : x * x = x) : ((decide (x = 1)).toNat : K) = x := by
    obtain rfl | rfl := IsIdempotentElem.iff_eq_zero_or_one.1 square <;> simp
  refine ⟨fun x => X (x.1.extractLsb' j h) (x.1.extractLsb' 0 j) x.2.1 x.2.2 0 = 1,
    funext fun a => Family.ext_iff.2 fun ℓ u v P => ?_⟩
  simpa only [family, Family.firstPlace, of_apply, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right] using bit (x := X a ℓ u v 0) (Family.ext_iff.1 (square a) ℓ u v 0)

/-- The values of a solution at the first place form a solution by themselves. -/
theorem BitConstraints.Equations.firstPlace {e : BitConstraints (h + j) ν w} {X : Fin w → BitVec h → Family K ν n j}
    {a : BitVec h} : e.Equations X Family.hadamard .ones a →
    e.Equations (fun i a => (X i a).firstPlace) Family.hadamard .ones a := by
  rintro ⟨nand, product, input⟩
  refine ⟨congrArg Family.firstPlace nand, Family.ext_iff.2 fun ℓ u v _ => ?_,
    input.imp_right (congrArg Family.firstPlace)⟩
  simpa [Family.firstPlace, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_apply] using Family.ext_iff.1 product ℓ u v 0

/-- The constraints have a solution if and only if the equations do. -/
theorem BitSystem.satisfiable_iff (s : BitSystem (h + j) ν w) :
    s.Satisfiable q ↔ s.SolvableWith (Family.hadamard (K := K) (n := n)) := by
  simp only [Satisfiable, BitConstraints.hold_iff (K := K) (n := n)]
  constructor
  · refine fun ⟨X, holds⟩ => ⟨fun i => (X i).family K n, _, rfl, fun i => (holds i).1, fun a i =>
      ⟨Family.ext_iff.2 fun ℓ u v P => ?_, (holds i).2 a⟩⟩
    simp only [Family.hadamard, Matrix.hadamard, Stack.family, of_apply]
    cases X i (a ++ ℓ, u, v) <;> simp
  · rintro ⟨X, _, rfl, inputs, equations⟩
    choose Y same using fun i => Stack.exists_family_eq fun a => (equations a i).1
    refine ⟨Y, fun i => ?_⟩
    simp only [same]
    exact ⟨congrArg Family.firstPlace (inputs i), fun a => (equations a i).2.firstPlace⟩

end RigidMatrices
