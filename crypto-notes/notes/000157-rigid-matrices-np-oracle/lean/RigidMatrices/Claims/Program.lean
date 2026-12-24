import RigidMatrices.Decomposition.Sparse

/-!
# Programs that the verifier can afford

A round keeps its matrices in decomposed form. This file lists the operations that are cheap in that form. Sums, and
products with fixed sparse matrices, are exact. The product of two arbitrary matrices is known only up to a matrix of
low rank, because the cross terms are dropped. A matrix can also be lifted to a matrix of functions, though not to one
of our choice.

What is expensive is a *claim*, which says that the entries of a tuple of matrices lie in a code. So the aim is to check
any number of equations by a program that ends with a fixed number of claims (`Batching`).

The entries of all matrices lie in the ring `Fin n → K`, which has a coordinate for each rational place of the curve.
-/

noncomputable section

namespace RigidMatrices

open Finset

/-- The four codes. Their words are the first coefficients of functions on the curve. -/
inductive CodeName
  /-- The functions to which thin factors are lifted. -/
  | factor
  /-- A code that contains the products of two of these. -/
  | product
  /-- Functions to a low precision. -/
  | short
  /-- Functions with value zero, to a low precision. -/
  | vanishing
deriving DecidableEq

instance : Fintype CodeName :=
  ⟨{.factor, .product, .short, .vanishing}, fun c => by cases c <;> simp⟩

/-- The length of the codewords, and the number of fixed matrices. Neither depends on the order of the matrices. -/
structure Format where
  length : ℕ
  constants : ℕ
  length_pos : 0 < length

instance (φ : Format) : NeZero φ.length := ⟨φ.length_pos.ne'⟩

/-- All that the verifier needs from the curve: parity checks for the codes, and some fixed matrices. -/
structure Tables (K : Type) (φ : Format) (N n : ℕ) where
  check : CodeName → Fin φ.length × Fin n → Fin φ.length × Fin n → K
  const : Fin φ.constants → Square N (Fin n → K)

variable {K : Type} [Field K] {φ : Format} {N n : ℕ} {V α : Type}

/-- The matrix has rank at most `b` at every place. -/
def RankAtPlaces (b : ℕ) (H : Square N (Fin n → K)) : Prop := ∀ P, (H.map fun a => a P).rank ≤ b

/-- The first coefficients of a product of two power series. -/
def convolution {R : Type} [NonUnitalNonAssocSemiring R] {m : ℕ} (x y : Fin m → R) (k : Fin m) : R :=
  ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k.val then x i * y j else 0

namespace Tables

variable (T : Tables K φ N n)

/-- `x` is a word of the code `c`. -/
def IsWord (c : CodeName) (x : Fin φ.length → Fin n → K) : Prop :=
  ∀ r, ∑ i : Fin φ.length × Fin n, T.check c r i * x i.1 i.2 = 0

/-- At each position, the entries of the matrices `H k` form a word of the code `c`. -/
def Member (c : CodeName) (H : Fin φ.length → Square N (Fin n → K)) : Prop := ∀ u v, T.IsWord c fun k => H k u v

/-- What it takes to lift a decomposed matrix, by lifting its sparse part and each of its factors. -/
structure Lifts : Prop where
  lift_factor : ∀ a, ∃ x, T.IsWord .factor x ∧ x 0 = a
  lift_product : ∀ a, ∃ x, T.IsWord .product x ∧ x 0 = a
  mul : ∀ {x y}, T.IsWord .factor x → T.IsWord .factor y → T.IsWord .product (convolution x y)

end Tables

/-- An operation on registers in `V` that has one result. -/
inductive Operation (φ : Format) (V : Type)
  | zero
  | add (i j : V)
  | neg (i : V)
  | left (c : Fin φ.constants) (i : V)
  | right (i : V) (c : Fin φ.constants)
  | mul (i j : V)

/-- `z` is a possible result of the operation, if products may be wrong by a matrix of rank `b`. -/
def Operation.Result (T : Tables K φ N n) (b : ℕ) (x : V → Square N (Fin n → K)) (z : Square N (Fin n → K)) :
    Operation φ V → Prop
  | .zero => z = 0
  | .add i j => z = x i + x j
  | .neg i => z = -x i
  | .left c i => z = T.const c * x i
  | .right i c => z = x i * T.const c
  | .mul i j => RankAtPlaces b (z - x i * x j)

/-- One step of a program. -/
inductive Instruction (φ : Format) (V : Type)
  /-- Write the result of an operation into the register `target`. -/
  | set (target : V) (op : Operation φ V)
  /-- Lift the matrix in `source`, and write coefficient `k` into each register `v` with `targets v = some k`. -/
  | lift (targets : V → Option (Fin φ.length)) (source : V)

open Classical in
/-- The instruction can lead from the contents `x` of the registers to the contents `y`. -/
def Instruction.Step (T : Tables K φ N n) (b : ℕ) (x y : V → Square N (Fin n → K)) : Instruction φ V → Prop
  | .set target op => ∃ z, op.Result T b x z ∧ y = fun v => if v = target then z else x v
  | .lift targets source => ∃ z, T.Member .product z ∧ z 0 = x source ∧ y = fun v => (targets v).elim (x v) z

/-- The same for a list of instructions, which is carried out from its *last* member to its first. -/
def Runs (T : Tables K φ N n) (b : ℕ) (x : V → Square N (Fin n → K)) :
    List (Instruction φ V) → (V → Square N (Fin n → K)) → Prop
  | [], y => y = x
  | i :: earlier, y => ∃ x', Runs T b x earlier x' ∧ i.Step T b x' y

/-- A program with inputs indexed by `α` that ends with `m` claims. At the start every register holds an input. -/
structure Test (φ : Format) (α : Type) (m : ℕ) where
  registers : ℕ
  input : Fin registers → α
  program : List (Instruction φ (Fin registers))
  /-- The `i`-th claim says that the registers `claimed i` lie in the code `code i`. -/
  code : Fin m → CodeName
  claimed : Fin m → Fin φ.length → Fin registers

/-- The claims of the test are true of the contents `y` of the registers. -/
def Test.Passes {m : ℕ} (t : Test φ α m) (T : Tables K φ N n) (y : Fin t.registers → Square N (Fin n → K)) : Prop :=
  ∀ i, T.Member (t.code i) fun k => y (t.claimed i k)

/-- A condition on tuples of matrices, for all tables and all orders. -/
abbrev Condition (K : Type) (φ : Format) (α : Type) : Type :=
  ∀ ⦃N n : ℕ⦄, Tables K φ N n → (α → Square N (Fin n → K)) → Prop

/-- Any number `g` of instances of the condition `P` are checked by one test with `m` claims. The prover adds `helpers`
matrices to each instance, and `Helped` says what they must satisfy. -/
structure Batching (Valid : ∀ ⦃N n : ℕ⦄, Tables K φ N n → Prop) (P : Condition K φ α) {helpers : ℕ}
    (Helped : Condition K φ (α ⊕ Fin helpers)) (m : ℕ) : Prop where
  /-- A true instance has helpers. -/
  exists_helpers : ∀ {N n} {T : Tables K φ N n} {x}, Valid T → P T x → ∃ h, Helped T (Sum.elim x h)
  /-- If the products are exact and the helpers are right, the test passes. If it passes, and the errors of the products
  have a small enough rank, then all instances are true. -/
  exists_test : ∀ g, 0 < g → ∃ (t : Test φ (Fin g × (α ⊕ Fin helpers)) m) (C : ℕ),
    ∀ {N n} {T : Tables K φ N n} {b x y}, Valid T → Runs T b (x ∘ t.input) t.program y →
      (b = 0 → (∀ i, Helped T fun a => x (i, a)) → t.Passes T y) ∧
      (C * b < N → t.Passes T y → ∀ i, P T fun a => x (i, .inl a))

/-! ## The three kinds of equations -/

/-- The equation `X + Y = Z`. -/
def IsSum : Condition K φ (Fin 3) := fun _ _ _ x => x 0 + x 1 = x 2

/-- The equation `X Y = Z`. -/
def IsProduct : Condition K φ (Fin 3) := fun _ _ _ x => x 0 * x 1 = x 2

/-- The paper's third kind of equation: the entries lie in the code `c`. -/
def IsMember (c : CodeName) : Condition K φ (Fin φ.length) := fun _ _ T x => T.Member c x

end RigidMatrices
