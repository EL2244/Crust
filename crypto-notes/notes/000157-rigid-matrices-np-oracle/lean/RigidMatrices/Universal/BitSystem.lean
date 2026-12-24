import RigidMatrices.Definitions
import RigidMatrices.System.Language
import RigidMatrices.System.Numbering
import RigidMatrices.Universal.Arithmetic
import RigidMatrices.Universal.Positions

/-!
# Constraint systems on matrices of bits

These are the systems that a verifier has to check. A variable is a stack of `2 ^ μ` matrices of bits. A constraint is
an entrywise NAND, in which the bits of the index of one operand may be flipped, or a matrix multiplication for each
member of the stack, or it sets a variable to a given input.

Products are taken modulo a number `q`. The main theorem takes the characteristic, and the second theorem takes `q = 0`,
which gives products over the integers.
-/

noncomputable section

namespace RigidMatrices

open Finset Position

/-- A matrix of bits, of order `N = 2 ^ ν`. -/
abbrev BitMatrix (ν : ℕ) : Type := Square (2 ^ ν) Bool

/-- A list of `2 ^ μ` such matrices. -/
abbrev Stack (μ ν : ℕ) : Type := Position μ ν → Bool

variable {q μ ν w : ℕ}

namespace Stack

/-- The entrywise NAND of `X` and a copy of `Y` in which the bits `c` of the index are flipped. -/
def nand (c : Position μ ν) (X Y : Stack μ ν) : Stack μ ν := fun x => !(X x && Y (shift c x))

/-- The stack with `M` on top of zero matrices. -/
def single (M : BitMatrix ν) : Stack μ ν := fun x => x.1 = 0 && M x.2.1 x.2.2

/-- The matrices of `C` are the products of those of `A` and `B`, modulo `q`. -/
def Multiplies (q : ℕ) (A B : Stack μ ν) (C : Position μ ν → ℕ) : Prop :=
  ∀ l u v, C (l, u, v) ≡ ∑ t, (A (l, u, t)).toNat * (B (l, t, v)).toNat [MOD q]

/-- The numbers with the given binary digits. -/
def ofDigits (digit : Fin (ν + 1) → Stack μ ν) (x : Position μ ν) : ℕ :=
  ∑ i : Fin (ν + 1), 2 ^ i.val * (digit i x).toNat

end Stack

/-- One constraint of each kind, on variables with the names `0, …, w - 1`. -/
structure BitConstraints (μ ν w : ℕ) where
  (first second nand : Fin w)
  offset : Position μ ν
  (left right : Fin w)
  digit : Fin (ν + 1) → Fin w
  input : Fin w
  value : BitMatrix ν

/-- The values `X` satisfy the three constraints. -/
structure BitConstraints.Hold (q : ℕ) (e : BitConstraints μ ν w) (X : Fin w → Stack μ ν) : Prop where
  nand : X e.nand = .nand e.offset (X e.first) (X e.second)
  product : Stack.Multiplies q (X e.left) (X e.right) (Stack.ofDigits fun i => X (e.digit i))
  input : X e.input = .single e.value

/-- A system with `w` variables and `w` constraints of each kind. -/
abbrev BitSystem (μ ν w : ℕ) : Type := Fin w → BitConstraints μ ν w

/-- Some values satisfy all the constraints. -/
def BitSystem.Satisfiable (q : ℕ) (s : BitSystem μ ν w) : Prop := ∃ X : Fin w → Stack μ ν, ∀ i, (s i).Hold q X

instance : Data (BitConstraints μ ν w) :=
  .comap fun e => (e.first, e.second, e.nand, e.offset, e.left, e.right, e.digit, e.input, e.value)

/-! ## The systems as a language -/

/-- A true equation between stacks, of one of the three kinds. -/
inductive BitSystem.Fact (q μ ν : ℕ)
  | nand (c : Position μ ν) (X Y : Stack μ ν)
  | product (A B : Stack μ ν) (digit : Fin (ν + 1) → Stack μ ν) (holds : Stack.Multiplies q A B (Stack.ofDigits digit))
  | input (M : BitMatrix ν)

/-- One of the three constraints states the equation, when each stack is replaced by the variable that names it. -/
def BitConstraints.State (name : Stack μ ν → ℕ) (e : BitConstraints μ ν w) : BitSystem.Fact q μ ν → Prop
  | .nand c X Y => e.first = name X ∧ e.second = name Y ∧ e.nand = name (.nand c X Y) ∧ e.offset = c
  | .product A B digit _ => e.left = name A ∧ e.right = name B ∧ ∀ i, e.digit i = name (digit i)
  | .input M => e.input = name (.single M) ∧ e.value = M

/-- The verifier may spend `N²` on each constraint. -/
def BitSystem.language (q μ ν w slack : ℕ) : Language (BitSystem μ ν w) (Stack μ ν) where
  Solves s X := ∀ i, (s i).Hold q fun a => X a
  Fact := Fact q μ ν
  dense _ := false
  Contains s name f := ∃ i, (s i).State name f
  cost := 2 ^ (2 * ν)
  denseCost := 0
  slack := slack

theorem BitSystem.language_satisfiable {slack : ℕ} {s : BitSystem μ ν w} :
    (language q μ ν w slack).Satisfiable s ↔ s.Satisfiable q :=
  ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨X, h⟩ => ⟨fun i => if h : i < w then X ⟨i, h⟩ else default, by simpa [language] using h⟩⟩

/-- A system has room for `size` equations, each of which mentions at most `ν + 3` variables. -/
theorem BitSystem.hasRoom {slack size v : ℕ} (room : (ν + 3) * (size + 1) < w) (small : w ≤ 2 ^ ν) :
    (language q μ ν w slack).HasRoom (2 ^ ν) size v := by
  intro (facts : List (Fact q μ ν)) (length : facts.length ≤ size) _
  let zero : Stack μ ν := .single (.of fun _ _ => false)
  let values : Fact q μ ν → List (Stack μ ν)
    | .nand c X Y => [X, Y, .nand c X Y]
    | .product A B digit _ => A :: B :: .ofFn digit
    | .input M => [.single M]
  obtain ⟨name, X, isZero, named⟩ := exists_names (W := w) (arity := ν + 3)
    (.nand (ofNat 0) zero zero :: facts) values zero (fun f => by cases f <;> simp [values])
    ((Nat.mul_le_mul_left _ (Nat.succ_le_succ length)).trans_lt room)
  have isOne := named _ List.mem_cons_self (.nand (ofNat 0) zero zero) (by simp [values])
  -- Constraints that are not needed speak about the zero stack.
  let padding : BitConstraints μ ν w :=
    { first := name zero, second := name zero, nand := name (.nand (ofNat 0) zero zero), offset := ofNat 0
      left := name zero, right := name zero, digit := fun _ => name zero
      input := name zero, value := .of fun _ _ => false }
  have trivial : padding.Hold q fun i => X i := by
    constructor <;> simp only [padding, isZero, isOne]
    · simp [Stack.Multiplies, Stack.ofDigits, zero, Stack.single, Nat.ModEq]
    · rfl
  obtain ⟨s, hold, state⟩ := exists_table (W := w) facts (by rw [Nat.add_mul] at room; omega)
    (Holds := fun e => e.Hold q fun i => X i) (BitConstraints.State fun x => name x) trivial fun f mem => by
      have named := named f (List.mem_cons_of_mem _ mem)
      cases f <;>
        simp only [values, List.forall_mem_cons, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at named
      case nand c U V =>
        exact ⟨{ padding with first := name U, second := name V, nand := name (.nand c U V), offset := c },
          ⟨by simp only [named], trivial.product, trivial.input⟩, rfl, rfl, rfl, rfl⟩
      case product A B digit holds =>
        exact ⟨{ padding with left := name A, right := name B, digit := fun i => name (digit i) },
          ⟨trivial.nand, by simpa only [named] using holds, trivial.input⟩, rfl, rfl, fun _ => rfl⟩
      case input M =>
        exact ⟨{ padding with input := name (.single M), value := M },
          ⟨trivial.nand, trivial.product, named.1⟩, rfl, rfl⟩
  exact ⟨s, fun x => name x, fun x => (name x).2.trans_le small, state, X, hold⟩

end RigidMatrices
