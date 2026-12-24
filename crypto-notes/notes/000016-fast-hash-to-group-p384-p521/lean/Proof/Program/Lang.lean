import NistP.Cert.Shell.Basic
import NistP.Word.Table
/-!
# Straight-line programs on field elements

A device of the proofs: no statement mentions it.  A C function that consists of calls is, once read, a list of
calls on words.  Here the same list is seen on field elements, masks and byte strings.
-/
namespace HashToGroup.Program
open NistP Isa NistP.Shell

/-- What a group of words stands for: a field element, two side by side, a mask, a positive literal, or the bytes of an
element or of a wide input. -/
inductive Kind | fe | pair | mask | num | bytes | wide
  deriving DecidableEq, Repr

/-- A value; its kind says which member counts. -/
structure Val (K : Type) where
  f : K
  g : K
  m : Bool
  n : Nat
  b : List (BitVec 8)

abbrev Rel (K : Type) := List (Val K) → List (Val K) → Prop

inductive Ref (Cst : Type)
  | r (i : Nat)      -- a register: the inputs first, then the results of the calls in order
  | c (c : Cst)      -- a constant of the field
  | n (n : Nat)      -- a literal
  | b (b : Bool)     -- a constant mask
  deriving DecidableEq, Repr

structure Call (Key Cst : Type) where
  key : Key
  args : List (Ref Cst)
  nOut : Nat
  deriving DecidableEq, Repr

structure Prog (Key Cst : Type) where
  nIn : Nat
  body : List (Call Key Cst)
  outs : List (Ref Cst)
  deriving DecidableEq, Repr

variable {K Key Cst : Type} [Zero K]

def Val.fe (x : K) : Val K := ⟨x, 0, false, 0, []⟩
def Val.pair (x y : K) : Val K := ⟨x, y, false, 0, []⟩
def Val.mask (p : Bool) : Val K := ⟨0, 0, p, 0, []⟩
def Val.num (n : Nat) : Val K := ⟨0, 0, false, n, []⟩
def Val.str (b : List (BitVec 8)) : Val K := ⟨0, 0, false, 0, b⟩

def Ref.eval (κ : Cst → K) (ρ : Nat → Val K) : Ref Cst → Val K
  | .r i => ρ i
  | .c x => .fe (κ x)
  | .n x => .num x
  | .b x => .mask x

/-- Registers `i, …, i + n - 1`. -/
def regs (ρ : Nat → Val K) : Nat → Nat → List (Val K)
  | _, 0 => []
  | i, n + 1 => ρ i :: regs ρ (i + 1) n

/-- The registers from `i` on hold results of the calls. -/
def Sat (D : Key → Rel K) (κ : Cst → K) (ρ : Nat → Val K) : Nat → List (Call Key Cst) → Prop
  | _, [] => True
  | i, s :: r => D s.key (s.args.map (Ref.eval κ ρ)) (regs ρ i s.nOut) ∧ Sat D κ ρ (i + s.nOut) r

/-- What a program does, given what the functions that it calls do. -/
def Prog.Does (P : Prog Key Cst) (D : Key → Rel K) (κ : Cst → K) : Rel K := fun xs ys =>
  ∃ ρ, xs = regs ρ 0 P.nIn ∧ ys = P.outs.map (Ref.eval κ ρ) ∧ Sat D κ ρ P.nIn P.body

/-- The functions of the list do what their programs do. -/
def Unfolds (D : Key → Rel K) (κ : Cst → K) (T : List (Key × Prog Key Cst)) : Prop :=
  ∀ e ∈ T, ∀ xs ys, D e.1 xs ys → e.2.Does D κ xs ys

end HashToGroup.Program
