import Mathlib
/-!
# The machines of the formal proof

Where the paper constructs a RAM, the formal proof constructs a program whose data are binary trees.
An input has a short part and perhaps some long strings (`BitArray`). Polynomials in the size `sz`
of the short part play the role of the paper's factors q^O(1). So `PolyTime` means time q^O(1), a
`Small` number is at most q^O(1), and `f ≼ g` says that 2^f ≤ 2^g q^O(1).
-/
namespace SatTimeSpace
open scoped BinaryTree

/-! ## Programs -/

/-- Binary trees are the only data. The tree `a △ b` has the halves `a` and `b`, and both halves of
`nil` are taken to be `nil`. -/
abbrev Tree := BinaryTree Unit

/-- A program maps a tree to a tree. The instruction `any` guesses its output, and `case` and `loop`
test whether the left half of their input is `nil`. -/
inductive Code where
  | nil | id | hd | tl | any
  | cons (f g : Code)
  | comp (f g : Code)
  | case (f g : Code)
  | loop (f : Code)

/-- `Eval e x y t`: program `e` on input `x` can stop with output `y` after `t` steps. -/
inductive Eval : Code → Tree → Tree → ℕ → Prop where
  | nil (x) : Eval .nil x .nil 1
  | id (x) : Eval .id x x 1
  | hd (x) : Eval .hd x x.left 1
  | tl (x) : Eval .tl x x.right 1
  | any (x y) : Eval .any x y (y.numNodes + 1)
  | cons {f g x y z s t} : Eval f x y s → Eval g x z t → Eval (.cons f g) x (y △ z) (s + t + 1)
  | comp {f g x y z s t} : Eval g x y s → Eval f y z t → Eval (.comp f g) x z (s + t + 1)
  | case0 {f g x y t} : x.left = .nil → Eval f x y t → Eval (.case f g) x y (t + 1)
  | case1 {f g x y t} : x.left ≠ .nil → Eval g x y t → Eval (.case f g) x y (t + 1)
  | loop0 {f x} : x.left = .nil → Eval (.loop f) x x 1
  | loop1 {f x y z s t} : x.left ≠ .nil → Eval f x y s → Eval (.loop f) y z t →
      Eval (.loop f) x z (s + t + 1)

/-- Programs that never guess. -/
def Code.Det : Code → Prop
  | .any => False
  | .cons f g | .comp f g | .case f g => f.Det ∧ g.Det
  | .loop f => f.Det
  | _ => True

/-! ## Data -/

/-- A datum has a code, which is a tree, and a size. Long read-only parts hardly count in the size. -/
class Enc (α : Type) where
  enc : α → Tree
  sz : α → ℕ
export Enc (enc sz)

def encList {α : Type} [Enc α] : List α → Tree
  | [] => .nil
  | a :: l => enc a △ encList l
def szList {α : Type} [Enc α] : List α → ℕ
  | [] => 0
  | a :: l => sz a + szList l + 1

instance : Enc Tree := ⟨fun t => t, BinaryTree.numNodes⟩
instance : Enc Unit := ⟨fun _ => .nil, fun _ => 0⟩
instance : Enc Bool := ⟨fun b => cond b (.nil △ .nil) .nil, fun b => cond b 1 0⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) :=
  ⟨fun p => enc p.1 △ enc p.2, fun p => sz p.1 + sz p.2 + 1⟩
instance {α : Type} [Enc α] : Enc (List α) := ⟨encList, szList⟩
instance : Enc ℕ := ⟨fun n => enc n.bits, fun n => sz n.bits⟩

/-- A number in unary. -/
structure Unary where
  val : ℕ
instance : Enc Unary := ⟨fun u => enc (List.replicate u.val ()), fun u => u.val⟩

/-- A long string with random access. Only the logarithm of its length counts in the size. -/
structure BitArray where
  logLength : ℕ
  bit : ℕ → Bool
  out : ∀ i, 2 ^ logLength ≤ i → bit i = false

/-- The complete tree of depth d; the lowest bit of an index chooses first. -/
def full : ℕ → (ℕ → Bool) → Tree
  | 0, f => enc (f 0)
  | d + 1, f => (full d fun i => f (2 * i)) △ full d fun i => f (2 * i + 1)
instance : Enc BitArray :=
  ⟨fun A => enc (Unary.mk A.logLength) △ full A.logLength A.bit, fun A => A.logLength + 1⟩

/-! ## Time -/

section
variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

/-- Bounded by a polynomial in the size. -/
def Poly (n : α → ℕ) : Prop := ∃ K, ∀ x, n x ≤ (sz x + 2) ^ K

/-- Computed without guessing in time polynomial in the size. -/
def PolyTime (f : α → β) : Prop :=
  ∃ (e : Code) (t : α → ℕ), e.Det ∧ Poly t ∧ Poly (fun x => sz (f x)) ∧
    ∀ x, Eval e (enc x) (enc (f x)) (t x)

abbrev PolyTime2 (f : α → β → γ) : Prop := PolyTime fun z : α × β => f z.1 z.2
abbrev PolyTime3 (f : α → β → γ → δ) : Prop := PolyTime fun z : α × β × γ => f z.1 z.2.1 z.2.2

/-- A computed number whose value, not only its length, is polynomial. -/
def Small (n : α → ℕ) : Prop := PolyTime n ∧ Poly n

/-- A property decided in polynomial time. -/
def PolyPred (p : α → Prop) : Prop := PolyTime fun x => @decide (p x) (Classical.propDecidable _)

/-- The logarithm of the size; at least 1. -/
def lg (x : α) : ℕ := (sz x + 2).log2

/-- At most, up to a multiple of the logarithm of the size. -/
def LogLe (f g : α → ℚ) : Prop := ∃ K : ℕ, ∀ x, f x ≤ g x + (K : ℚ) * (lg x : ℚ)
infix:50 " ≼ " => LogLe

/-- `P` is accepted (some path stops) in nondeterministic time 2^n times a polynomial in the size.
This is required only of the inputs `x` such that `ok x j` holds for all `j` up to a multiple of the
logarithm of the time. In use, `ok x j` says that the supposed algorithm is correct on formulas with
2^j clauses. -/
def NTime (ok : α → ℕ → Prop) (P : α → Prop) (n : α → ℚ) : Prop :=
  ∃ (e : Code) (K : ℕ), ∀ (x : α) (N : ℕ), n x ≤ (N : ℚ) →
    (∀ j ≤ K * (N + lg x), ok x j) →
    (P x → ∃ y t, t ≤ 2 ^ (N + K * lg x) ∧ Eval e (enc x) y t) ∧
    (∀ y t, Eval e (enc x) y t → P x)
end

/-- A sequence in which each term leads to the next is a run. -/
theorem iterate_of_chain {σ : Type} {f : σ → σ} {r : ℕ → σ} {J : ℕ}
    (leads : ∀ i < J, f (r i) = r (i + 1)) (i : ℕ) (hi : i ≤ J) : f^[i] (r 0) = r i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih (by omega), leads i hi]

/-! ## Short data, and arrays of them -/

/-- Types with no long part: the size is that of the code, and codes are read back. -/
class Data (α : Type) [Enc α] where
  sz_eq : ∀ x : α, sz x = (enc x).numNodes
  dec : Tree → α
  dec_enc : ∀ x : α, dec (enc x) = x
  dec_pt : PolyTime dec

/-- A tree with n nodes as 2 n + 1 bits, in preorder. -/
def serialize : Tree → List Bool
  | .nil => [false]
  | .node _ a b => true :: (serialize a ++ serialize b)

/-- Read from the right, a 0 puts `nil` on a stack, and a 1 joins the two trees at its top. -/
def parseStep (b : Bool) (stack : List Tree) : List Tree :=
  cond b ((stack.headD .nil △ stack.tail.headD .nil) :: stack.tail.tail) (.nil :: stack)

/-- The tree at the front of a bit string. -/
def parse (l : List Bool) : Tree := (l.foldr parseStep []).headD .nil

/-- Row j of an array that holds data of size at most S. -/
def BitArray.row {σ : Type} [Enc σ] [Data σ] (A : BitArray) (S j : ℕ) : σ :=
  Data.dec (parse ((List.range (2 * S + 1)).map fun k => A.bit (j * (2 * S + 1) + k)))

/-- An array of 2^(rowDepth j S) bits has room for 2^(j+1) such rows. -/
def rowDepth (j S : ℕ) : ℕ := j + (2 * S + 1).log2 + 2

end SatTimeSpace
