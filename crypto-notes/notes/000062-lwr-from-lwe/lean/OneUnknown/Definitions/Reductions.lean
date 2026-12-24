import OneUnknown.Definitions.Problems

/-!
# Reductions and their cost

A reduction is a straight-line program that may call the solver. It computes with bits and with residues modulo
numbers up to some `q`, and each operation on these is one step. As in a circuit, naming a value that has already been
computed is free.

Programs are non-uniform, like circuits: one is written for each choice of the parameters and of the law of the errors,
and it has exact samplers. It cannot depend on the solver. `ReductionsPreserveHardness`, in `Statements`, tests the
model against Boolean circuits.
-/

noncomputable section
namespace OneUnknown

set_option checkBinderAnnotations false in
/-- The data that a program handles: bits, residues, and pairs and arrays of data. -/
class inductive Data : Type → Type 1
  | bit : Data Bool
  | residue (r : ℕ) [NeZero r] : Data (ZMod r)
  | pair (α β : Type) [Data α] [Data β] : Data (α × β)
  | array (ι α : Type) [Finite ι] [Data α] : Data (ι → α)

attribute [instance] Data.bit Data.residue Data.pair Data.array

/-- A matrix is the array of its rows. -/
instance (ι κ α : Type) [Finite ι] [Finite κ] [Data α] : Data (Matrix ι κ α) := .array ι (κ → α)

/-- The operations that take one step. The inverse of a non-unit is 0. -/
inductive Operation (q : ℕ) : {α β : Type} → [Data α] → [Data β] → (α → β) → Prop
  | logic (gate : Bool → Bool → Bool) : Operation q fun x : Bool × Bool => gate x.1 x.2
  | add {r} [NeZero r] : r ≤ q → Operation q fun x : ZMod r × ZMod r => x.1 + x.2
  | sub {r} [NeZero r] : r ≤ q → Operation q fun x : ZMod r × ZMod r => x.1 - x.2
  | mul {r} [NeZero r] : r ≤ q → Operation q fun x : ZMod r × ZMod r => x.1 * x.2
  | inv {r} [NeZero r] : r ≤ q → Operation q fun x : ZMod r => Ring.inverse x
  | equal {r} [NeZero r] : r ≤ q → Operation q fun x : ZMod r × ZMod r => decide (x.1 = x.2)
  | select {r} [NeZero r] : r ≤ q → Operation q fun x : Bool × ZMod r × ZMod r => if x.1 then x.2.1 else x.2.2
  | convert {r r'} [NeZero r] [NeZero r'] : r ≤ q → r' ≤ q → Operation q fun x : ZMod r => (x.val : ZMod r')
  | round {r r'} [NeZero r] [NeZero r'] (o : ℤ) : r ≤ q → r' ≤ q → Operation q fun x : ZMod r => roundTo r' o x

/-- `Program q W calls steps`: one program computes `W D` for every solver `D`, with at most so many calls to `D` and so
many further steps. There are no variables. To compute a value and keep the input as well, a program pairs the two. -/
inductive Program (q : ℕ) {X Y : Type} [Data X] [Data Y] :
    {α β : Type} → [Data α] → [Data β] → (Solver X Y → α → Law β) → (calls steps : ℕ) → Prop
  /-- Call the solver. -/
  | call : Program q (fun D x => D x) 1 0
  /-- Perform an operation. -/
  | operation {α β} [Data α] [Data β] {f : α → β} : Operation q f → Program q (fun _ x => .pure (f x)) 0 1
  /-- Draw one bit or one residue from a fixed law. A constant is a special case. -/
  | flip {α} [Data α] (μ : Law Bool) : Program q (fun _ (_ : α) => μ) 0 1
  | draw {α r} [Data α] [NeZero r] (μ : Law (ZMod r)) : r ≤ q → Program q (fun _ (_ : α) => μ) 0 1
  /-- Name the input, or a part of it. The index `i` is fixed in advance. -/
  | input {α} [Data α] : Program q (fun _ (x : α) => .pure x) 0 0
  | fst {α β} [Data α] [Data β] : Program q (fun _ (x : α × β) => .pure x.1) 0 0
  | snd {α β} [Data α] [Data β] : Program q (fun _ (x : α × β) => .pure x.2) 0 0
  | entry {ι α} [Finite ι] [Data α] (i : ι) : Program q (fun _ (x : ι → α) => .pure (x i)) 0 0
  /-- Run one program on the result of another. -/
  | andThen {α β γ} [Data α] [Data β] [Data γ] {V : Solver X Y → α → Law β} {W : Solver X Y → β → Law γ} {a c a' c'} :
      Program q V a c → Program q W a' c' → Program q (fun D x => (V D x).bind (W D)) (a + a') (c + c')
  /-- Run two programs on the same input, with independent coins. -/
  | pair {α β γ} [Data α] [Data β] [Data γ] {V : Solver X Y → α → Law β} {W : Solver X Y → α → Law γ} {a c a' c'} :
      Program q V a c → Program q W a' c' → Program q (fun D x => (V D x).prod (W D x)) (a + a') (c + c')
  /-- Run one program for each entry of an array, with independent coins. -/
  | array {ι α β} [Fintype ι] [Data α] [Data β] {W : ι → Solver X Y → α → Law β} {a c} :
      (∀ i, Program q (W i) a c) →
      Program q (fun D x => .pi fun i => W i D x) (Fintype.card ι * a) (Fintype.card ι * c)
  | mono {α β} [Data α] [Data β] {W : Solver X Y → α → Law β} {a c a' c'} :
      Program q W a c → a ≤ a' → c ≤ c' → Program q W a' c'

open Complexity in
/-- Data is shown to a Boolean circuit in the shared library's usual way: each residue in binary, one after another. -/
@[reducible] def Data.bits : {α : Type} → [Data α] → Bits α
  | _, .bit => inferInstance
  | _, @Data.residue r _ => (inferInstance : Bits (ZMod r))
  | _, @Data.pair α β a b => letI := a.bits; letI := b.bits; (inferInstance : Bits (α × β))
  | _, @Data.array ι α _ a => letI := a.bits; (inferInstance : Bits (ι → α))

/-- The number of gates that suffices for one step, if the moduli are at most `q`. -/
def gatesPerStep (q : ℕ) : ℕ := 100 * (Nat.clog 2 q + 2) ^ 3

/-- What a reduction may use. -/
structure Budget where
  /-- The largest modulus in which it computes. -/
  modulus : ℕ
  /-- The number of steps of each program. -/
  steps : ℕ
  /-- The number of calls that each program makes. -/
  calls : ℕ := 1
  /-- The number of programs. A hybrid argument has one for each of its steps. -/
  programs : ℕ := 1

/-- Definition 3.3. There are oracle programs `W i` such that, whenever none of them has advantage above `ε` on the
source with the help of a solver `D`, that solver has advantage at most `bound ε` on the target. -/
def Reduces {X' Y' X Y : Type} [Data X'] [Data Y'] [Data X] [Data Y]
    (source : Problem X' Y') (target : Problem X Y) (budget : Budget) (bound : ℝ → ℝ) : Prop :=
  ∃ W : Fin budget.programs → Solver X Y → Solver X' Y',
    (∀ i, Program budget.modulus (W i) budget.calls budget.steps) ∧
    ∀ D ε, (∀ i, source (W i D) ≤ ε) → target D ≤ bound ε

end OneUnknown
