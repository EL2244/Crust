import OneUnknown.Background.ProgramTactic

/-! # The cost of arithmetic on residues, vectors and matrices -/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

open Classical in
/-- Whether a residue is a unit, as a bit. -/
def isUnit {r : ℕ} (x : ZMod r) : Bool := decide (IsUnit x)

@[simp] theorem isUnit_iff {r : ℕ} {x : ZMod r} : isUnit x = true ↔ IsUnit x := by simp [isUnit]

namespace Rule
variable {q r r' c n : ℕ} [NeZero r] [NeZero r'] [Fact (r ≤ q)] [Fact (r' ≤ q)] {α ι κ μ : Type} [Data α]
  [Fintype ι] [Fintype κ] [Fintype μ]

theorem and : Computes q (fun x : Bool × Bool => x.1 && x.2) 1 := .operation (.logic _)

theorem or : Computes q (fun x : Bool × Bool => x.1 || x.2) 1 := .operation (.logic _)

theorem beq : Computes q (fun x : Bool × Bool => x.1 == x.2) 1 := .operation (.logic _)

theorem bne : Computes q (fun x : Bool × Bool => x.1 != x.2) 1 := .operation (.logic _)

theorem add : Computes q (fun x : ZMod r × ZMod r => x.1 + x.2) 1 := .operation (.add Fact.out)

theorem sub : Computes q (fun x : ZMod r × ZMod r => x.1 - x.2) 1 := .operation (.sub Fact.out)

theorem mul : Computes q (fun x : ZMod r × ZMod r => x.1 * x.2) 1 := .operation (.mul Fact.out)

theorem inv : Computes q (fun x : ZMod r => Ring.inverse x) 1 := .operation (.inv Fact.out)

theorem equal : Computes q (fun x : ZMod r × ZMod r => decide (x.1 = x.2)) 1 := .operation (.equal Fact.out)

theorem convert : Computes q (fun x : ZMod r => (x.val : ZMod r')) 1 := .operation (.convert Fact.out Fact.out)

theorem cast : Computes q (fun x : ZMod r => (x.cast : ZMod r')) 1 := convert.congr ZMod.natCast_val

theorem round {o : ℤ} : Computes q (fun x : ZMod r => roundTo r' o x) 1 := .operation (.round o Fact.out Fact.out)

theorem select [h : Residues q α c] : Computes q (fun x : Bool × α × α => if x.1 then x.2.1 else x.2.2) c := h.select

theorem neg : Computes q (fun x : ZMod r => -x) 2 :=
  .congr (f := fun x => 0 - x) (by program; cost) fun _ => zero_sub _

theorem isUnit : Computes q (fun x : ZMod r => isUnit x) 4 :=
  .congr (f := fun x => decide (x * Ring.inverse x = 1)) (by program; cost) fun x => Bool.eq_iff_iff.2 <| by
    simpa using ⟨IsUnit.of_mul_eq_one _, Ring.mul_inverse_cancel x⟩

theorem of : Computes q (fun x : ι → κ → α => Matrix.of x) 0 := Computes.input

theorem cons : Computes q (fun x : α × (Fin n → α) => (Fin.cons x.1 x.2 : Fin (n + 1) → α)) 0 :=
  Computes.array (c := 0) (Fin.cases Computes.input.fst fun i => Computes.input.snd.entry _ i)

theorem snoc : Computes q (fun x : (Fin n → α) × α => (Fin.snoc x.1 x.2 : Fin (n + 1) → α)) 0 :=
  Computes.array (c := 0) <| Fin.lastCases (Computes.input.snd.congr (by simp)) fun i =>
    (Computes.input.fst.entry _ i).congr (by simp)

theorem sumElim : Computes q (fun x : (ι → α) × (κ → α) => Sum.elim x.1 x.2) 0 :=
  Computes.array (c := 0) (Sum.rec (Computes.input.fst.entry _ ·) (Computes.input.snd.entry _ ·))

theorem addVec : Computes q (fun x : (ι → ZMod r) × (ι → ZMod r) => x.1 + x.2) (card ι) :=
  .congr (f := fun x i => x.1 i + x.2 i) (by program; cost) fun _ => rfl

theorem subVec : Computes q (fun x : (ι → ZMod r) × (ι → ZMod r) => x.1 - x.2) (card ι) :=
  .congr (f := fun x i => x.1 i - x.2 i) (by program; cost) fun _ => rfl

theorem negVec : Computes q (fun x : ι → ZMod r => -x) (2 * card ι) :=
  .congr (f := fun x i => -x i) (by program; cost) fun _ => rfl

theorem smulVec : Computes q (fun x : ZMod r × (ι → ZMod r) => x.1 • x.2) (card ι) :=
  .congr (f := fun x i => x.1 * x.2 i) (by program; cost) fun _ => rfl

theorem dotProduct : Computes q (fun x : (ι → ZMod r) × (ι → ZMod r) => x.1 ⬝ᵥ x.2) (2 * card ι + 1) := by
  classical
  suffices ∀ s : Finset ι, Computes q (fun x : (ι → ZMod r) × (ι → ZMod r) => ∑ i ∈ s, x.1 i * x.2 i) (2 * s.card + 1)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact Computes.const 0
  | insert i s new sum =>
    simp only [Finset.sum_insert new, Finset.card_insert_of_notMem new]
    program [sum]; cost

theorem mulVec : Computes q (fun x : Matrix ι κ (ZMod r) × (κ → ZMod r) => x.1 *ᵥ x.2) (card ι * (2 * card κ + 1)) :=
  .congr (f := fun x i => x.1 i ⬝ᵥ x.2) (by program; cost) fun _ => rfl

theorem vecMul : Computes q (fun x : (ι → ZMod r) × Matrix ι κ (ZMod r) => x.1 ᵥ* x.2) (card κ * (2 * card ι + 1)) :=
  .congr (f := fun x j => x.1 ⬝ᵥ fun i => x.2 i j) (by program; cost) fun _ => rfl

theorem addMatrix : Computes q (fun x : Matrix ι κ (ZMod r) × Matrix ι κ (ZMod r) => x.1 + x.2) (card ι * card κ) :=
  .congr (f := fun x => .of fun i => x.1 i + x.2 i) (by program; cost) fun _ => rfl

theorem subMatrix : Computes q (fun x : Matrix ι κ (ZMod r) × Matrix ι κ (ZMod r) => x.1 - x.2) (card ι * card κ) :=
  .congr (f := fun x => .of fun i => x.1 i - x.2 i) (by program; cost) fun _ => rfl

theorem negMatrix : Computes q (fun x : Matrix ι κ (ZMod r) => -x) (2 * card ι * card κ) :=
  .congr (f := fun x => .of fun i => -x i) (by program; cost) fun _ => rfl

theorem mulMatrix : Computes q (fun x : Matrix ι κ (ZMod r) × Matrix κ μ (ZMod r) => x.1 * x.2)
    (card ι * card μ * (2 * card κ + 1)) :=
  .congr (f := fun x => .of fun i => x.1 i ᵥ* x.2) (by program; cost) fun _ => rfl

end Rule
end OneUnknown
