import Shared.Complexity.Timed.Machine

/-! Joining machines in the sum of their times, and single passes over a string. -/

noncomputable section

namespace Complexity

open Function Timed

/-- Three stacks are enough for the programs that follow. -/
inductive Timed.Slot
  | input | work | output
deriving DecidableEq

instance : Fintype Slot := ⟨{.input, .work, .output}, fun k => by cases k <;> simp⟩

variable {α : Type} {i m o o' : α → List Bool} {T T' : α → ℕ}

/-- A program whose time is at most `c * T a + c` gives a machine. -/
theorem InTime.of_prog (p : Prog Slot) (c : ℕ)
    (h : ∀ a, Ends p (initial .input (i a)) 0 fun s t => s .output = o a ∧ t ≤ c * T a + c) : InTime i o T :=
  (p.inTime (by decide) h).mono ⟨c, fun _ => le_rfl⟩

/-- One machine works on the output of another. -/
theorem InTime.comp (h : InTime i m T) (h' : InTime m o T') : InTime i o fun a => T a + T' a :=
  .of_prog (.assign h .input .work ;; .assign h' .work .output) 2 fun a =>
    .seq <| .assign a rfl <| .assign a rfl ⟨rfl, by simp [initial]; omega⟩

/-- Two machines work on the same input, one after the other. -/
theorem InTime.append (h : InTime i o T) (h' : InTime i o' T) : InTime i (fun a => o a ++ o' a) T :=
  .of_prog (.assign h' .input .output ;; .prepend h .input .output) 2 fun a =>
    .seq <| .assign a rfl <| .prepend a rfl ⟨rfl, by simp [initial]; omega⟩

theorem InTime.cons (b : Bool) (h : InTime i o T) : InTime i (fun a => b :: o a) T :=
  .append (o := fun _ => [b]) (.of_prog (.push .output b) 1 fun _ => .push ⟨rfl, by omega⟩) h

theorem InTime.const (y : List Bool) : InTime i (fun _ => y) T := by
  induction y with
  | nil => exact .of_prog .skip 1 fun _ => .skip ⟨rfl, by omega⟩
  | cons b y ih => exact ih.cons b

/-- A pass over the input, in which each step takes constant time apart from the bits that it adds to the result. -/
theorem InTime.foldl (f : List Bool → Bool → List Bool) (y : List Bool) (body : Bool → Prog Slot) (c : ℕ)
    (h : ∀ b s t, Ends (body b) s t fun s' t' =>
      s' = update s .output (f (s .output) b) ∧ t' + (s .output).length ≤ t + c + (f (s .output) b).length) :
    InTime (fun x => x) (fun x => x.foldl f y) fun x => x.length + (x.foldl f y).length := by
  have pass (x : List Bool) (s : Store Slot) (t : ℕ) (hx : s .input = x) : Ends (.forEach .input body) s t fun s' t' =>
      s' .output = x.foldl f (s .output) ∧ t' + (s .output).length ≤ t + (c + 3) * x.length + 1 + (s' .output).length := by
    induction x generalizing s t with
    | nil => exact .exit hx ⟨rfl, by omega⟩
    | cons b x ih =>
      refine .forEach_cons hx ((h b _ _).mono ?_)
      rintro _ t₁ ⟨rfl, time₁⟩
      refine (ih _ t₁ rfl).mono fun s₂ t₂ ⟨result, time₂⟩ => ⟨result, ?_⟩
      simp [Nat.mul_succ] at time₁ time₂ ⊢
      omega
  refine (Prog.inTime (inp := Slot.input) (out := .output)
    (T := fun x => (c + 3) * x.length + (x.foldl f y).length + 2)
    (.assign (InTime.const (i := fun x => x) (T := fun _ => 0) y) .input .output ;; .forEach .input body) (by decide)
    fun x => .seq <| .assign x rfl <| (pass x _ _ rfl).mono fun s t ⟨result, time⟩ => ⟨result, ?_⟩).mono
      ((((BigO.of_le fun _ => Nat.le_add_right ..).const_mul _).add (.of_le fun _ => Nat.le_add_left ..)).add (.const 2))
  simp [result, initial] at time
  omega

theorem InTime.reverse : InTime i (fun a => (i a).reverse) fun a => (i a).length := by
  refine (((InTime.foldl (fun y b => b :: y) [] (.push .output) 0 fun b s t =>
    .push ⟨rfl, by simp; omega⟩).pull i).congr (by simp)).mono ⟨2, fun a => by simp; omega⟩

/-- Copying the input. -/
theorem InTime.self : InTime i i fun a => (i a).length :=
  (((InTime.reverse (i := i)).comp .reverse).congr (by simp)).mono ⟨2, fun a => by simp; omega⟩

end Complexity
