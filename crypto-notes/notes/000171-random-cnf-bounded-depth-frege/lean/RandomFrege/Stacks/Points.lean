import Mathlib
/-!
# Points

Each variable has an infinite stack of bits: its present value on top, and its future values beneath.
-/
namespace RandomFrege
variable {V : Type}

/-- Position 0 is the top. -/
abbrev Stack := ℕ → Bool

abbrev Point (V : Type) := V → Stack

/-- The top `h` bits of every stack. -/
def topBits (h : ℕ) (x : Point V) : V × Fin h → Bool := fun p => x p.1 p.2

variable [DecidableEq V]

/-- Delete the top bit of each stack in `A`. -/
def pop (A : Finset V) (x : Point V) : Point V := fun v j => x v (if v ∈ A then j + 1 else j)

/-- Place the bit `a v` on the stack of each `v` in `A`. -/
def push (A : Finset V) (a : V → Bool) (x : Point V) : Point V
  | v, 0 => if v ∈ A then a v else x v 0
  | v, j + 1 => x v (if v ∈ A then j else j + 1)

variable {A B : Finset V} {a : V → Bool} {x : Point V}

@[simp] theorem pop_empty : pop ∅ x = x := by
  funext v j
  simp [pop]

theorem pop_of_notMem {v : V} (h : v ∉ A) : pop A x v = x v := by
  funext j
  simp [pop, h]

theorem pop_pop (h : ∀ v ∈ A, v ∉ B) : pop B (pop A x) = pop (A ∪ B) x := by
  funext v j
  by_cases hA : v ∈ A <;> simp [pop, hA, h v]

/-- Pushing the old top bits back undoes a pop. -/
theorem push_pop (sub : B ⊆ A) (old : ∀ v ∈ B, x v 0 = a v) : push B a (pop A x) = pop (A \ B) x := by
  funext v j
  by_cases h : v ∈ B
  · cases j <;> simp [pop, push, h, sub h, old v h]
  · cases j <;> simp [pop, push, h]

@[fun_prop] theorem measurable_pop : Measurable (pop A) := by
  unfold pop
  fun_prop

@[fun_prop] theorem measurable_push : Measurable (push A a) := by
  refine Measurable.of_eval fun v => Measurable.of_eval fun j => ?_
  cases j <;> simp only [push] <;> split_ifs <;> fun_prop

end RandomFrege
