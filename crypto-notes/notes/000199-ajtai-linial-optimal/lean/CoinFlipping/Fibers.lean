import CoinFlipping.Definitions
import Shared.Probability.Basic

/-!
# Fibers and coalitions (Section 6)

The paper's sets `A_Q` and `A^Q`, and the elementary facts about them.
-/

namespace CoinFlipping

open Function

variable {ι : Type} {X : ι → Type} {V : Type} {Q Q' : Finset ι} {x y z : ∀ i, X i} {A : Set (∀ i, X i)}
  {f : (∀ i, X i) → V} {b : V}

/-! ## Fibers -/

theorem mem_fiber : y ∈ fiber Q x ↔ ∀ i ∉ Q, y i = x i := Iff.rfl

@[simp] theorem self_mem_fiber (Q : Finset ι) (x : ∀ i, X i) : x ∈ fiber Q x := fun _ _ => rfl

theorem fiber_symm (h : y ∈ fiber Q x) : x ∈ fiber Q y := fun i hi => (h i hi).symm

theorem fiber_trans (h : z ∈ fiber Q y) (h' : y ∈ fiber Q x) : z ∈ fiber Q x := fun i hi => (h i hi).trans (h' i hi)

theorem fiber_eq (h : y ∈ fiber Q x) : fiber Q y = fiber Q x :=
  Set.ext fun _ => ⟨(fiber_trans · h), (fiber_trans · (fiber_symm h))⟩

theorem fiber_mono (h : Q ⊆ Q') (hy : y ∈ fiber Q x) : y ∈ fiber Q' x := fun i hi => hy i fun hQ => hi (h hQ)

@[simp] theorem mem_fiber_empty : y ∈ fiber ∅ x ↔ y = x := by simp [mem_fiber, funext_iff]

@[simp] theorem mem_fiber_univ [Fintype ι] : y ∈ fiber Finset.univ x := by simp [mem_fiber]

theorem mem_fiber_singleton [DecidableEq ι] {i : ι} : y ∈ fiber {i} x ↔ ∃ a, update x i a = y := by
  refine ⟨fun h => ⟨y i, funext fun j => ?_⟩, ?_⟩
  · by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j]
  · rintro ⟨a, rfl⟩ j hj
    exact update_of_ne (by simpa using hj) _ _

/-- A move by two coalitions together is a move by one followed by a move by the other. -/
theorem mem_fiber_union [DecidableEq ι] : z ∈ fiber (Q ∪ Q') x ↔ ∃ y ∈ fiber Q x, z ∈ fiber Q' y := by
  refine ⟨fun h => ⟨fun i => if i ∈ Q then z i else x i, fun i hi => ite_eq_right hi, fun i hi => ?_⟩, ?_⟩
  · by_cases hQ : i ∈ Q
    · simp [hQ]
    · simp [hQ, h i, hi]
  · rintro ⟨y, hy, hz⟩
    exact fiber_trans (fiber_mono Finset.subset_union_right hz) (fiber_mono Finset.subset_union_left hy)

/-! ## Forcing -/

theorem CanForce.mono (h : CanForce Q f b x) (hQ : Q ⊆ Q') : CanForce Q' f b x :=
  h.imp fun _ hy => ⟨fiber_mono hQ hy.1, hy.2⟩

theorem canForce_of_eq (h : f x = b) : CanForce Q f b x := ⟨x, self_mem_fiber Q x, h⟩

theorem canForce_univ [Fintype ι] (f : (∀ i, X i) → V) (y x : ∀ i, X i) : CanForce Finset.univ f (f y) x :=
  ⟨y, mem_fiber_univ, rfl⟩

/-! ## The sets `A_Q` and `A^Q` -/

/-- `A_Q`: the points from which `Q` cannot get out of `A`. -/
def stuck (Q : Finset ι) (A : Set (∀ i, X i)) : Set (∀ i, X i) := {x | ∀ y ∈ fiber Q x, y ∈ A}

/-- `A^Q`: the points from which `Q` can get into `A`. -/
def reach (Q : Finset ι) (A : Set (∀ i, X i)) : Set (∀ i, X i) := {x | ∃ y ∈ fiber Q x, y ∈ A}

theorem mem_stuck : x ∈ stuck Q A ↔ ∀ y ∈ fiber Q x, y ∈ A := Iff.rfl

theorem mem_reach : x ∈ reach Q A ↔ ∃ y ∈ fiber Q x, y ∈ A := Iff.rfl

theorem stuck_subset (Q : Finset ι) (A : Set (∀ i, X i)) : stuck Q A ⊆ A := fun x h => h x (self_mem_fiber Q x)

@[simp] theorem stuck_empty (A : Set (∀ i, X i)) : stuck ∅ A = A := by ext; simp [mem_stuck]

theorem stuck_stuck [DecidableEq ι] (Q Q' : Finset ι) (A : Set (∀ i, X i)) : stuck Q (stuck Q' A) = stuck (Q ∪ Q') A := by
  ext x
  simp only [mem_stuck, mem_fiber_union]
  exact ⟨fun h z ⟨y, hy, hz⟩ => h y hy z hz, fun h y hy z hz => h z ⟨y, hy, hz⟩⟩

/-- A coalition can force a bit unless it is stuck at the other one. -/
theorem canForce_iff_not_stuck {f : (∀ i, X i) → Bool} {b : Bool} : CanForce Q f b x ↔ x ∉ stuck Q {y | f y = !b} := by
  simp [CanForce, mem_stuck]

theorem canLeave_iff : CanLeave Q A x ↔ x ∈ A ∧ x ∉ stuck Q A := by simp [CanLeave, mem_stuck]

theorem CanLeave.mono (h : CanLeave Q A x) (hQ : Q ⊆ Q') : CanLeave Q' A x :=
  ⟨h.1, h.2.imp fun _ hy => ⟨fiber_mono hQ hy.1, hy.2⟩⟩

/-! ## Probabilities -/

theorem pr_canLeave (μ : Law (∀ i, X i)) (Q : Finset ι) (A : Set (∀ i, X i)) :
    μ.pr (CanLeave Q A) = μ.pr (· ∈ A) - μ.pr (· ∈ stuck Q A) := by
  rw [← μ.pr_and_add_pr_and_not (· ∈ A) (· ∈ stuck Q A), μ.pr_congr fun _ => canLeave_iff,
    μ.pr_congr (F := (· ∈ stuck Q A)) fun x => and_iff_right_of_imp (@stuck_subset _ _ Q A x), add_sub_cancel_left]

/-- Equation (6.1). -/
theorem influence_eq_add (μ : Law (∀ i, X i)) (f : (∀ i, X i) → Bool) (Q : Finset ι) :
    influence μ f Q = μ.pr (CanLeave Q {x | f x = true}) + μ.pr (CanLeave Q {x | f x = false}) := by
  rw [← μ.pr_or_of_disjoint fun x h h' => Bool.noConfusion (h.1.symm.trans h'.1)]
  exact μ.pr_congr fun x => by cases h : f x <;> simp [CanLeave, h]

theorem influence_nonneg (μ : Law (∀ i, X i)) (f : (∀ i, X i) → V) (Q : Finset ι) : 0 ≤ influence μ f Q :=
  μ.pr_nonneg _

/-- A coalition raises the probability of a value by at most its influence. -/
theorem pr_canForce_le (μ : Law (∀ i, X i)) (f : (∀ i, X i) → V) (Q : Finset ι) (b : V) :
    μ.pr (CanForce Q f b) ≤ μ.pr (f · = b) + influence μ f Q :=
  μ.pr_le_add fun x ⟨y, hy, hb⟩ => or_iff_not_imp_left.2 fun hx => ⟨y, hy, fun h => hx (h ▸ hb)⟩

end CoinFlipping
