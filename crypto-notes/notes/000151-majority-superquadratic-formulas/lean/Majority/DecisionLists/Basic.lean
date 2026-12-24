import Majority.Background.FormulaSize
import Majority.Background.Restrictions
import Majority.Background.ListSums

/-!
# Decision lists

A list `l` names the rules of a decision list. The rule `a` has the test `t a` and the output `c a`. To restrict the
decision list we change `t` and keep `l`.
-/

namespace Majority
open Complexity

variable {ι α : Type} {t : α → BoolFn ι} {c : α → Bool}

/-- **Definition 12.1.** The first test that fires decides. If none does, the value is that of the default `f`. -/
def decisionList (t : α → BoolFn ι) (c : α → Bool) : List α → BoolFn ι → BoolFn ι
  | [], f => f
  | a :: l, f => fun x => if t a x then c a else decisionList t c l f x

theorem decisionList_cons (a : α) (l : List α) (f : BoolFn ι) :
    decisionList t c (a :: l) f = gate (c a) (fun x => t a x == c a) (decisionList t c l f) := by
  funext x; cases ht : t a x <;> cases hc : c a <;> simp [decisionList, gate, ht, hc]

theorem decisionList_append (l l' : List α) (f : BoolFn ι) :
    decisionList t c (l ++ l') f = decisionList t c l (decisionList t c l' f) := by
  induction l <;> simp [decisionList, *]

theorem decisionList_restrict (l : List α) (f : BoolFn ι) (ρ : Restriction ι) :
    decisionList t c l f ↾ ρ = decisionList (fun a => t a ↾ ρ) c l (f ↾ ρ) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [decisionList_cons, decisionList_cons, restrict_gate, ih]; rfl

/-- With a constant default, the value depends only on the position of the first test that fires. -/
theorem decisionList_eq_findIdx (l : List α) (b : Bool) :
    decisionList t c l (fun _ => b) = fun x => l[l.findIdx (t · x)]?.elim b c := by
  funext x
  induction l with
  | nil => rfl
  | cons a l ih => cases h : t a x <;> simp [decisionList, List.findIdx_cons, h, ih]

/-- D(f) = D(0) ∨ (D(1) ∧ f). -/
theorem decisionList_eq (l : List α) (f : BoolFn ι) : decisionList t c l f =
    fun x => decisionList t c l (fun _ => false) x || decisionList t c l (fun _ => true) x && f x := by
  funext x
  induction l with
  | nil => rfl
  | cons a l ih => simp only [decisionList, ih]; cases t a x <;> cases c a <;> simp

variable {μ : BoolFn ι → ℝ}

theorem IsMeasure.decisionList_le_sum (hμ : IsMeasure μ) (l : List α) (f : BoolFn ι) :
    μ (decisionList t c l f) ≤ μ f + ∑ₗ a ∈ l, μ (t a) := by
  induction l with
  | nil => simp [decisionList]
  | cons a l ih =>
    rw [decisionList_cons, List.map_cons, List.sum_cons]
    refine (hμ.gate_le _ _ _).trans ?_
    rw [hμ.beq]
    linarith

theorem IsMeasure.decisionList_le (hμ : IsMeasure μ) (l : List α) (f : BoolFn ι) :
    μ (decisionList t c l f) ≤ μ f + (μ (decisionList t c l fun _ => false) + μ (decisionList t c l fun _ => true)) := by
  rw [decisionList_eq l f]
  refine (hμ.or_le _ _).trans ?_
  linarith [hμ.and_le (decisionList t c l fun _ => true) f]

open Classical in
/-- The number of tests that are not constant and are the first to fire at some point of `A`. -/
noncomputable def liveOn (t : α → BoolFn ι) : List α → ((ι → Bool) → Prop) → ℕ
  | [], _ => 0
  | a :: l, A => (if ¬IsConstant (t a) ∧ ∃ x, A x ∧ t a x = true then 1 else 0) + liveOn t l fun x => A x ∧ t a x = false

/-- The number of live tests: those that are not constant and are the first to fire at some point. The others do not
matter to the decision list. -/
noncomputable def live (t : α → BoolFn ι) (l : List α) : ℕ := liveOn t l fun _ => True

theorem liveOn_mono (l : List α) {A B : (ι → Bool) → Prop} (h : ∀ x, A x → B x) : liveOn t l A ≤ liveOn t l B := by
  induction l generalizing A B with
  | nil => exact le_rfl
  | cons a l ih =>
    refine Nat.add_le_add ?_ (ih fun x hx => ⟨h x hx.1, hx.2⟩)
    split_ifs <;> grind

end Majority
