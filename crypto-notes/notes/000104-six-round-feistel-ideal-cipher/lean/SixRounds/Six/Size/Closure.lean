import SixRounds.Six.Size.Construction

/-!
# No rule applies to the closure

Think of the output at each point outside `B` as a variable. If no relation among the inputs and outputs holds by accident, then a
relation that holds between words also holds between their variables. Comparing variables shows that any three points in a row lie
on a selected chain, and that the rule (Meet) has nothing to add.
-/

noncomputable section
namespace SixRounds.Six.Size
open Cryptography Complexity

variable {K W : Type}

open Classical in
/-- The variables in the output at `u`: none if `u` is in `B`, and otherwise one of its own. -/
def outVars (B : Set (Point K W)) (u : Point K W) : Point K W → F2 := fun r => if u ∉ B ∧ u = r then 1 else 0

section
variable {B : Set (Point K W)} {u v w : Point K W}

theorem outVars_eq_zero : outVars B u = 0 ↔ u ∈ B :=
  ⟨fun h => by simpa [outVars] using congrFun h u, fun h => funext fun r => by simp [outVars, h]⟩

theorem eq_of_outVars (hu : u ∉ B) (h : outVars B u u = outVars B v u) : v = u := by
  by_contra ne
  simp [outVars, hu, ne] at h

theorem eq_of_outVars_add (hu : u ∉ B) (hv : v ∉ B) (h : outVars B u = outVars B v + outVars B w) : v = u := by
  by_contra ne
  obtain rfl : w = u := eq_of_outVars hu (by simpa [outVars, ne] using congrFun h u)
  simpa [outVars, hv, Ne.symm ne] using congrFun h v

end

variable [AddCommGroup W]

/-- Nothing in the closure happens by accident. The input of the point `u` involves the variables `vars u`. -/
structure Generic (F : Point K W → W) (B : Set (Point K W)) (vars : Point K W → Point K W → F2) : Prop where
  known {u} : u ∈ B → vars u = 0
  determined {d k x} : Y₃ F B d k x → vars (pt d k 3 x) = 0
  step {u v w} : u ∈ closure F B → v ∈ closure F B → w ∈ closure F B → w.input = u.input + F v → vars w = vars u + outVars B v
  meet {u v u' v'} : u ∈ closure F B → v ∈ closure F B → u' ∈ closure F B → v' ∈ closure F B →
    u.input + F v = u'.input + F v' → vars u + outVars B v = vars u' + outVars B v'

namespace Generic
variable {F : Point K W → W} {B : Set (Point K W)} {vars : Point K W → Point K W → F2} (g : Generic F B vars)
  {d : Bool} {k : K} {x x₁ x₂ x₃ x₄ x₅ b₂ : W}
include g

/-! ## The variables in the inputs (Lemma 15.3) -/

theorem vars_X₃ (h : pt d k 3 x ∈ B ∨ Y₃ F B d k x) : vars (pt d k 3 x) = 0 := h.elim g.known g.determined

theorem vars_X₅ (h : X₅ F B d k x) : vars (pt d k 5 x) = 0 := by
  have mem : pt (!d) k 2 x ∈ closure F B := mem₂.2 (.inl (by simpa))
  obtain h | ⟨b₃, b₄, ⟨h₃, h₄, -⟩, eq⟩ := h
  · exact g.known h
  rw [← pt_not_two, g.step (subset_closure h₃) (subset_closure h₄) mem eq, g.known h₃, outVars_eq_zero.2 h₄, add_zero]

theorem vars_class₂ (h : Class₂ F B d k x b₂) : vars (pt d k 4 (b₂ + F (pt d k 3 x))) = outVars B (pt d k 3 x) := by
  have mem : pt (!d) k 3 (b₂ + F (pt d k 3 x)) ∈ closure F B := mem₃.2 (.inr ⟨x, b₂, by simpa⟩)
  rw [← pt_not_three, g.step (subset_closure h.2.1) (mem₃.2 (.inl (.inr h.1))) mem rfl, g.known h.2.1, zero_add]

/-- An input of round 4 is determined by `B`, or it comes from a chain of class 2 and involves that chain's round 3. -/
theorem round₄ (h : pt d k 4 x₄ ∈ closure F B) :
    (pt d k 4 x₄ ∈ B ∨ Y₃ F B (!d) k x₄) ∧ vars (pt d k 4 x₄) = 0 ∨
      ∃ x b₂, Class₂ F B d k x b₂ ∧ x₄ = b₂ + F (pt d k 3 x) ∧ vars (pt d k 4 x₄) = outVars B (pt d k 3 x) := by
  rw [← pt_not_three, mem₃] at h
  obtain h | ⟨x, b₂, h⟩ := h
  · exact .inl (by simpa using And.intro h (g.vars_X₃ h))
  · rw [Bool.not_not, pt_not_four] at h
    exact .inr ⟨x, b₂, h.1, h.2, h.2 ▸ g.vars_class₂ h.1⟩

/-- On a chain of class 1, 2' or 3', the input of round 2 involves the variable of round 3. -/
theorem opens (h : Opens F B d k x₃ x₄) : pt d k 3 x₃ ∉ B ∧
    vars (pt d k 2 (x₄ + F (pt d k 3 x₃))) = outVars B (pt d k 3 x₃) ∧ (vars (pt d k 3 x₃) = 0 → Class₁ F B d k x₃ x₄) := by
  have sel : Selected F B d k x₃ x₄ := .inr (.inl h)
  have class₁ (zero : vars (pt d k 3 x₃) = 0) : Class₁ F B d k x₃ x₄ := by
    refine h.resolve_right fun ⟨y, b₅, h₂, eq, _⟩ => h₂.1.1 (outVars_eq_zero.1 ?_)
    rwa [← g.vars_class₂ h₂, ← eq, pt_not_four]
  have four : vars (pt d k 4 x₄) = 0 := by
    obtain h | ⟨y, b₅, h₂, -, rfl | ⟨_, h₃⟩⟩ := h
    exacts [g.known h.2.1, by simpa using g.determined h₂.1, by simpa using g.known h₃.2.2.1]
  refine ⟨fun mem => (class₁ (g.known mem)).1.1 mem, ?_, class₁⟩
  rw [g.step sel.mem₄ sel.mem₃ (mem₂.2 (.inr ⟨x₃, x₄, h, rfl⟩)) rfl, four, zero_add]

/-- An input of round 3 involves no variable of round 2. -/
theorem three_two (h : pt d k 3 x ∈ closure F B) (z : W) : vars (pt d k 3 x) (pt d k 2 z) = 0 := by
  rw [← pt_not_four] at h ⊢
  obtain ⟨-, eq⟩ | ⟨_, _, -, -, eq⟩ := g.round₄ h <;> rw [eq] <;> simp [outVars]

/-- Nor does an input of round 5. -/
theorem five_two (h : pt d k 5 x ∈ closure F B) (z : W) : vars (pt d k 5 x) (pt d k 2 z) = 0 := by
  rw [← pt_not_two, mem₂] at h
  obtain h | ⟨_, _, h, rfl⟩ := h
  · rw [Bool.not_not] at h; rw [g.vars_X₅ h]; rfl
  · rw [← pt_not_two, (g.opens h).2.1]; simp [outVars]

/-! ## Three points in a row -/

variable [Module F2 W]

/-- Three points in a row, in the rounds 2, 3 and 4, lie on a selected chain. -/
theorem selected₂₃₄ (h₂ : pt d k 2 (x₄ + F (pt d k 3 x₃)) ∈ closure F B) (h₃ : pt d k 3 x₃ ∈ closure F B)
    (h₄ : pt d k 4 x₄ ∈ closure F B) : Selected F B d k x₃ x₄ := by
  have rel := g.step h₄ h₃ h₂ rfl
  have class₂₃ (h : Class₂₃ F B d k x₃ x₄) : Selected F B d k x₃ x₄ := .inr (.inr (.inr (by simpa)))
  obtain two | ⟨y₃, y₄, opens, eq⟩ := mem₂.1 h₂ <;> obtain ⟨four, v₄⟩ | ⟨x, b₂, class₂, rfl, v₄⟩ := g.round₄ h₄ <;> rw [v₄] at rel
  · -- Class 0 or 1'.
    rw [← pt_not_five, g.vars_X₅ two, zero_add, eq_comm, outVars_eq_zero] at rel
    rw [← pt_not_four] at two rel
    exact .of_mirror (four.imp (fun h => two.class₀ (by simpa) rel) fun h => .inl (.inl ⟨h, rel, two⟩))
  · -- Class 2.
    rw [← pt_not_five, g.vars_X₅ two, eq_comm, xor_eq_zero] at rel
    exact class₂₃ ⟨x, b₂, class₂, rfl, .inl (by simpa using eq_of_outVars class₂.1.1 (congrFun rel _))⟩
  · -- The chain that brought the input of round 2.
    obtain ⟨new, v₂, -⟩ := g.opens opens
    rw [eq, v₂, zero_add] at rel
    obtain rfl : x₃ = y₃ := by simpa using eq_of_outVars new (congrFun rel _)
    exact .inr (.inl (add_right_cancel eq ▸ opens))
  · -- Class 3.
    obtain ⟨new, v₂, class₁⟩ := g.opens opens
    rw [eq, v₂] at rel
    obtain rfl : x = y₃ := by simpa using eq_of_outVars_add new class₂.1.1 rel
    exact class₂₃ ⟨x, b₂, class₂, rfl, .inr ⟨y₄, class₁ (g.determined class₂.1), class₂,
      outVars_eq_zero.1 (add_eq_left.1 rel.symm), by xor [eq]⟩⟩

/-- If two points of the rounds 1 and 2 lead to a word with no variable of round 2, then they lie on a selected chain, or `B`
determines them both. -/
theorem first_two (h₁ : pt d k 1 x₁ ∈ closure F B)
    (cancel : ∀ z, (vars (pt d k 1 x₁) + outVars B (pt d k 2 x₂)) (pt d k 2 z) = 0) :
    (∃ x₄, Selected F B d k (x₁ + F (pt d k 2 x₂)) x₄ ∧ x₂ = x₄ + F (pt d k 3 (x₁ + F (pt d k 2 x₂)))) ∨
      X₁ F B d k x₁ ∧ pt d k 2 x₂ ∈ B ∧ vars (pt d k 1 x₁) = 0 := by
  have known (zero : vars (pt d k 1 x₁) = 0) : pt d k 2 x₂ ∈ B ∧ vars (pt d k 1 x₁) = 0 :=
    ⟨by simpa [zero, outVars] using cancel x₂, zero⟩
  obtain h | ⟨x₃, x₄, sel, eq⟩ := mem₁.1 h₁
  · exact .inr ⟨.inl h, known (g.known h)⟩
  have v₁ := g.step sel.mem₃ sel.mem₂ h₁ eq
  by_cases old : pt d k 2 (x₄ + F (pt d k 3 x₃)) ∈ B
  · rw [outVars_eq_zero.2 old, add_zero] at v₁
    have rel := g.step sel.mem₄ sel.mem₃ sel.mem₂ rfl
    rw [g.known old, eq_comm, xor_eq_zero] at rel
    obtain ⟨four, v₄⟩ | ⟨x, b₂, class₂, rfl, v₄⟩ := g.round₄ sel.mem₄ <;> rw [v₄] at rel
    · have three := outVars_eq_zero.1 rel.symm
      exact .inr ⟨.inr ⟨_, x₃, old, three, by simpa using four, eq⟩, known (v₁.trans (g.known three))⟩
    · obtain rfl : x₃ = x := by simpa using eq_of_outVars class₂.1.1 (congrFun rel _)
      exact .inr ⟨by simpa [eq] using class₂.2.2, known (v₁.trans (g.determined class₂.1))⟩
  · have := cancel (x₄ + F (pt d k 3 x₃))
    rw [v₁, Pi.add_apply, Pi.add_apply, g.three_two sel.mem₃, zero_add, xor_eq_zero] at this
    obtain rfl : x₂ = x₄ + F (pt d k 3 x₃) := by simpa using eq_of_outVars old this
    exact .inl ⟨x₄, by simpa [eq]⟩

/-- Three points in a row, in the rounds 1, 2 and 3, are followed by a fourth. -/
theorem fourth (h₁ : pt d k 1 (x₃ + F (pt d k 2 x₂)) ∈ closure F B) (h₂ : pt d k 2 x₂ ∈ closure F B)
    (h₃ : pt d k 3 x₃ ∈ closure F B) : pt d k 4 (x₂ + F (pt d k 3 x₃)) ∈ closure F B := by
  have rel := g.step h₁ h₂ h₃ (add_add_cancel_right ..).symm
  obtain ⟨x₄, sel, eq⟩ | ⟨one, two, v₁⟩ := g.first_two h₁ (x₂ := x₂) (rel ▸ g.three_two h₃)
  · rw [add_add_cancel_right] at eq
    simpa [eq] using sel.mem₄
  rw [v₁, outVars_eq_zero.2 two, add_zero] at rel
  rw [← pt_not_three, mem₃]
  obtain (h | h) | ⟨y, b₅, h, rfl⟩ := mem₃.1 h₃
  · exact .inl (by simpa using one.fourth two h)
  · exact .inr ⟨x₃, x₂, by simpa using ⟨h, two, one⟩⟩
  · exact absurd (outVars_eq_zero.1 ((g.vars_class₂ h).symm.trans (by simpa using rel))) h.1.1

/-- The rule (Meet) has nothing to add. -/
theorem third (h₁ : pt d k 1 (x + F (pt d k 2 x₂)) ∈ closure F B) (h₂ : pt d k 2 x₂ ∈ closure F B)
    (h₄ : pt d k 4 x₄ ∈ closure F B) (h₅ : pt d k 5 (x + F (pt d k 4 x₄)) ∈ closure F B) : pt d k 3 x ∈ closure F B := by
  have rel := g.meet h₁ h₂ h₅ h₄ ((add_add_cancel_right ..).trans (add_add_cancel_right ..).symm)
  obtain ⟨_, sel, -⟩ | ⟨one, two, v₁⟩ := g.first_two h₁ (x₂ := x₂) fun z => by rw [rel]; simp [g.five_two h₅, outVars]
  · simpa using sel.mem₃
  rw [v₁, outVars_eq_zero.2 two, add_zero, eq_comm, xor_eq_zero] at rel
  rw [← pt_not_two, mem₂] at h₅
  obtain five | ⟨y₄, y₃, opens, eq⟩ := h₅
  · rw [Bool.not_not] at five
    rw [g.vars_X₅ five, eq_comm, outVars_eq_zero] at rel
    exact mem₃.2 (.inl (or_iff_not_imp_left.2 fun new => ⟨new, .inl ⟨x₂, x₄, one.joins new two, five.joins new rel⟩⟩))
  · obtain ⟨new, v₅, -⟩ := g.opens opens
    rw [← pt_not_two, eq, v₅] at rel
    obtain rfl : x₄ = y₄ := by simpa using eq_of_outVars new (congrFun rel _)
    obtain rfl : x = y₃ := by simpa using eq
    exact Selected.mem₃ (.inr (.inr opens))

/-- **No rule applies to the closure** (Lemma 15.4). -/
theorem closed : Closed F (closure F B) := by
  have point (c : Side K W) (j) : c.point F j = pt c.forward c.key j (c.word F j) := rfl
  have back (c : Side K W) (j) :
      c.point F j = pt c.forward c.key j (c.word F (j + 2) + F (pt c.forward c.key (j + 1) (c.word F (j + 1)))) := by
    rw [c.word_step, ← point, add_add_cancel_right, point]
  refine ⟨fun c j hj h h' h'' => ?_, fun c c' same h₁ h₂ h₄ h₅ => ?_⟩
  · interval_cases j
    · exact g.fourth (back c 1 ▸ h) h' h''
    · have := (g.selected₂₃₄ (back c 2 ▸ h) h' h'').mirror.mem₂
      rwa [pt_not_two, pt_not_three] at this
    · have := (g.selected₂₃₄ (d := !c.forward) (k := c.key) (x₃ := c.word F 4) (x₄ := c.word F 3)
        (by rwa [pt_not_two, pt_not_three]) (by rwa [pt_not_three]) (by rwa [pt_not_four])).mem₁
      rwa [pt_not_one, pt_not_two, pt_not_three] at this
  · rw [point, c'.word_step F 3, point] at h₅
    rw [point] at h₄
    rw [← Side.forward_eq same, ← Side.key_eq same] at h₄ h₅
    exact g.third (back c 1 ▸ h₁) h₂ h₄ (Side.word_eq same ▸ h₅)

end Generic

end SixRounds.Six.Size
