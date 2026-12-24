import FiveNGates.Gates.Fresh
import FiveNGates.Moves.Statement

/-!
# How many vertices of each kind the kernel has (Section 9.5, Step 2)

The counts are in terms of the size `S`, the number `I` of inner gates, and the numbers of wires that enter AND gates
from elsewhere and from other AND gates.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {n : ℕ} {D : Drawing n}

namespace Circuit

variable (C : Circuit D)

def kind : D.Vertex → Kind
  | .gate g => if IsAffine (C.op g) then .xor else .other
  | .fork _ => .fork
  | _ => .other

theorem kind_eq_other {v : D.Vertex} : C.kind v = .other ↔ C.IsAnd v ∨ v.IsLeaf := by cases v <;> simp [kind]

/-- The number of AND gates. -/
def andCount : ℝ := ∑ v, ind (C.IsAnd v)

theorem externalCount_add_childCount : C.externalCount + C.childCount = 2 * C.andCount := calc
  _ = ∑ w, ind (C.IsAnd (D.head w)) := by
    rw [externalCount, childCount, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by simp only [ind_and, ind_not]; ring
  _ = _ := by
    rw [D.sum_head fun v => ind (C.IsAnd v), andCount, mul_sum]
    exact sum_congr rfl fun v _ => by cases v <;> simp [Vertex.indegree]

theorem childCount_le : C.childCount ≤ C.andCount := calc
  _ ≤ ∑ w, ind (C.IsAnd (D.tail w)) := sum_le_sum fun w _ => ind_mono And.right
  _ = _ := (D.sum_tail fun v => ind (C.IsAnd v)).trans (sum_congr rfl fun v _ => by cases v <;> simp [Vertex.outdegree])

end Circuit

namespace Snipping

variable (K : Snipping D) {C : Circuit D}

/-- The number `I` of inner gates. -/
def innerGates : ℝ := ∑ x ∈ K.inputs, ind (D.head (.input x)).IsGate

/-- The edges enter the vertices as the wires do, except that an inner fork turns one wire around. -/
theorem sum_edge_flow (φ : K.Vertex → ℝ) : ∑ e : K.Edge, (φ (K.home (D.head e)) - φ (K.home (D.tail e))) =
    ∑ z : K.Vertex, (z.1.indegree - z.1.outdegree) * φ z -
      2 * ∑ x ∈ K.inputs, (1 - ind (D.head (.input x)).IsGate) * φ (K.home (.input x)) := by
  rw [sum_sub_distrib, K.sum_edge_tail (φ <| K.home ·), K.sum_edge_head (φ <| K.home ·), add_sub_add_comm,
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, sub_eq_add_neg (∑ _, _), ← sum_neg_distrib]
  exact congrArg₂ _ (sum_congr rfl fun z _ => by rw [home_val, sub_mul])
    (sum_congr rfl fun x hx => by rw [K.home_inner hx, home_val]; ring)

/-- Each inner gate is entered by one edge. -/
theorem sum_edge_into_inner (φ : K.Vertex → ℝ) : ∑ e : K.Edge, ind (K.IsInner (D.head e)) * φ (K.home (D.head e)) =
    ∑ x ∈ K.inputs, ind (D.head (.input x)).IsGate * φ (K.home (.input x)) := by
  rw [K.sum_edge_head fun v => ind (K.IsInner v) * φ (K.home v), sum_eq_zero fun z _ => by simp, zero_add]
  exact sum_congr rfl fun x hx => by simp [K.isInner_head hx, K.home_inner hx]

theorem sum_sign : ∑ z : K.Vertex, (z.1.indegree - z.1.outdegree) = 2 * (#K.inputs - K.innerGates) := by
  have := K.sum_edge_flow fun _ => 1
  simp only [sub_self, sum_const_zero, mul_one] at this
  rw [sum_sub_distrib (s := K.inputs), sum_const, nsmul_one, ← innerGates] at this
  linarith

theorem sum_fork : ∑ z : K.Vertex, ind (C.kind z = .fork) = Fintype.card D.Fork - (#K.inputs - K.innerGates) := by
  have eq (v : D.Vertex) : C.kind v = .fork ↔ v.IsFork := by cases v <;> simp [Circuit.kind, ite_eq_iff]
  have := K.sum_vertex fun v => ind v.IsFork
  rw [D.sum_vertex, sum_congr (s₁ := K.inputs) (g := fun x => 1 - ind (D.head (.input x)).IsGate) rfl fun x hx => by
    obtain ⟨_, h⟩ | ⟨_, h⟩ := K.gate_or_fork hx <;> simp [h], sum_sub_distrib, ← innerGates] at this
  simp only [eq]
  generalize ∑ z : K.Vertex, ind z.1.IsFork = forks at this ⊢
  simp only [Vertex.IsFork, ind_true, ind_false, sum_const, card_univ, nsmul_eq_mul] at this
  linarith

variable {K}

theorem IsModified.inKernel (modified : K.IsModified C) {v : D.Vertex} (and : C.IsAnd v) : K.InKernel v :=
  fun x hx => ⟨by rintro rfl; exact and, fun eq => modified.not_isAnd ⟨x, hx, eq⟩ and⟩

theorem IsModified.kind_home (modified : K.IsModified C) {v : D.Vertex} (and : C.IsAnd v) :
    C.kind (K.home v) = .other := by
  rw [K.home_val ⟨v, modified.inKernel and⟩]
  exact C.kind_eq_other.2 (.inl and)

theorem IsModified.sum_and (modified : K.IsModified C) : ∑ z : K.Vertex, ind (C.IsAnd z) = C.andCount := by
  rw [Circuit.andCount, K.sum_vertex, sum_eq_zero (s := K.inputs) fun x hx => ?_, add_zero]
  rw [ind_of_not (modified.not_isAnd (K.isInner_head hx)), ind_of_not (p := C.IsAnd (.input x)) id, add_zero]

theorem IsModified.sum_xor (modified : K.IsModified C) :
    ∑ z : K.Vertex, ind (C.kind z = .xor) = D.size - K.innerGates - C.andCount := by
  have eq (v : D.Vertex) : ind (C.kind v = .xor) = ind v.IsGate - ind (C.IsAnd v) := by
    cases v <;> simp [Circuit.kind, ind_not]
  have gates : ∑ v : D.Vertex, ind v.IsGate = D.size := by simp [D.sum_vertex, Drawing.size]
  rw [K.sum_vertex, sum_add_distrib, ← innerGates, sum_eq_zero (s := K.inputs) fun _ _ => by simp] at gates
  simp only [eq, sum_sub_distrib, modified.sum_and]
  linarith

/-- The bound on `|∂O|`: a wire between two AND gates uses up two of their ends. -/
theorem IsModified.sum_boundary_le (modified : K.IsModified C) :
    ∑ e, ind (C.kind (K.kernel.tail e) = .other ↔ C.kind (K.kernel.head e) ≠ .other) ≤
      3 * C.andCount + Fintype.card K.Leaf - 2 * C.childCount := by
  have ends := K.sum_edge_ends fun z => ind (C.kind z = .other)
  have degree (v : D.Vertex) :
      (3 - 2 * ind v.IsLeaf) * ind (C.kind v = .other) = 3 * ind (C.IsAnd v) + ind v.IsLeaf * 1 := by
    cases v <;> norm_num [C.kind_eq_other]
  simp only [degree] at ends
  rw [sum_add_distrib (s := (univ : Finset K.Vertex)), ← mul_sum, modified.sum_and, ← K.sum_leaf, sum_const, card_univ,
    nsmul_one] at ends
  rw [← ends, Circuit.childCount, K.sum_wire, sum_eq_zero (s := K.inputs) fun x hx => by
    simp [K.tail_exit hx, modified.not_isAnd (K.isInner_head hx), -Circuit.IsAnd], add_zero, mul_sum, ← sum_sub_distrib,
    Fintype.sum_sum_type, sum_eq_zero (s := (univ : Finset K.Leaf)) fun z _ => by simp, add_zero]
  refine sum_le_sum fun e _ => ?_
  have count {p q r : Prop} (h : r → p ∧ q) : ind (p ↔ ¬q) ≤ ind p + ind q - 2 * ind r := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all <;> norm_num
  exact count fun both => ⟨modified.kind_home both.2, modified.kind_home both.1⟩

end Snipping

end FiveNGates
