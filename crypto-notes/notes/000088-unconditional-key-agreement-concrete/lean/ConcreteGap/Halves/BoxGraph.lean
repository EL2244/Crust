import Mathlib

/-!
# A circuit as a graph of boxes

The vertices of a circuit will be gathered into small boxes, each of which is a tree with at most three wires to other
boxes, its *links*. Nearly all boxes have exactly three, so there are about `2 (S - q)` of them for `S` gates and `q` inputs.
This graph plays the part of the paper's kernel, and a box is a vertex of the kernel with everything that is assigned to it.
Here we need only the numbers of gates and inputs in each box.
-/

noncomputable section
namespace ConcreteGap
open Finset Classical

/-- Boxes `V`, each evaluated at its own time, and directed links between them. -/
structure BoxGraph (V E : Type) where
  time : V → ℕ
  links : Finset E
  (tail head : E → V)
  (gates inputs : V → ℕ)

/-- The possible numbers of incoming links, outgoing links, gates and inputs of a box. It is empty, or it is a tree; then
each gate turns two values into one. -/
def IsBox (i o g a : ℕ) : Prop := (i = 0 ∧ o = 0 ∧ g = 0 ∧ a = 0) ∨ (i ≤ 2 ∧ i + o ≤ 3 ∧ g + 1 = a + i ∧ a ≤ 20)

namespace BoxGraph
variable {V E : Type} (G : BoxGraph V E)

/-- The number of links into a box. -/
def inDegree (v : V) : ℕ := #{e ∈ G.links | G.head e = v}

/-- The number of links out of a box. -/
def outDegree (v : V) : ℕ := #{e ∈ G.links | G.tail e = v}

/-- The links lead forward in time, and every box has a possible shape. -/
structure Valid : Prop where
  time_injective : Function.Injective G.time
  forward : ∀ e ∈ G.links, G.time (G.tail e) ≤ G.time (G.head e)
  isBox : ∀ v, IsBox (G.inDegree v) (G.outDegree v) (G.gates v) (G.inputs v)

/-- A box passes on at most this many bits about its inputs. -/
def capacity (v : V) : ℕ := if G.inDegree v = 2 then 2 else 4

/-- The rest is forgotten. -/
def redundancy (v : V) : ℕ := G.inputs v - G.capacity v

/-- The number of links that a nonempty box lacks. -/
def defect (v : V) : ℕ := 3 * (G.inputs v + G.inDegree v - G.gates v) - (G.inDegree v + G.outDegree v)

/-- The number of links into `v`, if `v` lies in `s`. -/
def inTo (s : Set V) (v : V) : ℕ := if v ∈ s then G.inDegree v else 0

/-- The number of links from `v` into `s`. -/
def outTo (s : Set V) (v : V) : ℕ := #{e ∈ G.links | G.tail e = v ∧ G.head e ∈ s}

/-- The boxes from the time `τ` on are late, and so are the links into them. -/
def late (τ : ℕ) : Set V := {v | τ ≤ G.time v}

/-- The late links out of `v`, minus those into it. -/
def flow (τ : ℕ) (v : V) : ℝ := G.outTo (G.late τ) v - G.inTo (G.late τ) v

/-- A bound on the number of late half-edges at `v` that will get another color than the box. We call these *misfits*. -/
def maxMisfits (τ : ℕ) (v : V) : ℕ :=
  min (G.inTo (G.late τ) v + G.outTo (G.late τ) v) (if G.inDegree v = 2 then 1 else 2)

theorem outTo_le (s : Set V) (v : V) : G.outTo s v ≤ G.outDegree v := card_le_card fun e => by grind

theorem inTo_late (τ : ℕ) (v : V) : G.inTo (G.late τ) v = if τ ≤ G.time v then G.inDegree v else 0 := by
  by_cases h : τ ≤ G.time v <;> simp [inTo, late, h]

variable {G} in
theorem Valid.outTo_late (valid : G.Valid) {τ : ℕ} {v : V} (h : τ ≤ G.time v) :
    G.outTo (G.late τ) v = G.outDegree v :=
  congrArg card <| filter_congr fun e he => and_iff_left_of_imp fun tail => h.trans (tail ▸ valid.forward e he)

variable [Fintype V]

/-- The sum of `f` over the boxes from the time `τ` on. -/
def after (f : V → ℕ) (τ : ℕ) : ℝ := ∑ v, if τ ≤ G.time v then (f v : ℝ) else 0

theorem after_zero (f : V → ℕ) : G.after f 0 = ∑ v, (f v : ℝ) := by simp [after]

theorem after_nonneg (f : V → ℕ) (τ : ℕ) : 0 ≤ G.after f τ := sum_nonneg fun v _ => by split_ifs <;> simp

theorem after_antitone (f : V → ℕ) : Antitone (G.after f) := fun σ τ h =>
  sum_le_sum fun v _ => by split_ifs <;> first | omega | simp

/-- Summing the flow against a potential gives the fall of the potential along the late links. -/
theorem sum_flow_mul (τ : ℕ) (f : V → ℝ) :
    ∑ v, G.flow τ v * f v = ∑ e ∈ G.links, if τ ≤ G.time (G.head e) then f (G.tail e) - f (G.head e) else 0 := by
  have (v : V) : G.flow τ v * f v = ∑ e ∈ G.links, if τ ≤ G.time (G.head e) then
      (if G.tail e = v then f v else 0) - (if G.head e = v then f v else 0) else 0 := by
    have into : G.inTo (G.late τ) v = #{e ∈ G.links | G.head e = v ∧ τ ≤ G.time v} := by
      by_cases h : τ ≤ G.time v <;> simp [inTo_late, inDegree, h]
    rw [flow, into, outTo, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    simp only [late, Set.mem_ofPred_eq]
    grind
  simp only [this]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

variable {G} (valid : G.Valid)
include valid

omit [Fintype V] in
theorem Valid.defect_eq (v : V) :
    (G.defect v : ℝ) = 3 * (G.inputs v - G.gates v) + 2 * G.inDegree v - G.outDegree v := by
  have : G.defect v + 3 * G.gates v + G.outDegree v = 3 * G.inputs v + 2 * G.inDegree v := by
    have := valid.isBox v
    unfold IsBox defect at *
    omega
  have := congrArg (Nat.cast (R := ℝ)) this
  push_cast at this
  linarith

omit [Fintype V] in
theorem Valid.flow_zero (v : V) : G.flow 0 v = G.outDegree v - G.inDegree v := by
  rw [flow, valid.outTo_late (Nat.zero_le _), inTo_late, ite_eq_left (Nat.zero_le _)]

/-- There are `3 (S - q)` links, and one more for each that a box lacks. -/
theorem Valid.links_eq :
    G.after G.inDegree 0 = 3 * (G.after G.gates 0 - G.after G.inputs 0) + G.after G.defect 0 := by
  have balanced := G.sum_flow_mul 0 fun _ => 1
  simp only [valid.flow_zero, mul_one, sub_self, ite_self, sum_const_zero, sum_sub_distrib] at balanced
  simp only [after_zero, valid.defect_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

/-- A box with one more gate than inputs has two incoming links. -/
theorem Valid.after_gates_le (τ : ℕ) : G.after G.gates τ ≤ G.after G.inDegree τ / 2 + G.after G.inputs τ := by
  simp only [after, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have : (2 * G.gates v : ℝ) ≤ G.inDegree v + 2 * G.inputs v := by
    have := valid.isBox v
    unfold IsBox at this
    exact_mod_cast (by omega : 2 * G.gates v ≤ G.inDegree v + 2 * G.inputs v)
  split_ifs <;> linarith

/-- Only one box is evaluated at a time. -/
theorem Valid.after_le_succ {f : V → ℕ} {b : ℕ} (hf : ∀ v, f v ≤ b) (τ : ℕ) : G.after f τ ≤ G.after f (τ + 1) + b := by
  have one : #{v | G.time v = τ} ≤ 1 := card_le_one.2 fun u hu v hv => valid.time_injective (by grind)
  calc G.after f τ ≤ G.after f (τ + 1) + #{v | G.time v = τ} * b := by
        rw [natCast_card_filter, sum_mul, after, after, ← sum_add_distrib]
        refine sum_le_sum fun v _ => ?_
        have : (f v : ℝ) ≤ b := Nat.cast_le.2 (hf v)
        split_ifs <;> first | omega | linarith
    _ ≤ _ := by linarith [mul_le_of_le_one_left (Nat.cast_nonneg b) (Nat.cast_le_one.2 one : (_ : ℝ) ≤ 1)]

end BoxGraph
end ConcreteGap
