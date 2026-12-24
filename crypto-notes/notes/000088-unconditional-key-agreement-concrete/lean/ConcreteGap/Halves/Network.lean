import Mathlib
import Shared.Complexity.Definitions.Bits

/-!
# Circuits drawn with forks

A network is the wiring of a circuit, drawn with a fork wherever a value is used again, so that every vertex has degree
at most three. A program puts functions at its gates. Any set of vertices has a *strategy*, which says how it would
respond to whatever values the other vertices might send.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

/-- An acyclic graph of degree at most three, in which everything leads to the output. A vertex with no argument is an
input, one with one argument is a fork, and one with two is a gate. -/
structure Network (X : Type) [Fintype X] where
  args : X → Finset X
  output : X
  time : X → ℕ
  time_injective : Function.Injective time
  time_lt : ∀ v, ∀ u ∈ args v, time u < time v
  card_args : ∀ v, #(args v) ≤ 2
  degree_le : ∀ v, #(args v) + #{w | v ∈ args w} ≤ 3
  exists_reader : ∀ v, v ≠ output → ∃ w, v ∈ args w

namespace Network
variable {X : Type} [Fintype X] (N : Network X)

/-- The inputs. -/
def inputs : Finset X := {v | N.args v = ∅}

/-- The gates. -/
def gates : Finset X := {v | #(N.args v) = 2}

theorem mem_inputs {v : X} : v ∈ N.inputs ↔ N.args v = ∅ := by simp [inputs]

theorem mem_gates {v : X} : v ∈ N.gates ↔ #(N.args v) = 2 := by simp [gates]

/-- Induction in the order of evaluation. -/
theorem induction {p : X → Prop} (step : ∀ v, (∀ u, N.time u < N.time v → p u) → p v) (v : X) : p v :=
  (measure N.time).wf.induction v step

/-- Functions for the gates. A fork copies its argument. -/
structure Program where
  rule : X → (X → F2) → F2
  rule_congr : ∀ v x y, (∀ u ∈ N.args v, x u = y u) → rule v x = rule v y
  rule_fork : ∀ v u x, N.args v = {u} → rule v x = x u

namespace Program
variable {N} (P : N.Program) {U L : Finset X} {x y z : X → F2} {v : X}

/-- The values of the vertices when those in `L` are computed and the others are given by `x`. -/
def eval (L : Finset X) (x : X → F2) (v : X) : F2 :=
  if v ∈ L then P.rule v fun u => if _h : u ∈ N.args v then eval L x u else 0 else x v
termination_by N.time v
decreasing_by exact N.time_lt v u _h

theorem eval_of_mem (h : v ∈ L) : P.eval L x v = P.rule v (P.eval L x) := by
  rw [eval, ite_eq_left h]
  exact P.rule_congr _ _ _ fun u hu => dite_eq_left hu

theorem eval_of_notMem (h : v ∉ L) : P.eval L x v = x v := by rw [eval, ite_eq_right h]

theorem eval_congr (h : ∀ v ∉ L, x v = y v) : P.eval L x = P.eval L y := by
  refine funext (N.induction fun v ih => ?_)
  by_cases hv : v ∈ L
  · rw [P.eval_of_mem hv, P.eval_of_mem hv]
    exact P.rule_congr _ _ _ fun u hu => ih u (N.time_lt v u hu)
  · rw [P.eval_of_notMem hv, P.eval_of_notMem hv, h v hv]

/-- The values of all vertices, when the inputs are given by `x`. -/
def value (x : X → F2) : X → F2 := P.eval N.inputsᶜ x

theorem value_input (h : v ∈ N.inputs) : P.value x v = x v := P.eval_of_notMem (by simpa using h)

theorem value_eq_rule (h : v ∉ N.inputs) : P.value x v = P.rule v (P.value x) := P.eval_of_mem (by simpa using h)

/-- Two inputs give a vertex the same value if they do so for its arguments. -/
theorem value_congr (input : v ∈ N.inputs → x v = y v) (args : ∀ u ∈ N.args v, P.value x u = P.value y u) :
    P.value x v = P.value y v := by
  by_cases hv : v ∈ N.inputs
  · rw [P.value_input hv, P.value_input hv, input hv]
  · rw [P.value_eq_rule hv, P.value_eq_rule hv]
    exact P.rule_congr _ _ _ args

/-- The response of the vertices `L ⊆ U` to the values `z` from outside `U`, when the rest of `U` has its true values for
the input `x`. -/
def respond (U L : Finset X) (x z : X → F2) : X → F2 := P.eval L fun u => if u ∈ U then P.value x u else z u

/-- The strategy depends only on what the rest of `U` knows. -/
theorem respond_congr (h : ∀ v ∈ U, v ∉ L → P.value x v = P.value y v) : P.respond U L x = P.respond U L y := by
  refine funext fun z => P.eval_congr fun v hv => ?_
  split_ifs with hU
  exacts [h v hU hv, rfl]

/-- If the true values have been sent so far, the response is the true value. -/
theorem respond_eq_value (computed : ∀ w ∈ L, w ∉ N.inputs) (hv : v ∈ U)
    (honest : ∀ w ∈ L, ∀ u ∈ N.args w, u ∉ U → N.time u < N.time v → z u = P.value x u) :
    P.respond U L x z v = P.value x v := by
  suffices ∀ w, N.time w ≤ N.time v → w ∈ U ∨ w ∈ L → P.respond U L x z w = P.value x w from this v le_rfl (.inl hv)
  refine N.induction fun w ih early hw => ?_
  by_cases hL : w ∈ L
  · rw [respond, P.eval_of_mem hL, P.value_eq_rule (computed w hL)]
    refine P.rule_congr _ _ _ fun u hu => ?_
    have lt := N.time_lt w u hu
    by_cases inside : u ∈ U ∨ u ∈ L
    · exact ih u lt (by omega) inside
    · rw [not_or] at inside
      rw [P.eval_of_notMem inside.2, ite_eq_right inside.1]
      exact honest w hL u hu inside.1 (by omega)
  · rw [respond, P.eval_of_notMem hL, ite_eq_left (hw.resolve_right hL)]

end Program
end Network
end ConcreteGap
