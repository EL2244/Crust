import CollisionMemory.Attained.Catalyst
import Shared.LinearAlgebra.Logb

/-!
# Learning graphs, with the space counted

An edge of one of Belovs's learning graphs adds one position to a table of known values. On an input with the answer yes, a
unit of flow runs from the empty table to tables that prove it. Compare that input with one whose answer is no: all of the
flow must cross from the tables on which the two agree to those on which they differ. That is the only property of the flow
that we need. It makes the inner product of the two witnesses 1, and the witnesses live in the space of one table.
-/

noncomputable section
namespace CollisionMemory
open Finset

/-- A learning graph, given by its edges. -/
structure LearningGraph (X Edge : Type) where
  /-- The positions whose values are known at the start of the edge. -/
  table : Edge → Finset X
  /-- The position that the edge queries. -/
  next : Edge → X
  weight : Edge → ℝ
  weight_pos : ∀ e, 0 < weight e

namespace LearningGraph

open Classical in
/-- The indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem ind_true : ind True = 1 := ite_eq_left trivial

@[simp] theorem ind_false : ind False = 0 := ite_eq_right id

theorem ite_eq_ind (P : Prop) {_ : Decidable P} : (if P then 1 else 0 : ℝ) = ind P := by by_cases h : P <;> simp [h]

/-- Unless all entries of a table agree, exactly one is the first to differ. -/
theorem sum_first {ι : Type} [LinearOrder ι] (T : Finset ι) (agree : ι → Prop) :
    ∑ t ∈ T, ind ((∀ i ∈ T, i < t → agree i) ∧ ¬agree t) = 1 - ind (∀ i ∈ T, agree i) := by
  classical
  have flip (i : ι) : 1 - (if ¬agree i then 1 else 0) = (if agree i then 1 else 0 : ℝ) := by split_ifs <;> simp
  have expand := prod_one_sub_ordered T fun i => if ¬agree i then (1 : ℝ) else 0
  simp only [flip, prod_boole, mul_boole, ← ite_and, mem_filter, and_imp] at expand
  simp only [ite_eq_ind] at expand
  rw [expand, sub_sub_cancel]

variable {X Y Z Edge : Type} (G : LearningGraph X Edge)

/-- A basis state holds an edge, the values of its table, and a register for one more value. -/
abbrev Memory (Z : Type) := Σ e : Edge, (G.table e → Z) × Option Z

/-- On each edge the table is correct for `g`, and the last register holds `|none⟩ ± |g next⟩`. -/
def witness [DecidableEq Z] (amplitude : Edge → ℝ) (sign : ℝ) (g : X → Z) (l : G.Memory Z) : ℝ :=
  if l.2.1 = fun j => g j.1 then amplitude l.1 * l.2.2.elim 1 fun z => if z = g (G.next l.1) then sign else 0 else 0

/-- The query exchanges `none` with the value at the next position, and so multiplies a witness by its sign. -/
theorem witness_swap [DecidableEq Z] (amplitude : Edge → ℝ) {sign : ℝ} (square : sign * sign = 1) (g : X → Z)
    (l : G.Memory Z) : G.witness amplitude sign g ⟨l.1, l.2.1, Equiv.swap none (some (g (G.next l.1))) l.2.2⟩ =
      G.witness amplitude sign g l * sign := by
  obtain ⟨e, t, _ | z⟩ := l
  · simp [witness]
  · by_cases eq : z = g (G.next e)
    · simp [witness, eq, mul_assoc, square]
    · simp [witness, Equiv.swap_apply_of_ne_of_ne, eq]

variable [Fintype Edge]

/-- The flow that leaves the tables on which two inputs agree. -/
def outflow (flow : Edge → ℝ) (agree : X → Prop) : ℝ := ∑ e, flow e * ind ((∀ j ∈ G.table e, agree j) ∧ ¬agree (G.next e))

/-- The energy of a flow, when the weights are read as conductances. -/
def energy (flow : Edge → ℝ) : ℝ := ∑ e, flow e ^ 2 / G.weight e

variable [DecidableEq X] [Fintype Z]

theorem sum_witness [DecidableEq Z] (a a' : Edge → ℝ) (ε ε' : ℝ) (g g' : X → Z) :
    ∑ l, G.witness a ε g l * G.witness a' ε' g' l =
      ∑ e, a e * a' e * (ind (∀ j ∈ G.table e, g j = g' j) * (1 + ε * ε' * ind (g (G.next e) = g' (G.next e)))) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  have same : (∀ j ∈ G.table e, g j = g' j) ↔ (fun j : G.table e => g j.1) = fun j => g' j.1 := by simp [funext_iff]
  rw [same, Fintype.sum_prod_type, sum_eq_single (fun j : G.table e => g j.1) (fun t _ ne => by simp [witness, ne]) (by simp),
    Fintype.sum_option, sum_eq_single (g (G.next e)) (fun z _ ne => by simp [witness, ne]) (by simp)]
  simp only [witness, ind, Option.elim, ite_true]
  split_ifs <;> ring

theorem card_memory_le {n s : ℕ} (two_le : 2 ≤ n) (s_pos : 1 ≤ s) (values : Fintype.card Z ≤ n)
    (edges : Fintype.card Edge ≤ n ^ (5 * s)) (tables : ∀ e, (G.table e).card ≤ s) :
    2 + Fintype.card (G.Memory Z) ≤ n ^ (9 * s) := by
  have large : n ≤ n ^ s := Nat.le_self_pow (by omega) n
  have each (e : Edge) : Fintype.card ((G.table e → Z) × Option Z) ≤ n ^ s * (n ^ s * n ^ s) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_option]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left values _).trans (Nat.pow_le_pow_right (by omega) (tables e)))
      (le_trans (by omega) (Nat.mul_le_mul_right _ (two_le.trans large)))
  have all : Fintype.card (G.Memory Z) ≤ n ^ (8 * s) := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum fun e _ => each e).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ edges).trans_eq (by ring)
  have := Nat.le_self_pow (n := 8 * s) (by omega) n
  calc _ ≤ 2 * n ^ (8 * s) := by omega
    _ ≤ n ^ s * n ^ (8 * s) := Nat.mul_le_mul_right _ (two_le.trans large)
    _ = _ := by ring

/-- **A learning graph is an algorithm.** If its weight and the energies of its flows are at most `B`, and its tables have
at most `s` entries, then it takes `O(B)` queries and space `O(s log n)`. The tables hold only a `summary` of each value. -/
theorem separable [Fintype X] [Nonempty X] (summary : Y → Z) {yes no : (X → Y) → Prop} {n s : ℕ} {B : ℝ} (B_pos : 0 < B)
    (two_le : 2 ≤ n) (s_pos : 1 ≤ s) (values : Fintype.card Z ≤ n) (edges : Fintype.card Edge ≤ n ^ (5 * s))
    (tables : ∀ e, (G.table e).card ≤ s) (light : ∑ e, G.weight e ≤ B)
    (flows : ∀ f, yes f → ∃ flow, G.energy flow ≤ B ∧
      ∀ g, no g → G.outflow flow (fun j => summary (f j) = summary (g j)) = 1) :
    Separable (4 * 10 ^ 6 * B) (9 * s * Real.logb 2 n) yes no := by
  have := Classical.decEq Z
  choose flow energy crosses using fun f : Subtype yes => flows f.1 f.2
  have root (e : Edge) := Real.mul_self_sqrt (G.weight_pos e).le
  have length (a : Edge → ℝ) {ε : ℝ} (square : ε * ε = 1) (g : X → Z) :
      ∑ l, G.witness a ε g l * G.witness a ε g l = (∑ e, a e * a e) * 2 := by
    simp [sum_witness, square, sum_mul, one_add_one_eq_two]
  rw [show 4 * 10 ^ 6 * B = 2 * 10 ^ 6 * (B * 2) by ring]
  refine separable_of_witnesses (L := G.Memory Z) (by positivity) (fun l => G.next l.1)
    (fun y l => ⟨l.1, l.2.1, Equiv.swap none (some (summary y)) l.2.2⟩) (fun y l => by simp) (fun _ _ => rfl)
    (fun f => G.witness (fun e => flow f e / √(G.weight e)) 1 fun j => summary (f.1 j))
    (fun g => G.witness (fun e => √(G.weight e)) (-1) fun j => summary (g.1 j))
    (fun f l => (G.witness_swap _ (mul_one 1) (fun j => summary (f.1 j)) l).trans (mul_one _))
    (fun g l => (G.witness_swap _ (by norm_num) (fun j => summary (g.1 j)) l).trans (mul_neg_one _))
    (fun f => ?_) (fun g => ?_) (fun f g => ?_) ?_
  · simp only [length _ (mul_one 1), div_mul_div_comm, root, ← sq (flow _ _)]
    exact mul_le_mul_of_nonneg_right (energy f) zero_le_two
  · simp only [length (ε := -1) _ (by norm_num), root]
    linarith
  · refine (G.sum_witness _ _ _ _ _ _).trans (Eq.trans (sum_congr rfl fun e _ => ?_) (crosses f g.1 g.2))
    have cut (P Q : Prop) : ind P * (1 + 1 * -1 * ind Q) = ind (P ∧ ¬Q) := by by_cases P <;> by_cases Q <;> simp [*]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (G.weight_pos e)).ne', cut]
  · rw [Real.two_rpow_mul_logb (Nat.cast_pos.2 (by omega)), show (9 * s : ℝ) = (9 * s : ℕ) by simp, Real.rpow_natCast]
    exact_mod_cast G.card_memory_le two_le s_pos values edges tables

end LearningGraph
end CollisionMemory
