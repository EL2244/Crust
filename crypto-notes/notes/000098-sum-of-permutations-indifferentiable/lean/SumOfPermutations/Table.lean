import SumOfPermutations.Graph

/-!
# The table, its weights, and the exact simulator (Section 9)

The exact simulator `Sim₀` answers a new query with an entry that agrees with `F`, chosen in proportion to the product
of the weights of its two vertices and of its color.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators

/-- The entries that primitive queries have revealed. -/
abbrev Table (Γ : Graph) : Type := Finset (Entry Γ)

namespace Table
variable {Γ : Graph} (T : Table Γ)

def inputs : Finset Γ.X := T.image Entry.input

/-- The set `U` of used vertices. -/
def used : Finset Γ.V := T.biUnion Entry.edge

/-- The fraction of the inputs that are in the table. -/
def θ : ℝ := T.card / Γ.L

/-- No two entries share an input or a vertex. -/
def Valid : Prop := ∀ e ∈ T, ∀ e' ∈ T, ∀ a, e.Answers a → e'.Answers a → e = e'

/-- The right side of (9.2). -/
def demand (α : Γ.V → ℝ) (h : Γ.Z → ℝ) (v : Γ.V) : ℝ :=
  1 - T.θ + (𝔼 z, (h z - 1) * α (Γ.mate v z)) - (∑ e ∈ T, h e.color * α (Γ.mate v e.color)) / Γ.L

/-- The conditions of Lemma 9.1 on the weights `α` of the vertices and `h` of the colors. -/
structure Weights (α : Γ.V → ℝ) (h : Γ.Z → ℝ) : Prop where
  α_used : ∀ v ∈ T.used, α v = 0
  α_near : ∀ v ∉ T.used, |α v - 1| ≤ 5 * T.θ
  h_near : ∀ z, |h z - 1| ≤ 2.5 * T.θ
  /-- (9.1): each input gets one pair. -/
  h_eq : ∀ z, h z * (1 - 2 * T.θ + Γ.conv (fun v => 1 - α v) (fun v => 1 - α v) z) = 1
  /-- (9.2): each unused output goes to one input. -/
  α_eq : ∀ v ∉ T.used, α v * T.demand α h v = 1

/-- The solution, which exists and is unique in a sparse table (Lemma 9.1). -/
def solution : (Γ.V → ℝ) × (Γ.Z → ℝ) := Classical.epsilon fun w => T.Weights w.1 w.2

def α : Γ.V → ℝ := T.solution.1
def h : Γ.Z → ℝ := T.solution.2

/-- The weight of `e` as the answer to the new query `a`. -/
def score (F : Γ.X → Γ.Z) (a : Ask Γ) (e : Entry Γ) : ℝ :=
  if e.Answers a ∧ e.input ∉ T.inputs ∧ F e.input = e.color then T.α e.vertex * T.α (Γ.mate e.vertex e.color) * T.h e.color
  else 0

/-- The probability that the exact simulator answers `a` with `e`. If all scores are zero it gives no answer, and all
these probabilities are zero. -/
def chance (F : Γ.X → Γ.Z) (a : Ask Γ) (e : Entry Γ) : ℝ :=
  if ∃ old ∈ T, old.Answers a then (if e ∈ T ∧ e.Answers a then 1 else 0) else T.score F a e / ∑ e', T.score F a e'

/-- The mean payoff of the answer to one query in the ideal world. No answer pays nothing. -/
def idealMean (F : Γ.X → Γ.Z) (payoff : Answer Γ → ℝ) : Query Γ → ℝ
  | .inl x => payoff (.inl (Γ.value (F x)))
  | .inr a => ∑ e, T.chance F a e * payoff (.inr e)

variable {T}

theorem mem_inputs {x : Γ.X} : x ∈ T.inputs ↔ ∃ e ∈ T, e.input = x := mem_image
theorem mem_used {v : Γ.V} : v ∈ T.used ↔ ∃ e ∈ T, v ∈ e.edge := mem_biUnion

theorem θ_nonneg (T : Table Γ) : 0 ≤ T.θ := div_nonneg (Nat.cast_nonneg _) Γ.L_pos.le

theorem Valid.pairwiseDisjoint (hT : T.Valid) : (T : Set (Entry Γ)).PairwiseDisjoint Entry.edge :=
  fun e he e' he' ne => disjoint_left.2 fun y h h' => ne (hT e he e' he' (.inverse y) h h')

theorem Valid.sum_used (hT : T.Valid) (f : Γ.V → ℝ) :
    ∑ v ∈ T.used, f v = ∑ e ∈ T, (f e.vertex + f (Γ.mate e.vertex e.color)) :=
  (sum_biUnion hT.pairwiseDisjoint).trans (sum_congr rfl fun _ _ => sum_pair (Γ.mate_ne _ _).symm)

theorem Valid.card_used (hT : T.Valid) : T.used.card = 2 * T.card := by
  simp [used, card_biUnion hT.pairwiseDisjoint, Γ.card_edge, mul_comm]

theorem Valid.pr_used (hT : T.Valid) : (unif Γ.V).pr (· ∈ T.used) = T.θ := by
  rw [pr_unif_mem, hT.card_used, Γ.card_V]
  push_cast
  exact mul_div_mul_left _ _ two_ne_zero

/-- A vertex has at most `t` neighbors in each entry. -/
theorem card_used_neighbors_le (T : Table Γ) (v : Γ.V) : (univ.filter fun z => Γ.mate v z ∈ T.used).card ≤ Γ.t * T.card := by
  have split : (univ.filter fun z => Γ.mate v z ∈ T.used) = T.biUnion fun e => univ.filter fun z => Γ.mate v z ∈ e.edge := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_used, mem_biUnion]
  rw [split, mul_comm]
  refine card_biUnion_le_card_mul _ _ _ fun e _ => (Γ.card_neighbors v _ _).trans_le ?_
  have := Γ.t_cases
  split_ifs <;> omega

theorem pr_used_neighbor_le {q : ℕ} (h : T.card < q) (hq : q ≤ Γ.L) (v : Γ.V) :
    (unif Γ.Z).pr (Γ.mate v · ∈ T.used) ≤ q / Γ.L := by
  have few : ((univ.filter fun z => Γ.mate v z ∈ T.used).card : ℝ) ≤ Γ.t * T.card := by
    exact_mod_cast T.card_used_neighbors_le v
  have room : (T.card : ℝ) + 1 ≤ q := by exact_mod_cast h
  have scaled := mul_le_mul_of_nonneg_right room Γ.L_pos.le
  rw [pr_unif, ← Graph.d, div_le_div_iff₀ Γ.d_pos Γ.L_pos, Γ.d_eq]
  refine (mul_le_mul_of_nonneg_right few Γ.L_pos.le).trans ?_
  rcases Γ.t_cases with t | t <;> rw [t] <;> push_cast <;> linarith [Γ.L_pos]

end Table

end SumOfPermutations
