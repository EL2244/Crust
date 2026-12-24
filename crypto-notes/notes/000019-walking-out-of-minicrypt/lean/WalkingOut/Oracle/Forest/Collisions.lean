import WalkingOut.Oracle.Forest.Heights

/-!
# Labels are rarely repeated

In a sparse forest, a reachable node is unlikely to get a label from a given short list, or the label of another node.
Throughout, the configuration has the values of `x₀` at the places `P`. The other values are uniform, and a node is
called *fresh* if its label comes from one of these.
-/

namespace WalkingOut.Oracle.Forest
open Finset Function
open scoped Classical
variable {W : Forest} {B : ℕ} {σ : ℝ} {S : Finset W.Label}

/-- A fresh reachable node has its label in `Z`. -/
def Hits (P : W.Cell × Bool → Prop) (S Z : Finset W.Label) (x : W.Config) : Prop :=
  ∃ c, ¬P (c, false) ∧ W.Unfixed (W.parent c) ∧ Reach S x (W.parent c) ∧ child x c ∈ Z

/-- The node of the cell `c` has the label of another reachable node. -/
def SharesLabel (S : Finset W.Label) (c : W.Cell) (x : W.Config) : Prop :=
  ∃ c', c' ≠ c ∧ Reach S x (W.parent c') ∧ child x c = child x c'

/-- A fresh reachable node has the label of another reachable node. -/
def Collides (P : W.Cell × Bool → Prop) (S : Finset W.Label) (x : W.Config) : Prop :=
  ∃ c, ¬P (c, false) ∧ W.Unfixed (W.parent c) ∧ Reach S x (W.parent c) ∧ SharesLabel S c x

namespace Sparse

theorem nonneg (sparse : W.Sparse B σ) : 0 ≤ σ :=
  (sum_nonneg fun c _ => sparse.weight_nonneg c).trans (sparse.total W.blank ∅ (by simp))

theorem weight_le (sparse : W.Sparse B σ) (pos : 1 ≤ B) {c : W.Cell} (unfixed : W.Unfixed (W.parent c)) :
    sparse.weight c ≤ σ :=
  le_trans (single_le_sum (fun c _ => sparse.weight_nonneg c) (by simp [unfixed, Reach.base]))
    (sparse.total W.blank {W.parent c} (by simpa using pos))

/-- A fresh child lies in `Z` with probability at most `|Z|` times the weight of its cell. -/
theorem pr_mem (sparse : W.Sparse B σ) (c : W.Cell) (Z : Finset W.Label) :
    ((unif (W.Value c)).pr fun v => W.childOf c v ∈ Z) ≤ #Z * sparse.weight c := by
  simpa using (unif (W.Value c)).pr_exists_mem_le_card_mul Z fun h _ => sparse.pr_hit c h

/-- It has the label of another node with probability at most `σ` times that weight. -/
theorem pr_sharesLabel (sparse : W.Sparse B σ) (few : #S ≤ B) (c : W.Cell) (x : W.Config)
    (unfixed : W.Unfixed (W.parent c)) :
    ((unif (W.Value c)).pr fun v => SharesLabel S c (update x (c, false) v)) ≤ σ * sparse.weight c := by
  let nodes : Finset W.Cell := {c' | W.Unfixed (W.parent c') ∧ Reach S x (W.parent c')}
  -- The other node has the same clock, so it is a node whatever the value of `c` is.
  have other (v : W.Value c) : SharesLabel S c (update x (c, false) v) → ∃ c' ∈ nodes, W.childOf c v = child x c' := by
    rintro ⟨c', ne, reachable, same⟩
    have clocks : W.clock (W.parent c) = W.clock (W.parent c') := by
      simpa only [clock_child, Nat.add_right_cancel_iff] using congrArg W.clock same
    have unfixed' : W.Unfixed (W.parent c') := by rwa [← unfixed_child, ← same, unfixed_child]
    rw [child_update, child_update_ne (by simpa using ne)] at same
    exact ⟨c', mem_filter.2 ⟨mem_univ _, unfixed', reachable.of_update clocks.ge⟩, same⟩
  calc _ ≤ ∑ c' ∈ nodes, (unif (W.Value c)).pr fun v => W.childOf c v = child x c' :=
        (Law.pr_mono _ other).trans (Law.pr_exists_mem_le ..)
    _ ≤ ∑ c' ∈ nodes, sparse.weight c * sparse.weight c' := sum_le_sum fun c' _ => sparse.pr_collide c c' _
    _ ≤ σ * sparse.weight c := by
        rw [← mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (sparse.total x S few) (sparse.weight_nonneg c)

/-- A union bound over the reachable cells. Whether a cell can be reached is decided at earlier clocks, so its own value
is still uniform. -/
theorem union (sparse : W.Sparse B σ) (P : W.Cell × Bool → Prop) (x₀ : W.Config) (few : #S ≤ B)
    {E : W.Cell → W.Config → Prop} {r : ℝ} (nonneg : 0 ≤ r) (each : ∀ c x, W.Unfixed (W.parent c) →
      ((unif (W.Value c)).pr fun v => E c (update x (c, false) v)) ≤ r * sparse.weight c) :
    ((unif W.Config).pr fun y => ∃ c,
      ¬P (c, false) ∧ W.Unfixed (W.parent c) ∧ Reach S (mix P x₀ y) (W.parent c) ∧ E c (mix P x₀ y)) ≤ r * σ := by
  let Bad (c : W.Cell) (x : W.Config) := ¬P (c, false) ∧ W.Unfixed (W.parent c) ∧ Reach S x (W.parent c) ∧ E c x
  let share (c : W.Cell) (x : W.Config) : ℝ :=
    if W.Unfixed (W.parent c) ∧ Reach S x (W.parent c) then r * sparse.weight c else 0
  have one_cell (c : W.Cell) :
      ((unif W.Config).pr fun y => Bad c (mix P x₀ y)) ≤ (unif W.Config).ex fun y => share c (mix P x₀ y) := by
    by_cases kept : P (c, false)
    · rw [Law.pr_eq_zero _ fun _ bad => bad.1 kept]
      exact Law.const_le_ex _ fun _ => ite_nonneg (mul_nonneg nonneg (sparse.weight_nonneg c)) le_rfl
    refine pr_fresh kept x₀ (E := Bad c) (b := share c) fun x => ?_
    unfold share
    split_ifs with node
    · exact (Law.pr_mono _ fun _ ⟨_, _, _, happens⟩ => happens).trans (each c x node.1)
    · exact (Law.pr_eq_zero _ fun _ ⟨_, unfixed, reachable, _⟩ => node ⟨unfixed, reachable.of_update le_rfl⟩).le
  calc _ ≤ ∑ c, (unif W.Config).ex fun y => share c (mix P x₀ y) :=
        (Law.pr_exists_le _ _).trans (sum_le_sum fun c _ => one_cell c)
    _ ≤ r * σ := by
        rw [← Law.ex_sum]
        refine Law.ex_le_const _ fun y => ?_
        rw [← sum_filter, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (sparse.total _ S few) nonneg

end Sparse

theorem pr_hits_le (sparse : W.Sparse B σ) (P : W.Cell × Bool → Prop) (x₀ : W.Config) (few : #S ≤ B)
    (Z : Finset W.Label) : ((unif W.Config).pr fun y => Hits P S Z (mix P x₀ y)) ≤ #Z * σ :=
  sparse.union P x₀ few (E := fun c x => child x c ∈ Z) (Nat.cast_nonneg _) fun c x _ => by
    simpa using sparse.pr_mem c Z

theorem pr_collides_le (sparse : W.Sparse B σ) (P : W.Cell × Bool → Prop) (x₀ : W.Config) (few : #S ≤ B) :
    ((unif W.Config).pr fun y => Collides P S (mix P x₀ y)) ≤ σ * σ :=
  sparse.union P x₀ few sparse.nonneg (sparse.pr_sharesLabel few)

/-- A uniform configuration is collision-free, except with probability `σ²`. -/
theorem collisions_are_rare (sparse : W.Sparse B σ) : ((unif W.Config).pr fun x => ¬CollisionFree x) ≤ σ * σ := by
  refine le_trans (Law.pr_mono _ fun x => ?_) (pr_collides_le sparse (fun _ => False) W.blank (S := ∅) (by simp))
  rw [show mix (fun _ => False) W.blank x = x from funext fun _ => mix_neg id, not_imp_comm]
  exact fun none c c' unfixed reachable reachable' same =>
    by_contra fun ne => none ⟨c, id, unfixed, reachable, c', Ne.symm ne, reachable', same⟩

end WalkingOut.Oracle.Forest
