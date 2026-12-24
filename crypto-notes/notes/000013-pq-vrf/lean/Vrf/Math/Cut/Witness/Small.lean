import Vrf.Math.Cut.Main
import Vrf.Math.Chains.Witness.Small
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Order
import Mathlib.Tactic.FinCases
/-! # The bounds are met, and `cut` fails without five of its premises -/
namespace Vrf.Math.Cut.Witness
open Finset

/-- A binary tree with root 0, inner nodes 1 and 2, and leaves 3 to 6. -/
def tree (u : ℕ) : Finset ℕ := if u < 3 then {2 * u + 1, 2 * u + 2} else ∅
/-- A chain in which u + 1 is the input of u. -/
def chain (u : ℕ) : Finset ℕ := {u + 1}

/-- Four leaves with k = 3 meet the bound of `cut`. -/
theorem tree_meets : (∀ i : Fin 4, Opens tree 3 0 (i + 3) {0, i.val / 2 + 1}) ∧
    (∀ i j : Fin 4, j.val + 3 ∉ ({0, i.val / 2 + 1} : Finset ℕ)) ∧ Fintype.card (Fin 4) = 2 ^ (3 - 1) := by
  refine ⟨fun i => ⟨by simp, fun u hu => ?_, by revert i; decide, by revert i; decide⟩, by decide, by decide⟩
  rcases mem_insert.1 hu with rfl | hu
  · exact .refl
  · rw [mem_singleton.1 hu]
    exact .single (by fin_cases i <;> decide)

theorem chain_opens (i : ℕ) : Opens chain 1 0 (i + 1) (range (i + 1)) := by
  have out : outside chain (range (i + 1)) = {i + 1} := by
    ext x
    simp only [outside, chain, mem_sdiff, mem_biUnion, mem_range, mem_singleton]
    exact ⟨fun ⟨⟨a, h1, h2⟩, h3⟩ => by omega, fun h => ⟨⟨i, by omega, h⟩, by omega⟩⟩
  refine ⟨by simp, fun u hu => ?_, by simp [out], by simp [out]⟩
  induction u with
  | zero => exact .refl
  | succ u ih =>
    have : u ∈ range (i + 1) := by simp only [mem_range] at hu ⊢; omega
    exact .tail (ih this) ⟨this, hu, by simp [chain]⟩

/-- A chain of T slots with k = 1 and one root meets the bound of `in_order`. Its sets contain earlier nodes `v j`, and
for T > 1 it exceeds the bound of `cut`. -/
theorem chain_meets (T : ℕ) : (∀ i : Fin T, Opens chain 1 0 (i + 1) (range (i + 1))) ∧
    (∀ j : Fin T, j.val + 1 ∉ ({0} : Finset ℕ)) ∧ (∀ i j : Fin T, i < j → j.val + 1 ∉ range (i + 1)) ∧
    (∀ i : Fin T, (range (i + 1)).card ≤ T) ∧ Fintype.card (Fin T) = ({0} : Finset ℕ).card * T * 2 ^ (1 - 1) :=
  ⟨fun i => chain_opens i, by simp, fun i j h => by rw [Fin.lt_def] at h; simp only [mem_range]; omega,
    fun i => by rw [card_range]; exact i.2, by simp⟩

/-- Two roots with one input each meet the bound of `any_order` at k = 1. -/
theorem roots_meet : (∀ i : Fin 2, 2 * i.val ∈ ({0, 2} : Finset ℕ)) ∧ (Function.Injective fun i : Fin 2 => 2 * i.val + 1) ∧
    (∀ i : Fin 2, Opens chain 1 (2 * i) (2 * i + 1) {2 * i.val}) ∧ (∀ i j : Fin 2, 2 * j.val + 1 ∉ ({2 * i.val} : Finset ℕ)) ∧
    Fintype.card (Fin 2) = ({0, 2} : Finset ℕ).card * 2 ^ (1 - 1) :=
  ⟨by decide, by decide, fun i => ⟨by simp, fun u hu => mem_singleton.1 hu ▸ .refl, by revert i; decide, by revert i; decide⟩,
    by decide, by decide⟩

/-! In each control, all premises of `cut` but one hold, that one fails, and so does the bound. -/

/-- `cut` fails if the nodes of a set need not feed the root: 1 has the input 3, 2 has the input 4, and 0 has none. -/
theorem needs_feeds : let inp : ℕ → Finset ℕ := fun u => if u = 1 ∨ u = 2 then {u + 2} else ∅
    (Function.Injective fun i : Fin 2 => i.val + 3) ∧
      (∀ i : Fin 2, (outside inp {0, i.val + 1}).card ≤ 1 ∧ i.val + 3 ∈ outside inp {0, i.val + 1}) ∧
      (∀ i j : Fin 2, j.val + 3 ∉ ({0, i.val + 1} : Finset ℕ)) ∧ (∀ i : Fin 2, ¬ Feeds inp {0, i.val + 1} 0 (i + 1)) ∧
      ¬ Fintype.card (Fin 2) ≤ 2 ^ (1 - 1) :=
  ⟨by decide, by decide, by decide, fun i h => (Relation.ReflTransGen.cases_head h).elim (by omega) fun ⟨_, h, _⟩ => by
    simpa using h.2.2, by decide⟩

/-- `cut` fails if a set may contain another node `v j`. -/
theorem needs_apart : (Function.Injective fun i : Fin 3 => i.val + 1) ∧ (∀ i : Fin 3, Opens chain 1 0 (i + 1) (range (i + 1))) ∧
    (¬ ∀ i j : Fin 3, j.val + 1 ∉ range (i + 1)) ∧ ¬ Fintype.card (Fin 3) ≤ 2 ^ (1 - 1) :=
  ⟨by decide, fun i => chain_opens i, by decide, by decide⟩

/-- `cut` fails if the nodes `v i` may be equal. -/
theorem needs_distinct : (∀ _ : Fin 2, Opens chain 1 0 1 (range 1)) ∧ (∀ _ _ : Fin 2, 1 ∉ range 1) ∧
    ¬ Fintype.card (Fin 2) ≤ 2 ^ (1 - 1) := ⟨fun _ => chain_opens 0, by decide, by decide⟩
/-- `cut` fails if a node `v i` need not be an input of its set: the set {0} serves the nodes 1 and 2, and 2 is not its input. -/
theorem needs_among : (Function.Injective fun j : Fin 2 => j.val + 1) ∧ Opens chain 1 0 1 (range 1) ∧
    (∀ j : Fin 2, j.val + 1 ∉ range 1) ∧ 2 ∉ outside chain (range 1) ∧ ¬ Fintype.card (Fin 2) ≤ 2 ^ (1 - 1) :=
  ⟨by decide, chain_opens 0, by decide, by decide, by decide⟩
/-- `cut` fails if a set may have one more input: the sets of `tree_meets` have three, and four leaves exceed the bound at k = 2. -/
theorem needs_few : (Function.Injective fun i : Fin 4 => i.val + 3) ∧ (∀ i : Fin 4, Opens tree (2 + 1) 0 (i + 3) {0, i.val / 2 + 1}) ∧
    (∀ i j : Fin 4, j.val + 3 ∉ ({0, i.val / 2 + 1} : Finset ℕ)) ∧ (∀ i : Fin 4, ¬ (outside tree {0, i.val / 2 + 1}).card ≤ 2) ∧
    ¬ Fintype.card (Fin 4) ≤ 2 ^ (2 - 1) :=
  ⟨by decide, tree_meets.1, tree_meets.2.1, by decide, by decide⟩
/-- A path that leaves the set does not count: on the chain, 2 feeds 0 through {0, 1, 2} and not through {0, 2}. -/
theorem feeds_pin : Feeds chain {0, 1, 2} 0 2 ∧ ¬ Feeds chain {0, 2} 0 2 ∧ ¬ Feeds chain {0, 1, 2} 2 0 ∧
    outside tree {0, 1} = {2, 3, 4} := by
  refine ⟨.tail (.single (b := 1) (by decide)) (by decide), fun h => ?_, fun h => ?_, by decide⟩ <;>
    rcases Relation.ReflTransGen.cases_head h with h | ⟨_, h, _⟩ <;> simp [chain] at h <;> omega

/-- Two chains under the root 0, one of odd nodes and one of even nodes. -/
def pair (u : ℕ) : Finset ℕ := if u = 0 then {1, 2} else {u + 2}
def node : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (2 * · + 1) (2 * · + 2)
def above : Fin 2 ⊕ Fin 2 → Finset ℕ := Sum.elim (fun j => {0, j.val}) fun j => {0, 2 * j.val}
/-- Two slots on each chain, ordered along their chain alone, meet both bounds of `partial_order` at k = 2 and T = 2. -/
theorem pair_meets : Function.Injective node ∧ (∀ i, Opens pair 2 0 (node i) (above i)) ∧ (∀ j, node j ∉ ({0} : Finset ℕ)) ∧
    (∀ i j, node j ∈ above i → j ≤ i) ∧ (∀ i, (above i).card ≤ 2) ∧
    Chains.WidthLe (Fin 2 ⊕ Fin 2) (({0} : Finset ℕ).card * 2 ^ (2 - 1)) ∧
    ¬ Chains.WidthLe (Fin 2 ⊕ Fin 2) (({0} : Finset ℕ).card * 2 ^ (2 - 1) - 1) ∧
    Fintype.card (Fin 2 ⊕ Fin 2) = ({0} : Finset ℕ).card * 2 * 2 ^ (2 - 1) := by
  refine ⟨by decide, fun i => ⟨by revert i; decide, fun u hu => ?_, by revert i; decide, by revert i; decide⟩, by decide,
    ?_, by decide, Chains.Witness.width_of_chains (m := 2) (Sum.elim (fun _ => 0) fun _ => 1) (by rintro (a | a) (b | b) h <;> simp_all [le_total]),
    fun h => absurd (h {.inl 0, .inr 0} ?_) (by decide), by decide⟩
  · by_cases e : u = 0; · exact e ▸ .refl
    refine .single ?_
    revert hu e; rcases i with i | i <;> fin_cases i <;> simp [above, pair] <;> omega
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [node, above]
  · rw [coe_pair]; exact IsAntichain.singleton.insert (by simp) (by simp)
end Vrf.Math.Cut.Witness
