import QuantumIdealCipher.Oracles.Query.Circuit
import QuantumIdealCipher.TestCircuits.Costs

/-! # The cost of a query to the compressed oracle

A search compares the query only with the occupied cells. This matters for the cipher, whose table is large but nearly
empty on the states that the proof considers. So we follow how many cells can be in use. -/

noncomputable section
namespace QuantumIdealCipher
open Finset
variable {σ : Shape} {s m : ℕ}

/-- The cells from `m` on are empty, and the cursor does not point to them. -/
def Hidden.Within (c : Hidden σ s) (m : ℕ) : Prop :=
  (∀ i : Fin s, m ≤ i.val → c.1.1 i = none) ∧ ∀ u, c.2 = some u → u.1.1.val < m

theorem Hidden.Within.mono {c : Hidden σ s} {m' : ℕ} (h : c.Within m) (le : m ≤ m') : c.Within m' :=
  ⟨fun i beyond => h.1 i (le.trans beyond), fun u points => (h.2 u points).trans_le le⟩

/-- A search does not go beyond the first empty cell. -/
theorem Labels.Finds.le {c : Labels σ s} {hit : Fin s → Prop} {spot : Spot s} {found : Bool}
    (finds : c.Finds hit (spot, found)) (empty : ∀ i : Fin s, m ≤ i.val → c.1 i = none) : spot.1.val ≤ m := by
  by_contra beyond
  have unused := empty ⟨m, (not_le.1 beyond).trans spot.1.2⟩ le_rfl
  cases found
  · exact beyond (finds.1.eq_none.1 unused)
  · exact beyond (Nat.le_of_succ_le (finds.1.eq_none.1 unused))

namespace Query

/-- The cost of a query when at most `m` cells are occupied. -/
def cost (σ : Shape) (m : ℕ) : TestKind → ℝ
  | .equality => 2 * √(m * (σ.keyWords + σ.width) : ℕ)
  | .uniformity => 2 * √σ.width

theorem cost_mono {m m' : ℕ} (h : m ≤ m') (kind : TestKind) : cost σ m kind ≤ cost σ m' kind := by
  cases kind
  · simp only [cost]
    gcongr
  · exact le_rfl

theorem cost_nonneg (m : ℕ) (kind : TestKind) : 0 ≤ cost σ m kind := by
  cases kind <;> unfold cost <;> positivity

/-! ## The single steps -/

/-- The number of tests in a search through `m` cells. -/
def lookDepth (σ : Shape) (m : ℕ) (kind : TestKind) : ℕ := if kind = .equality then m * (σ.keyWords + σ.width) else 0

theorem depth_look (kind : TestKind) (c : σ.Request × Hidden σ s) (h : ∀ i : Fin s, m ≤ i.val → c.2.1.1 i = none) :
    (look σ s).depth kind c ≤ lookDepth σ m kind := by
  have occupied : (univ.filter fun i => c.2.1.1 i ≠ none).card ≤ (range m).card :=
    card_le_card_of_injOn Fin.val (fun i hi => mem_range.2 (not_le.1 (mt (h i) (mem_filter.1 hi).2)))
      Fin.val_injective.injOn
  rw [look, Step.depth_batch, lookDepth]
  cases kind
  · simpa using Nat.mul_le_mul_right (σ.keyWords + σ.width) occupied
  · simp

variable (σ s) in
/-- What a query does between its two searches. -/
def middle : TestCircuit (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) :=
  (TestCircuit.inv [restore σ s] ++ [test σ s]) ++ [add σ s] ++ (TestCircuit.inv [restore σ s] ++ [test σ s]).inv

theorem circuit_eq : circuit σ s = [look σ s] ++ middle σ s ++ TestCircuit.inv [look σ s] := rfl

theorem cost_middle (m : ℕ) (kind : TestKind) :
    √(lookDepth σ m kind) + (middle σ s).cost kind + √(lookDepth σ m kind) ≤ cost σ m kind := by
  have tests : TestCircuit.cost [test σ s] kind ≤ √(if kind = .equality then 0 else σ.width : ℕ) := by
    refine TestCircuit.cost_singleton_le fun c => ?_
    rw [test, Step.depth_batch]
    cases kind <;> simp
  have restores : TestCircuit.cost [restore σ s] kind = 0 := TestCircuit.cost_linear ..
  have adds : TestCircuit.cost [add σ s] kind = 0 := TestCircuit.cost_linear ..
  simp only [middle, TestCircuit.cost_append, TestCircuit.cost_inv, restores, adds]
  cases kind <;>
    simp only [lookDepth, reduceCtorEq, ite_true, ite_false, Nat.cast_zero, Real.sqrt_zero, cost] at tests ⊢ <;> linarith

/-- A search, forwards or backwards, uses at most one more cell. -/
theorem within_search {c : σ.Request × Hidden σ s} (h : c.2.Within m) (hit : Fin s → Prop) :
    (onCursor (.swap none (c.2.1.find hit)) c).2.Within (m + 1) := by
  refine ⟨(h.mono m.le_succ).1, fun ⟨spot, found⟩ (points : Equiv.swap none (c.2.1.find hit) c.2.2 = _) => ?_⟩
  rw [Equiv.swap_apply_def] at points
  split_ifs at points
  · exact Nat.lt_succ_of_le ((Labels.find_eq_some.1 points).le h.1)
  · exact Nat.lt_succ_of_lt (h.2 _ points)

/-- The other steps use none. -/
theorem preserves_middle (m : ℕ) : (middle σ s).Preserves {c | c.2.Within m} := by
  have restores : TestCircuit.Preserves [restore σ s] {c | c.2.Within m} := by
    refine List.forall_mem_singleton.2 ?_
    rintro ⟨request, labels, _ | ⟨spot, _ | _⟩⟩ h o
    · exact h
    · exact h
    refine ⟨fun i unused => ?_, h.2⟩
    have beyond : spot.1.val < i := (h.2 _ rfl).trans_le unused
    have tag := Labels.put_tag request.2 spot labels i
    rw [spot.swap_of_lt beyond, ite_eq_right (Fin.ne_of_val_ne beyond.ne')] at tag
    exact tag.trans (h.1 i unused)
  have tests : TestCircuit.Preserves [test σ s] {c | c.2.Within m} := by
    refine List.forall_mem_singleton.2 ?_
    rintro ⟨request, labels, _ | ⟨spot, found⟩⟩ h o
    · rwa [next_test_none]
    · rw [next_test]
      exact ⟨h.1, fun u points => Option.some.inj points ▸ h.2 (spot, found) rfl⟩
  have adds : TestCircuit.Preserves [add σ s] {c | c.2.Within m} := List.forall_mem_singleton.2 fun _ h _ => h
  exact ((restores.inv.append tests).append adds).append (restores.inv.append tests).inv

/-! ## The whole circuit -/

theorem cost_circuit (kind : TestKind) : (circuit σ s).cost kind ≤ cost σ s kind := by
  have looks : TestCircuit.cost [look σ s] kind ≤ √(lookDepth σ s kind) :=
    TestCircuit.cost_singleton_le fun c => depth_look kind c fun i beyond => (beyond.not_gt i.2).elim
  rw [circuit_eq, TestCircuit.cost_append, TestCircuit.cost_append, TestCircuit.cost_inv]
  linarith only [looks, cost_middle (σ := σ) (s := s) s kind]

/-- Whatever the outcomes of its tests, a query uses at most two more cells. -/
theorem costs_circuit (m : ℕ) : (circuit σ s).Costs {c | c.2.Within m} {c | c.2.Within (m + 2)} (cost σ (m + 1)) := by
  have first : TestCircuit.Costs [look σ s] {c | c.2.Within m} {c | c.2.Within (m + 1)}
      fun kind => √(lookDepth σ (m + 1) kind) := by
    refine TestCircuit.costs_singleton _ (fun c h o => ?_) fun c h kind => depth_look kind c (h.mono m.le_succ).1
    simp only [look, Step.batch, Step.next, leafAt_testAll]
    exact within_search h _
  have last : TestCircuit.Costs [(look σ s).inv] {c | c.2.Within (m + 1)} {c | c.2.Within (m + 2)}
      fun kind => √(lookDepth σ (m + 1) kind) := by
    refine TestCircuit.costs_singleton _ (fun c h o => ?_) fun c h kind => ?_
    · simp only [look, Step.batch, Step.inv, Step.next, leafAt_relabel, leafAt_testAll]
      exact within_search h _
    · exact (Step.depth_inv ..).trans_le (depth_look kind c h.1)
  exact ((first.append (preserves_middle (m + 1)).costs).append last).le (cost_middle (m + 1))

end Query
end QuantumIdealCipher
