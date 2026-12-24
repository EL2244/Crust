import SubgroupMembership.Cycles.Action

/-! # The pentagon and the longer cycles (Proposition 6.1 and Theorem 1.2(a)) -/

namespace SubgroupMembership.Cycle

open Complexity
open SimpleGraph (cycleGraph)

/-- **Proposition 6.1,** for every cycle of length at least five. -/
theorem test_mem_iff (r : ℕ) (M : CollatzMap) (N : ℤ) : test N ∈ subgroup r M ↔ M.Leads N :=
  ⟨leads_of_test_mem M, test_mem⟩

theorem hasUndecidableSubgroup (r : ℕ) : HasUndecidableSubgroup (ArtinGroup (cycleGraph (r + 5))) := by
  obtain ⟨M, hard⟩ := CollatzMap.exists_undecidable
  obtain ⟨v₁, v₄, h₁, h₄⟩ : ∃ v₁ v₄, (a₁ : A r) = .of v₁ ∧ (a₄ : A r) = .of v₄ := ⟨_, _, rfl, rfl⟩
  refine ⟨subgroup r M, subgroup_fg M, .of_reduction hard PresentedGroup.of
    (fun N => List.replicate N (v₁, true) ++ (v₄, true) :: List.replicate N (v₁, false)) (by computable) fun N => ?_⟩
  simp [← test_mem_iff r, test, h₁, h₄, mul_assoc]

/-- For the Collatz map and the pentagon, the generators are the six elements (2.2). -/
theorem subgroup_standard : subgroup 0 .standard = Pentagon.collatzSubgroup := by
  have modulus : CollatzMap.standard.m = 2 := rfl
  have lines : {j | j ≤ 2} = {0, 1, 2} := by ext; simp; omega
  have cases : {i | 1 ≤ i ∧ i ≤ 2} = {1, 2} := by ext; simp; omega
  have names : Pentagon.a 0 = a₀ (r := 0) ∧ Pentagon.a 1 = a₁ (r := 0) ∧ Pentagon.a 2 = a₂ (r := 0) ∧
    Pentagon.a 3 = a₃ (r := 0) ∧ Pentagon.a 4 = a₄ (r := 0) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine congrArg Subgroup.closure ?_
  simp only [generators, modulus, lines, cases, names, Set.image_insert_eq, Set.image_singleton, Set.iUnion_of_empty,
    Set.union_empty, Set.insert_union, Set.singleton_union]
  simp [way, test, CollatzMap.standard, mul_assoc, zpow_ofNat]

end SubgroupMembership.Cycle
