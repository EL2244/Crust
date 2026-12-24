import Concrete.HashLedger
/-! The three transactions under the validator's rules. -/
namespace TapeTheorems.Concrete
open Ledger
attribute [local irreducible] TurboShake.hash

/-- No two calls of the validator, the claims and the two honest witnesses collide. -/
theorem free : NoColl L.h (calls snaps claims [parse (col 0), parse (col 1)]) := by
  have sub : calls snaps claims [parse (col 0), parse (col 1)] ⊆ shortCalls := by
    simp only [calls, snaps, shortCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    refine List.append_subset.mpr ⟨List.Subset.trans (near first le_rfl 32).2 (List.subset_append_left _ _),
      List.subset_append_of_subset_right _ (List.append_subset.mpr
        ⟨List.Subset.trans (near [] (Nat.zero_le _) 32).2 (List.subset_append_left _ _), List.subset_append_right _ _⟩)⟩
  exact fun a ha b hb e => code_inj (short_free (code a, L.h a) (List.mem_map.mpr ⟨a, sub ha, rfl⟩) (code b, L.h b)
    (List.mem_map.mpr ⟨b, sub hb, rfl⟩) e)
theorem four : [(note 0).nf, (note 1).nf, (note 2).nf, (note 3).nf].Nodup := by
  simpa only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.cons_append] using nullifiers
theorem tx_inj {i j : ℕ} (hi : i < 3) (hj : j < 3) (e : tx i = tx j) : i = j := by
  have := congrArg Tx.vstar e
  interval_cases i <;> interval_cases j <;> first | rfl | exact absurd this (by decide)
/-- The validator's rules accept the first two transactions, and all three. -/
theorem accepted : Accepted [tx 0, tx 1] snaps ∧ Accepted [tx 0, tx 1, tx 2] snaps := by
  have nf : [(note 0).nf, (note 1).nf].Nodup := four.sublist (List.sublist_append_left _ [_, _])
  have r0 : spine [] 32 = L.tnode [] L.depth 0 := (near [] (Nat.zero_le _) 32).1.symm
  have a0 : Accepted ([] ++ [tx 0]) [[]] := .tx _ .init ⟨[], List.mem_cons_self, r0⟩ List.not_mem_nil List.nodup_nil (by decide)
  have a1 : Accepted ([tx 0] ++ [tx 1]) snaps := .tx _ (.block a0) ⟨first, List.mem_cons_self, (near first le_rfl 32).1.symm⟩
    (fun h => by simpa using tx_inj (by norm_num) (by norm_num) (List.mem_singleton.mp h)) nf (by decide)
  refine ⟨a1, .tx (tx 2) a1 ⟨[], List.mem_cons_of_mem _ List.mem_cons_self, r0⟩ (fun h => ?_) nf (by decide)⟩
  rcases List.mem_cons.mp h with h | h
  · simpa using tx_inj (by norm_num) (by norm_num) h
  · simpa using tx_inj (by norm_num) (by norm_num) (List.mem_singleton.mp h)
/-- The two new notes are valid claims, worth 12. The pool holds 12 after two transactions and 11 after three. -/
theorem claimed : Claims [tx 0, tx 1, tx 2] claims ∧ total (claims.map (·.v)) = 12 ∧ pool [tx 0, tx 1] = 12 ∧
    pool [tx 0, tx 1, tx 2] = 11 := by
  have n := four
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  refine ⟨⟨by decide, ?_⟩, rfl, rfl, rfl⟩
  simp only [claims, List.forall_mem_cons]
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by simp⟩ <;> change _ ∉ [(note 0).nf, (note 1).nf] <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exacts [⟨Ne.symm n.1.2.1, Ne.symm n.2.1.1⟩, ⟨Ne.symm n.1.2.2.1, Ne.symm n.2.1.2.1⟩]
end TapeTheorems.Concrete

