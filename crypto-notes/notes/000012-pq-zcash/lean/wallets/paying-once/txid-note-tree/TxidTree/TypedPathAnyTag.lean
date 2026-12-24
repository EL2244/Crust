import TxidTree.BlockLayout
/-! The typed-path lemma for any tagged word, with the height. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {t : Nat} (t1 : t ≠ DomainTagNumber.wb) (t2 : t ≠ DomainTagNumber.wtx)
include t1 t2
theorem w_tyA {ci} {n : NP W} (c0 : (t, ci) ∈ D) (cw : (DomainTagNumber.wtx, n.wIn o (o.H t ci)) ∈ D) : Ty o D DomainTagNumber.wb (n.w o (o.H t ci)) := by
  unfold NP.w; split; exact ⟨_, _, c0, t1, rfl⟩; exact ⟨_, _, cw, by decide, rfl⟩
theorem low_any {ci} {n : NP W} {y : Mem W} (nc : NC o.H (zero o) D) (c0 : (t, ci) ∈ D) (cq : (DomainTagNumber.wc, n.q) ∈ D) (cw : (DomainTagNumber.wtx, n.wIn o (o.H t ci)) ∈ D)
    (c1 : climbCalls o DomainTagNumber.wt (o.H DomainTagNumber.wc n.q) n.p1 ⊆ D) (c2 : climbCalls o DomainTagNumber.wb (n.w o (o.H t ci)) n.p2 ⊆ D) (hk : (n.kind = 1 ∨ n.kind = 2) ∨ o.H t ci ∈ n.q)
    (cy : y.calls o P ⊆ D) (e2 : n.M o (o.H t ci) = y.word o P) : o.H t ci ∈ y.leaves o := by
  have tw := w_tyA t1 t2 c0 cw; have k2 := climb_Cl .here c2
  have mw := typed nc tw (fun x k => cy (List.mem_append_left _ k)) (ids_c cy) (by unfold NP.M at e2; rwa [e2] at k2)
  cases y <;> obtain ⟨b, mb, eb⟩ := List.mem_map.1 mw <;> unfold NP.w at eb <;> split at eb
  · exact absurd (nc.args (body_c cy mb).1 c0 eb).1 t2.symm
  · obtain ⟨k0, k1, _⟩ := body_c cy mb
    have z := (nc.args k0 cw eb).2; simp only [wIn, NP.wIn, List.cons.injEq] at z
    refine List.mem_flatMap.2 ⟨b, mb, ?_⟩; unfold Body.leaves
    by_cases k : n.kind = 1
    · simp [z.2.1, k]
    · have mq := typed nc ⟨_, _, cq, by decide, rfl⟩ (fun x j => k1 (List.mem_append_right _ j)) (side_ty k1) (by
        have := climb_Cl .here c1; have z := z.2.2.2.2.1; rw [if_neg k] at z; rwa [← z] at this)
      obtain ⟨u, mu, eu⟩ := List.mem_map.1 mq
      have := (nc.args (k1 (List.mem_append_left _ (List.mem_map_of_mem mu))) cq eu).2
      obtain ⟨v, mv, rfl⟩ := List.mem_map.1 mu
      have j := (hk.resolve_left (by omega)); rw [← this] at j
      rcases List.mem_append.1 j with j | j
      · exact List.mem_append_left _ (chunks_mem mv j)
      · exact (nc.ne c0 (List.eq_of_mem_replicate j)).elim
  · exact eb ▸ List.mem_map_of_mem mb
  · exact absurd (nc.args (cy (List.mem_append_right _ (List.mem_map_of_mem mb))) cw eb).1 (by decide)
/-- any word under a tag other than block and wtxid (such as nf) that passes the path is a leaf of the block named by the upper bits -/
theorem path_any {dB dH bs ci} {n : NP W} (nc : NC o.H (zero o) D) (N : nodeCalls o P dB dH bs ⊆ D) (c0 : (t, ci) ∈ D) (c : n.callsB o (o.H t ci) ⊆ D)
    (h : n.okB o (dB + dH) (o.H t ci) (rtB o P dB dH bs) = true) : ∃ b, bs[ofBits ((n.p3.drop dB).map (·.1))]? = some b ∧ o.H t ci ∈ b.flatMap (Mem.leaves o) := by
  simp only [NP.okB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  simp only [NP.callsB, List.append_subset, List.cons_subset] at c
  obtain ⟨⟨⟨⟨cq, cw, _⟩, c1⟩, c2⟩, c3⟩ := c; obtain ⟨⟨hk, l⟩, e⟩ := h
  have tw : Ty o D DomainTagNumber.wb (n.w o (o.H t ci)) := w_tyA t1 t2 c0 cw
  have k2 := climb_Cl .here c2
  have nz := k2.nz nc (by obtain ⟨_, _, m, _, e⟩ := tw; exact e ▸ nc.ne m)
  rw [← List.take_append_drop dB n.p3] at c3 e; rw [climb_app] at e
  simp only [climbCalls, calls_append, tag, List.map_append, List.append_subset, ← climb_eq] at c3
  simp only [nodeCalls, List.append_subset] at N
  obtain ⟨b, q, e⟩ := leaf_at nc (k := dH) (by simp [l]) c3.2 N.1 e ((climb_Cl .here c3.1).nz nc nz)
  have cb : blkCalls o P dB b ⊆ D := fun x k => N.2 (List.mem_flatMap.2 ⟨b, List.mem_of_getElem? q, k⟩)
  obtain ⟨y, r, e2⟩ := leaf_at nc (k := dB) (by simp [l]) c3.1 (fun x k => cb (List.mem_append_left _ k)) e nz
  have m := List.mem_of_getElem? r
  have cy : y.calls o P ⊆ D := fun x k => cb (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, k⟩))
  refine ⟨b, q, List.mem_flatMap.2 ⟨y, m, ?_⟩⟩
  exact low_any t1 t2 nc c0 cq cw c1 c2 hk cy e2
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.path_any
