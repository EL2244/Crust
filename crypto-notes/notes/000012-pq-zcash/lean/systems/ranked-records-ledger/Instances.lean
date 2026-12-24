import DeterministicCore
import RankMaps
/-! Closed instances of the stage claim and of a ranked descent system. -/
namespace RankedRecords

open RankedCompiler RankedCompiler.NonvacuityRuns in
/-- The hypotheses of `Sys.stages` hold together in the word-level toy system: level 6 over level 5, which nests level 4.
The child's rank is below the parent's, so stage 0 does not nest, and the unrolling nests at stage 1. -/
theorem claim_instance (g : Fin 3) : s.WF k0 ∧ ∃ y yJ, ∃ t : Wit τ, t.ys () = yJ ∧
    s.DescentConds k0.td y yJ ∧ (∀ g' ∈ s.G g, s.opensD s.dg g' (t.tb g') (t.tp g')) ∧
    (∀ g' ∈ s.G g, t.tb g' = s.Wir g') ∧ Sys.Claim s k0 g yJ (s.clear k0.td t ()) yJ (t.hs ()) ∧
    s.rk k0.td yJ = 1 ∧ s.rk k0.td y = 2 ∧ caseOf y g t = .nest XN := by
  have H := hyp_mk (true, 6) (true, 5) g (Dof 1 XN) rfl rfl (Dof_fit 1 XN)
  have hr : ∀ td, s.rk td ((true, 5) : Yy) = 1 := fun _ => rks _ _
  refine ⟨wf, (true, 6), (true, 5), _, rfl, d_mk 6 5 (by decide) (by decide), H.1.ent, H.2.1,
    Sys.claim_zero wf H.1 H.2.2.2 (H.2.1 g (Sys.g_mem (s := s) (g : τ.Pos))) () rfl, hr _, rks _ _, ?_⟩
  unfold caseOf
  rw [rks]
  show s.unroll (s.trunc 2 k0) 2 _ (1 + 1) 0 _ ((true, 5) : Yy) (Dof 1 XN) = _
  rw [Sys.unroll, hr, if_neg (by omega), if_neg (noViol _ XN rfl XN_fit XN_con _),
    stage0 _ _ g XN rfl XN_fit, if_neg (by rintro (h | h) <;> exact Bool.false_ne_true h)]
  show s.unroll _ 2 _ (0 + 1) _ _ ((true, 4) : Yy) _ = _
  rw [Sys.unroll, if_pos (by rw [rks]; decide)]

open RankDescent in
/-- The public counter with three ranks. -/
def counter3 : Desc (Unit × Fin (2 ^ 3)) Unit 1 3 := triv.pub 3 (by decide)

open RankDescent in
/-- A path of six bad merges, the most that `Desc.path_len` allows for three ranks. -/
theorem counter3_path : ∃ f : ℕ → Unit × Fin (2 ^ 3), (∀ i < 6, counter3.Step (f i) (f (i + 1))) ∧ 6 + 2 = 2 ^ 3 :=
  (path_len_tight 3 (by decide)).imp fun _ h => ⟨h, rfl⟩

end RankedRecords

#print axioms RankedRecords.claim_instance
#print axioms RankedRecords.counter3_path
