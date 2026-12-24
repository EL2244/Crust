import SignedFloor.FloorReader
/-! The premise lay of place holds of the node's chains: a block lists the leaves of its bodies in order, then its mints. -/
namespace LedgerRules.Safe.Fam
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {lk : Nat → Look W}
theorem lay_of : ∀ (ch : List (Blk W × List (Mt W))) j, j < ch.length → ∃ ms : List (Mt W), ms ⊆ mints ch ∧
    (leavesM (ch.map (mb o)))[j]? = some (((F.mkZ lk ch).filter (·.t == j)).flatMap (·.b.leaves) ++ ms.map (mintCm o))
  | [], _, h => nomatch h
  | l :: r, j, h => by
    have e : leavesM ((l :: r).map (mb o)) = leavesM (r.map (mb o)) ++ [l.1.leaves ++ l.2.map (mintCm o)] := by simp [leavesM, mb]
    have n : (leavesM (r.map (mb o))).length = r.length := by simp [leavesM]
    rw [e, mkZ, filter_append]
    by_cases q : j < r.length
    · obtain ⟨ms, a, b⟩ := lay_of r j q
      refine ⟨ms, fun _ m => by simp only [mints, reverse_cons, flatMap_append]; exact mem_append_left _ (a m), ?_⟩
      rw [getElem?_append_left (n ▸ q), b, filter_eq_nil_iff (l := blkZ ..) |>.2 fun z m => by simp [blkZ_t m]; omega, append_nil]
    · obtain rfl : j = r.length := by simp at h; omega
      refine ⟨l.2, fun _ m => by simp only [mints, reverse_cons, flatMap_append]; exact mem_append_right _ (by simpa using m), ?_⟩
      rw [getElem?_append_right (by omega), n, Nat.sub_self, filter_eq_nil_iff (l := F.mkZ lk r) |>.2 fun z m => by have := mkZ_t m; simp; omega,
        filter_eq_self.2 fun z m => by simp [blkZ_t m], nil_append, blkZ, flatMap_map]; rfl
end LedgerRules.Safe.Fam
#print axioms LedgerRules.Safe.Fam.lay_of
