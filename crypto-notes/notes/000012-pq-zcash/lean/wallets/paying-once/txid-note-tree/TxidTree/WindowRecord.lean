import TxidTree.SparseRoot
import LedgerRules.QuadSlotDuties
/-! The set that the base window rule files for an epoch, read from the members. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {f : U}
def pairsOf (b : List (Mem W)) : List (Nat × W × W) := b.flatMap fun y => y.bodies.flatMap fun x => x.pairs.map (x.x.toNat, ·)
/-- the base view of a block has these pairs -/
theorem view_pairs (b : Blk W) (ms cs) : (b.view o P ms).pairs = pairsOf (.mints cs :: b.map fun k => .stamp (k.map (·.1))) := by
  simp only [Blk.view, pairsOf, Mem.bodies, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.flatMap_map, List.flatten_eq_flatMap, List.flatMap_assoc]; rfl
theorem set_nodup {vs s} (i : Inv o P false vs s) (w) : (setOf P false vs w).Nodup := by
  rw [setOf_eq, setFrom]; refine (List.reverse_perm _).nodup_iff.2 (List.pairwise_filterMap.2 (i.apart.imp fun h y p y' q e => ?_))
  exact h.2 _ (pick_dated P false q) (e ▸ p)
theorem fm_some {α β} {k : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ x ∈ l, k x = some (g x)) → l.filterMap k = l.map g
  | [], _ => rfl
  | x :: r, h => by rw [List.filterMap_cons, h x (by simp), fm_some fun y m => h y (List.mem_cons_of_mem _ m)]; rfl
theorem window {α β} (g : α × Nat → List β) (v : α → List β) (l : List α) (a n : Nat) (h : ∀ y ∈ l.zipIdx, g y = if a ≤ y.2 ∧ y.2 < a + n then v y.1 else []) :
    l.zipIdx.flatMap g = ((l.drop a).take n).flatMap v := by
  have e : l = l.take a ++ ((l.drop a).take n ++ (l.drop a).drop n) := by rw [List.take_append_drop, List.take_append_drop]
  rw [fm_congr h]; clear h
  conv => lhs; rw [e]
  simp only [List.zipIdx_append, List.flatMap_append]
  rw [List.flatMap_eq_nil_iff.2 fun y m => if_neg (by have := List.mem_zipIdx (x := y.1) (i := y.2) m; simp at this; omega),
    (List.flatMap_eq_nil_iff (l := (List.drop n _).zipIdx _)).2 fun y m => if_neg (by have := List.mem_zipIdx (x := y.1) (i := y.2) m; simp at this; omega),
    fm_congr (g := fun y : α × Nat => if a ≤ y.2 ∧ y.2 < a + n then v y.1 else []) (h := fun y => v y.1) fun y m => if_pos (by have := List.mem_zipIdx (x := y.1) (i := y.2) m; simp at this; omega)]
  rw [← List.flatMap_map Prod.fst, List.zipIdx_map_fst]; simp
theorem set_filed (hP : P.Ok) {vs s} (i : Inv o P false vs s) {bs : List (List (Mem W))} (v : vs.map View.pairs = bs.map pairsOf) :
    (setOf P false vs f.toNat).Perm (filedB f ((bs.drop (f.toNat * 2^P.lgE)).take (2^P.lgE))) := by
  let k : Nat × W × W → W := fun g => if g.1 = f.toNat then g.2.1 else g.2.2
  refine (List.reverse_perm _).trans (.of_eq ((window _ (·.pairs.map k) vs (f.toNat * P.E) P.E fun y m => ?_).trans ?_))
  · obtain ⟨y, t⟩ := y
    have b := ep_bounds (P := P) t
    by_cases c : f.toNat * P.E ≤ t ∧ t < f.toNat * P.E + P.E
    · have e : t / P.E = f.toNat := ep_eq c.1 c.2
      refine Eq.trans (fm_some fun g mg => ?_) (if_pos c).symm
      have := fit_idx false hP (i.fit (t, g) (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem mg⟩))
      simp only [e, k] at this ⊢; rcases this with t | t
      · simp [t]
      · simp [t, show g.1 ≠ f.toNat by omega]
    · exact Eq.trans (List.filterMap_eq_nil_iff.2 fun g _ => if_pos ⟨rfl, fun e => c (e ▸ b)⟩) (if_neg c).symm
  · rw [← List.flatMap_map View.pairs (List.map k), List.map_take, List.map_drop, v, ← List.map_drop, ← List.map_take, List.flatMap_map]
    refine fm_congr fun b _ => ?_
    simp only [pairsOf, List.map_flatMap, List.map_map, Function.comp_def, k, UInt64.toNat_inj]; rfl
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.view_pairs
