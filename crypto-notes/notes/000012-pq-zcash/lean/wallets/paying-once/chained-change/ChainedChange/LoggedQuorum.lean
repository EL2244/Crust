import ChainedChange.KeyedLines
/-! The log premise for a threshold account. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {D : List (Call W)}
/-- for a quorum: fewer than max(1, t) places are lax, and the keys of the others sign only at logged presses (Q m: the right side of KLog.sig) -/
theorem logged_quorum {d alg Ver au} {Q : W → Prop} {g : Quo W} (pc : polQ o d alg g ⊆ D) (e : g.au o d alg = au) (lax : List Nat)
    (few : lax.length < max 1 g.t.toNat) (hon : ∀ i k m, i ∉ lax → g.ks[i]? = some k → Ver (k.1, m) → Q m)
    (m) (s : SgQ o d alg Ver D (au, m)) : Q m := by
  obtain ⟨u, n, z, t, h⟩ := s g pc e
  refine Classical.byContradiction fun no => ?_
  have := (subperm_of_subset n fun i mi => Classical.byContradiction fun q => let ⟨k, a, b⟩ := h i mi; no (hon i k m q a b)).length_le
  have := length_pos_iff.2 z; omega
end LedgerRules.Safe
#print axioms LedgerRules.Safe.logged_quorum
