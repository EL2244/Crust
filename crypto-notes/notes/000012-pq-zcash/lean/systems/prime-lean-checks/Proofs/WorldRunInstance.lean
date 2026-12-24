import Proofs.FarKernel
import Proofs.OneOpening
import Proofs.BundlePage
import Proofs.ArchiveHistoryLaws
/-! The structure of a run of world, on the run of three epochs at the real parameters, with the toy hash. -/
namespace PrimeDesign
/-- The run has pages: one with a transparent input, and one that spends a named note at least two epochs after it was filed. -/
theorem ctx_met : ∃ E C N r Bk P, Ctx .real E C N r Bk P ∧ (∃ g ∈ P, g.b.eff.ins ≠ []) ∧
    ∃ x ∈ r.looks, 0 < x.o.v ∧ x.filed .real r ∧ ∃ g ∈ P, x.hit g.b ∧ x.e0 + 2 ≤ Cfg.real.ep g.ht := by
  obtain ⟨E, acc, bs, D, N, r, v, ss, o, hw, hx, n1, n2, -, -, ⟨b, hb, hi, -⟩, -, ⟨x, mx, a, -, -, -, xv, xf, b', hb', xh, xe⟩, -⟩ := KernelDemo.farRun.1
  obtain ⟨Bk, P, X⟩ := ctx_of (histFile_ok _ real_ok.1) (step_ok _ _ real_ok.1) (good_of n1 n2) (ok_self hw) hx
  obtain ⟨g, hg, rfl⟩ := X.page hb
  obtain ⟨g', hg', rfl⟩ := X.page hb'
  exact ⟨E, _, N, r, Bk, P, X, ⟨g, hg, hi⟩, x, mx, xv, xf, g', hg', xh, xe⟩
end PrimeDesign
#print axioms PrimeDesign.ctx_met
