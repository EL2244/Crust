import Proof.Program.Stands
import Proof.Program.Derive
import Proof.Claims.Sums
import Spec.Distance
import Spec.Points
import Spec.Baselines
/-! # The total branch, and the sum of two -/
namespace HashToGroup.Program
open Standards HashToGroup Code Baseline
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}

theorem total_begin {a t v x y} (h : S.D .total_begin [a] [t, v, x, y]) :
    t.f = half a.b ∧ v.f = t.f ^ 2 ∧ x.f = X0 E + ETA E * t.f ^ 2 ∧ y.f = g E x.f := by
  prog S.common h [S.prims, abscissa]
  simp only [*, and_self]

theorem total_end {t v x y r a b c} (h : S.D .total_end [t, v, x, y, r] [a, b, c]) {u}
    (e : t.f = u ∧ v.f = t.f ^ 2 ∧ x.f = X0 E + ETA E * t.f ^ 2 ∧ y.f = g E x.f) (hr : r.f = (SQRT y.f).2) :
    (a.f, b.f, c.f) = TOTAL E u := by
  prog S.common h [S.prims, is_root, cneg, assemble]
  obtain ⟨rfl, _, _, _⟩ := e
  simp only [*, TOTAL, SQRT]
  cases decide ((g E (X0 E + ETA E * (ρ 0).f ^ 2) ^ ((p + 1) / 4)) ^ 2 = g E (X0 E + ETA E * (ρ 0).f ^ 2)) <;> rfl

theorem total_branch {a x y z} (h : S.D .total_branch [a] [x, y, z]) : (x.f, y.f, z.f) = TOTAL E (half a.b) := by
  prog S.common h [total_begin, pow_p1d4, total_end]
  exact h6 h1 h5

variable [A : Admissible E]
attribute [local instance] Admissible.oddOrder

theorem total_lands (t : GF p) : Lands E (TOTAL E t) (affine (TOTAL E t)) := by
  have h := represents_iff.1 (Claim.Sums.total_branch E t).1
  exact Stands.affine h ▸ ⟨h, (totalBranch E t).2⟩

theorem total_twice {a b x y z} (h : S.D .total_twice [a, b] [x, y, z]) :
    Lands E (x.f, y.f, z.f) (totalTwice E (half a.b) (half b.b)) := by
  prog S.common h [total_begin, pow2_p1d4, total_end]
  refine .add h18 ?_ ?_ <;> simp only [h12 h2 h10.1, h15 h6 h10.2, total_lands]

theorem total_twice_serial {a b x y z} (h : S.D .total_twice_serial [a, b] [x, y, z]) :
    Lands E (x.f, y.f, z.f) (totalTwice E (half a.b) (half b.b)) := by
  prog S.common h [total_branch]
  refine .add h8 ?_ ?_ <;> simp only [h2, h5, total_lands]

end HashToGroup.Program
