import MaskedHiding.SmallCaseDefs
import MaskedHiding.QueryClosure
/-! A quantum query that is measured at once returns the table's answer, and counts as one round of one query. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem QAdv.val_read {Pt Val Rq Rc Out σ : Type} [Fintype Val] [i : DecidableEq Val] (rd : σ → Pt → Val) (tick O) (f : Out → σ → ℝ) (b : Val) (p : Pt)
    (k : Val → QAdv Val Pt Val Rq Rc Out) (s) : (QAdv.read b p k).val rd tick O f s (EuclideanSpace.single b 1)
      = (k (rd s p)).val rd tick O f (tick s (some 1)) (EuclideanSpace.single (rd s p) 1) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  have u : (swapQry b p).U (rd s) (EuclideanSpace.single b 1) = EuclideanSpace.single (rd s p) 1 := by
    simp [Qry.U, swapQry]
  simp only [QAdv.read, QAdv.val, u]
  rw [Equiv.sum_comp (Fintype.equivFin Val).symm fun a => (k a).val rd tick O f _ (onBasis a _), sum_eq_single (rd s p)]
  · simp [onBasis, swapQry]
  · intro a _ n; simpa [onBasis, n] using val_zero2 rd tick O f (k a) _
  · simp

theorem QAdv.total_read {Pt Val Rq Rc Out : Type} [Fintype Val] (b : Val) (p : Pt) {k : Val → QAdv Val Pt Val Rq Rc Out} {d T C N : ℕ}
    (h : ∀ y, (k y).Total d T C N) : (QAdv.read b p k).Total (d + 1) (T + 1) C N := ⟨d, T, (if_pos trivial).le, (if_pos trivial).le, fun _ => h _⟩

end MaskedHiding
