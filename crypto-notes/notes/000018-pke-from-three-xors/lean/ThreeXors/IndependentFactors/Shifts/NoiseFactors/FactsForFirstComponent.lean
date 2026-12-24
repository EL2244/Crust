import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CodesForGadgets
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.RemaindersInBaseSpaces

/-! # What the first component uses

The reduction for the first component (Section 26) shares the tables f_g with the noise factors and supplies their link
tables. It needs to know that the setting of a noise design is good (`Data.good`), how the link tables occur in H_g
(`Print.H_eq`), and which helper indices they have (`pCell`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Noise Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X]

/-- Lemma 25.13(c): H_g is its masks plus the link tables, each multiplied by its selector. -/
theorem Print.H_eq {T : Setting X} {s : ℕ} {ε : ℝ} (m : Print T s ε) (k c g) : m.H k c g = m.maskH k g +
    (∑ v with T.nameFrame (.inl v) = g, ∑ lam, Setting.bit c v • m.root k (.inl (v, lam)) +
      ∑ u with T.nameFrame (.inr u) = g, ∑ lam, m.root k (.inr (u, lam, c u.2))) := by
  simp only [Print.H, Finset.sum_filter, Fintype.sum_sum_type]
  rfl

variable {w : World Nd C X} {N : Sys w}

omit [Fintype Nd] in
/-- The space S of this section is the space S of a noise design on the other sheet. -/
theorem S_eq_outputs {A : Sys w} (h : A.me = !N.me) : A.chart.S = Data.outputs N := by
  rw [Data.outputs, ← h]
  refine le_antisymm (Sys.space_le.2 fun o ho => ?_) (iSup₂_le fun φ hφ => ?_)
  · cases o
    case atom φ => exact le_iSup₂_of_le (f := fun φ (_ : w.ground.Terminal A.me φ) => Bl (w.real φ)) φ ho le_rfl
    all_goals exact ho.elim
  · exact Sys.Bl_le_space (N := A) (s := .S) (o := .atom φ) hφ subset_rfl

namespace Data
variable (D : Data N) {S : Keys.Sub X}

/-- An edge numbering, good factor tools and a good naming give a good setting. -/
theorem good {τ : Tools w.σ} {ν : D.Names (outputs N) τ.lam} (num : D.Numbered) (hτ : τ.Good N.me) (hν : ν.Good) :
    (D.coding τ ν).setting.Good :=
  (D.coding_good num hτ hν).setting (D.geo_good num)

/-- The helper index of a link. -/
noncomputable def pCell : (D.geo S).PRoot → HelperIndex w.p Nd C :=
  Sum.elim (fun x => helperIndexOf N (D.helperNameOf (.inl x.1)) x.2)
    fun x => helperIndexOf N (D.helperNameOf (.inr x.1)) x.2.1

/-- The window of a link is the window w₀ of its helper index. -/
theorem pWin_eq (r : (D.geo S).PRoot) : (D.geo S).pWin r = N.helperWindow (D.pCell r) false := by
  cases r <;> rfl

/-- The helper index of a link belongs to the design. -/
theorem isHCell_pCell (num : D.Numbered) (r : (D.geo S).PRoot) : N.IsHelperIndex (D.pCell r) := by
  cases r <;> exact isHelperIndex_helperIndexOf (D.isHName_helperNameOf num _) _

end Data

end Pke.IndependentFactors.Lane
