import ThreeXors.IndependentFactors.Shifts.Reduction.DataOfErrorTerms
import ThreeXors.IndependentFactors.Shifts.Reduction.NoiseProductsOfBatches
import ThreeXors.IndependentFactors.Shifts.Reduction.TagsOfWires

/-! # Planted tables fit into the main cofactors (Lemma 26.47)

A planted table is a known factor times the value of at most one wire, which is a tree wire or a gate that decrypts a
leaf of a tree. If the values of the wires are blind to their windows, then the planted table is blind to the window of
its cofactor index (`hat_mem`), and so lies in the space of the main cofactor. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- The tree wires, and the gates that decrypt leaves of trees. -/
def Wire.OfTree {T : Setting} : Wire T → Prop
  | .node .. | .leaf (.tree ..) | .slot (.tree ..) .. => True
  | _ => False

namespace Engine
variable {S : Engine}

/-- A planting whose unknown is a junta is a valid item. -/
theorem isItem_of_planting {u : S.Us} (ty) (y : S.Tgs u) {a} (K : S.Cores (S.plane u.1 ty) a) {s} (h : y.1.2 = .sel s) :
    S.IsItem ⟨S.name u.1 ty y.1, a, K.1, s⟩ := by
  have pay : S.IsPay _ _ _ (.sel s) := h ▸ y.2.pay
  have stage : IsStage .inp u.1.level := pay.1 ▸ u.2.stage
  exact ⟨isName_name ty y.2, ⟨pay.1, stage⟩, K.2, pay.2, congrArg S.nm.pay h⟩

namespace Pl
variable (x : S.Pl) {g : Wire S.toSetting}

/-- The cofactor index of a planting belongs to the noise design. -/
theorem isLeg : S.A.IsLeg x.leg :=
  let ⟨_, ty, y, a, K⟩ := x
  ⟨isName_name ty y.2, K.2.core, S.tagOf_unknownTag y.2.pay a, fun _ => (y.2.tagged a).1.2⟩

/-- A planted wire is valid. -/
theorem isWire (h : x.wire = some g) : S.IsWire g := by
  obtain ⟨u, ty, y, a, K⟩ := x
  simp only [wire] at h
  split at h
  next g' e => exact ((show S.IsPay _ _ _ (.pair g') from e ▸ y.2.pay) a).2 g h |>.1
  next s e =>
    cases h
    exact (isItem_of_planting ty y K e).isWire (Nat.zero_le _)

/-- A planted wire is a tree wire or a gate that decrypts a leaf of a tree. -/
theorem ofTree (h : x.wire = some g) : g.OfTree := by
  obtain ⟨u, ty, y, a, K⟩ := x
  simp only [wire] at h
  split at h
  next g' e =>
    have side : S.OnSide u.1.chain a (some g) := h ▸ ((show S.IsPay _ _ _ (.pair g') from e ▸ y.2.pay) a).1
    generalize u.1.chain = f at side
    cases f with
    | gate =>
      obtain ⟨⟨⟩⟩ | ⟨i, β, b, n, w, ⟨⟩⟩ := side
      trivial
    | tree =>
      obtain ⟨-, ⟨⟩⟩ | ⟨_, i, β, c, ⟨⟩, tree, -⟩ := side
      rcases g with _ | (_ | _ | _) | _ <;> cases tree <;> trivial
    | _ => exact side.elim
  next s e =>
    cases h
    unfold treeWire
    split_ifs <;> trivial

/-- The window of the cofactor index lies in that of the planted wire. This is what the tags are for. -/
theorem legSet_subset : S.A.cofactorWindow x.leg ⊆ x.wire.elim univ S.wireWin := by
  obtain ⟨u, ty, ⟨⟨Y, g | s⟩, hy⟩, a, K⟩ := x
  · change _ ⊆ (g a).elim univ S.wireWin
    refine Datum.leg_subset (S.unknownTag_subset hy.pay a) fun Y' e => ?_
    obtain rfl : Y = .state Y' := e
    have : _ ⊆ (g false).elim univ S.wireWin ∩ (g true).elim univ S.wireWin := hy.car.2.2
    cases a
    exacts [this.trans inter_subset_left, this.trans inter_subset_right]
  · change _ ⊆ S.wireWin (treeWire ⟨S.name u.1 ty (Y, .sel s), a, K.1, s⟩ [])
    rw [Ledger.wireWin_treeWire]
    exact Sys.cofactorWindow_subset_untagged.trans subset_union_left

/-- The known factor of a planted table is blind to the window of its cofactor index. -/
theorem factor_mem (k : S.FKey) : S.ev k x.factor ∈ Bl (S.A.cofactorWindow x.leg) := by
  obtain ⟨u, ty, y, a, K⟩ := x
  simp only [factor]
  split_ifs
  · exact map_one (S.ev k) ▸ one_mem_Bl
  · exact Bl.mono (S.ev_ex_mem k _ _) (Sys.cofactorWindow_subset_untagged.trans subset_union_left)

/-- A planted table is blind to the window of its cofactor index. -/
theorem hat_mem (k : S.FKey) {val : Wire S.toSetting → S.Tb} (hval : ∀ g, S.IsWire g → val g ∈ Bl (S.wireWin g)) :
    x.wire.elim 1 val * S.ev k x.factor ∈ Bl (S.A.cofactorWindow x.leg) := by
  refine Bl.mul ?_ (x.factor_mem k)
  have := x.legSet_subset
  cases e : x.wire with
  | none => exact one_mem_Bl
  | some g => exact Bl.mono (hval g (x.isWire e)) (by simpa [e] using this)

end Pl

end Engine

end Pke.IndependentFactors.Shift
