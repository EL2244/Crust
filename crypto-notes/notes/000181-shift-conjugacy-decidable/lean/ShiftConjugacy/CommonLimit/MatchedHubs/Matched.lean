import ShiftConjugacy.NegativeCoefficients.Hubs.Operations
/-!
# Matched hubs

Two marked hubs match if one becomes the other by polynomial operations that never add a multiple of the hub's row or
column to another one. Such operations are words on the satellites and moves at the hub. They keep the first returns to
the hub, and so leave no multiplier to remove. This file shows that they can be composed and undone.
-/
namespace ShiftConjugacy
open PowerSeries Matrix
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- As a marked matrix, `E` is obtained from `D` by words on the satellites and moves at the hub. -/
def HubRelated (D : Hub ι) (m : Matrix τ (Option ι) Series) (E : Hub ι) (m' : Matrix τ (Option ι) Series) : Prop :=
  ∃ P Q x y, Word polys P ∧ Word polys Q ∧ VectorIn polys x ∧ VectorIn polys y ∧ E = (D.act P Q).hubMove x y ∧
    m * onSatellites Q * hubCol y ≡ m' [ROWS E.mat]

variable {D E F : Hub ι} {x y : ι → Series} {P Q : SeriesMatrix ι} {m m' m'' : Matrix τ (Option ι) Series}

theorem SameModRows.hubRelated (h : m ≡ m' [ROWS D.mat]) : HubRelated D m D m' :=
  ⟨1, 1, 0, 0, .one, .one, .zero, .zero, by simp, by simpa using h⟩

theorem hubRelated_hubMove (D : Hub ι) (m : Matrix τ (Option ι) Series) (hx : VectorIn polys x)
    (hy : VectorIn polys y) : HubRelated D m (D.hubMove x y) (m * hubCol y) :=
  ⟨1, 1, x, y, .one, .one, hx, hy, by simp, .of_eq (by simp)⟩

theorem hubRelated_act (D : Hub ι) (m : Matrix τ (Option ι) Series) (hP : Word polys P) (hQ : Word polys Q) :
    HubRelated D m (D.act P Q) (m * onSatellites Q) := ⟨P, Q, 0, 0, hP, hQ, .zero, .zero, by simp, .of_eq (by simp)⟩

theorem HubRelated.trans (h : HubRelated D m E m') (h' : HubRelated E m' F m'') : HubRelated D m F m'' := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, rfl, c⟩ := h
  obtain ⟨P', Q', x', y', hP', hQ', hx', hy', rfl, c'⟩ := h'
  refine ⟨_, _, _, _, hP'.mul hP, hQ.mul hQ',
    (hx.vecMul hP'.inv.matrixIn).add hx', (hQ'.inv.matrixIn.mulVec hy).add hy',
    by rw [Hub.act_hubMove _ _ _ hP' hQ', Hub.hubMove_hubMove, Hub.act_act],
    .trans (.of_eq ?_) (((c.act hP' Q').hubMove hx' y').trans c')⟩
  rw [mul_hubCol_mul_onSatellites hQ', ← hubCol_mul, ← onSatellites_mul]
  simp only [Matrix.mul_assoc]

theorem HubRelated.symm (h : HubRelated D m E m') : HubRelated E m' D m := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, rfl, c⟩ := h
  have back := (c.symm.hubRelated.trans (hubRelated_hubMove _ _ hx.neg hy.neg)).trans (hubRelated_act _ _ hP.inv hQ.inv)
  rw [Matrix.mul_assoc _ (hubCol y), hubCol_mul] at back
  simpa [Hub.hubMove_hubMove, Hub.act_act, hP.inv_mul, hQ.mul_inv, Matrix.mul_assoc, onSatellites_mul] using back

theorem hubRelated_pad_act (D : Hub ι) (m : Matrix τ ι Series) (hP : Word polys P) (hQ : Word polys Q) (e : ι ↪ κ) :
    HubRelated (D.pad e) (offHub (padCols e m)) ((D.act P Q).pad e) (offHub (padCols e (m * Q))) := by
  rw [Hub.pad_act, ← padCols_mul_pad, ← offHub_mul_onSatellites]
  exact hubRelated_act _ _ (hP.pad e) (hQ.pad e)

/-- The same, after isolated satellites are added, for markings that use only the satellites. -/
def Matched (D : Hub ι) (m : Matrix τ ι Series) (E : Hub κ) (m' : Matrix τ κ Series) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (e : ι ↪ ν) (e' : κ ↪ ν),
    HubRelated (D.pad e) (offHub (padCols e m)) (E.pad e') (offHub (padCols e' m'))

theorem Matched.act {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} {P' Q' : SeriesMatrix κ}
    (h : Matched D m E m') (hP : Word polys P) (hQ : Word polys Q) (hP' : Word polys P') (hQ' : Word polys Q') :
    Matched (D.act P Q) (m * Q) (E.act P' Q') (m' * Q') :=
  let ⟨ν, _, _, e, e', h⟩ := h
  ⟨ν, _, _, e, e', ((hubRelated_pad_act D m hP hQ e).symm.trans h).trans (hubRelated_pad_act E m' hP' hQ' e')⟩

end ShiftConjugacy
