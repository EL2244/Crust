import ShiftConjugacy.NegativeCoefficients
import ShiftConjugacy.CommonLimit
import ShiftConjugacy.Reduction.Stabilizer
/-!
# Making space around two matched hubs

Two hubs that are related by words on the satellites have the same first returns, and the paths among the satellites
converge for one if they do for the other. With enough isolated satellites added, safe steps join the two, and put each
orbit on a vertex of its own.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter WordGroups Signed Walks
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D E : Hub ι}
  {m m' : Matrix τ (Option ι) Series} {o : ℕ → ℕ} {q : ℕ} {c : ℝ} {f : Series}

theorem padCols_optionMap_twice {μ : Type} [Fintype μ] [DecidableEq μ] (e : ι ↪ κ) (g : κ ↪ μ)
    (m : Matrix τ ι Series) :
    padCols g.optionMap (padCols e.optionMap (offHub m)) = padCols (e.trans g).optionMap (offHub m) := by
  rw [padCols_offHub, padCols_offHub, padCols_offHub, padCols_padCols]

theorem HubRelated.enlarge (h : HubRelated D m E m') (g : ι ↪ κ) :
    HubRelated (D.pad g) (padCols g.optionMap m) (E.pad g) (padCols g.optionMap m') := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, e, marks⟩ := h
  refine ⟨_, _, _, _, hP.pad g, hQ.pad g, hx.padVec g, hy.padVec g, by rw [e, Hub.pad_hubMove, Hub.pad_act], ?_⟩
  have satellites : onSatellites (pad g Q) = pad g.optionMap (onSatellites Q) := by
    simp only [onSatellites, pad_bordered, padVec, mulVec_zero]
  rw [satellites, padCols_mul_pad, padCols_mul_hubCol, Hub.mat_pad]
  exact marks.pad g.optionMap

theorem HubRelated.exists_words (h : HubRelated D m E m') : ∃ P Q, Word polys P ∧ Word polys Q ∧ E.W = P * D.W * Q := by
  obtain ⟨P, Q, x, y, hP, hQ, -, -, rfl, -⟩ := h
  exact ⟨P, Q, hP, hQ, by simp only [Hub.hubMove, Hub.act]⟩

theorem Matched.same_firstReturns {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} (h : Matched D m E m')
    (hD : Plain D.W) (hE : Plain E.W) : E.firstReturns = D.firstReturns := by
  obtain ⟨ν, _, _, e, e', P, Q, x, y, hP, hQ, -, -, related, -⟩ := h
  have unit : IsUnit ((D.pad e).act P Q).W.det := by
    simp only [Hub.act, Hub.pad_W, det_mul, hP.det, hQ.det, one_mul, mul_one]; exact (hD.pad e).acyclic.unit
  rw [← Hub.firstReturns_pad hE.acyclic.unit e', related, Hub.firstReturns_hubMove unit, Hub.firstReturns_act hP hQ,
    Hub.firstReturns_pad hD.acyclic.unit]

variable [Radius]

theorem MatrixIn.inv_of_words {W P Q : SeriesMatrix ι} (h : MatrixIn 𝒪 W⁻¹) (hP : Word polys P) (hQ : Word polys Q) :
    MatrixIn 𝒪 (P * W * Q)⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; exact hQ.inv.matrixIn.to𝒪.mul (h.mul hP.inv.matrixIn.to𝒪)

theorem Matched.paths_converge {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} (h : Matched D m E m')
    (hD : Plain D.W) (hE : Plain E.W) (converges : MatrixIn 𝒪 D.W⁻¹) : MatrixIn 𝒪 E.W⁻¹ := fun i j => by
  obtain ⟨ν, _, _, e, e', related⟩ := h
  obtain ⟨P, Q, hP, hQ, words⟩ := related.exists_words
  rw [Hub.pad_W, Hub.pad_W] at words
  rw [← pad_apply e' E.W⁻¹, ← pad_inv hE.acyclic.unit, words]
  exact MatrixIn.inv_of_words (by rw [pad_inv hD.acyclic.unit]; exact converges.pad e) hP hQ _ _

/-- A marked hub over ℤ[t] with first returns `f`, whose satellites form a graph with paths of finite norm. -/
structure AdmissibleHub (f : Series) (D : Hub ι) (mark : Matrix τ (Option ι) Series) : Prop where
  firstReturns : D.firstReturns = f
  polynomial : D.IsPolynomial
  mark_polys : MatrixIn polys mark
  plain : Plain D.W
  converges : MatrixIn 𝒪 D.W⁻¹

theorem AdmissibleHub.frame (h : AdmissibleHub f D m) : Frame D.W :=
  ⟨h.plain.polys.to𝒪, h.plain.nonneg, h.plain.acyclic, h.converges⟩

theorem AdmissibleHub.enlarge (h : AdmissibleHub f D m) (g : ι ↪ κ) :
    AdmissibleHub f (D.pad g) (padCols g.optionMap m) where
  firstReturns := (Hub.firstReturns_pad h.plain.acyclic.unit g).trans h.firstReturns
  polynomial := h.polynomial.pad g
  mark_polys := h.mark_polys.padCols _
  plain := by rw [Hub.pad_W]; exact h.plain.pad g
  converges := by rw [Hub.pad_W, pad_inv h.plain.acyclic.unit]; exact h.converges.pad g

/-- Safe steps on the satellites do not change whether the class χ has a given value. -/
theorem AdmissibleHub.kept (h : AdmissibleHub f D m) (room : Room f) (target : Set (Marked τ)) :
    KeptBySafeSteps room.c D.W fun P Q => signedClass room (D.act P Q) (m * onSatellites Q) = target :=
  class_kept room h.polynomial h.firstReturns h.mark_polys target

/-- Safe steps from W can single out an orbit of each length `d` with `0 < o d`, and two of them if `2 ≤ o d` and
`d ≤ q`. -/
structure OrbitsWithinReach (c : ℝ) (W : SeriesMatrix ι) (o : ℕ → ℕ) (q : ℕ) : Prop where
  one : ∀ d, 1 ≤ d → 0 < o d → HasOrbit c W d
  two : ∀ d, 1 ≤ d → d ≤ q → 2 ≤ o d → HasTwoOrbits c W d

/-- **Enough isolated satellites make space for all the walks**, and leave a vertex `z` to spare. -/
theorem HubRelated.exists_space (h : HubRelated D m E m') (hD : AdmissibleHub f D m) (hE : Plain E.W) (hc : 0 < c)
    (holds : HoldsOrbits D.W o q) : ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (g : ι ↪ ν) (z : ν),
      ThreeIndices ν ∧ IsolatedVertex (D.pad g).W z ∧ SafeWalk c (D.pad g).W (E.pad g).W ∧
      OrbitsWithinReach c (D.pad g).W o q := by
  obtain ⟨P, Q, hP, hQ, words⟩ := h.exists_words
  have ⟨_, v, _⟩ := holds
  obtain ⟨s, three, walk, one, two⟩ := ((eventually_ge_atTop 3).and <|
    (satellites_joined hc hP hQ hD.plain (words ▸ hE) hD.converges v).and
      (orbits_are_reached hc hD.plain hD.converges holds)).exists
  simp only [Hub.pad_W, words]
  refine ⟨ι ⊕ Fin s, inferInstance, inferInstance, .inl, .inr ⟨0, by omega⟩,
    ⟨ENat.exists_ne_ne_of_three_le (by rw [ENat.card_eq_coe_fintype_card]; norm_cast; simp; omega)⟩,
    fun i => ?_, walk, one, two⟩
  exact ⟨pad_out_left .inl D.W (fun _ => Sum.inl_ne_inr) i, pad_out_right .inl D.W (fun _ => Sum.inl_ne_inr) i⟩

end ShiftConjugacy
