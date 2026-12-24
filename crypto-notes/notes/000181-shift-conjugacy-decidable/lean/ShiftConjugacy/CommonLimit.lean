import ShiftConjugacy.PolynomialGraphs
import ShiftConjugacy.CommonLimit.MatchedHubs.LongPaths
import ShiftConjugacy.CommonLimit.Radius
import ShiftConjugacy.CommonLimit.Walk.Meeting
import ShiftConjugacy.CommonLimit.Walk.SingleLoops
/-!
# Bringing the two shifts together (in place of Section 8)

**Here the formal proof leaves the printed one.** The paper brings both presentations to a common star, using only the
determinant. The given equivalence then moves the hub, and leaves a real multiplier that has to be removed. We use the
equivalence from the start, to choose two hubs that it does not move. There are no stars or limit graphs, and there is
no multiplier.

1. Each graph is given a first hub, a vertex without which it is still rich (`first_hub`).
2. The equivalence is positive, so some non-empty sets of paths in the two graphs correspond under it
   (`corresponding_vectors`). A new hub is put in the middle of each set. The equivalence then acts only on the other
   vertices, the satellites (`matched_hubs`).
3. The satellites have smaller entropy than the whole graph. So at a suitable radius their matrix W is invertible
   over 𝒪, while the first returns to the hub have norm greater than 1 (`exists_radius`).
4. Row operations over 𝒪 bring the two satellite matrices to diagonal forms with the same short loops. What is left is
   near I, and a small word joins the two sides (`satellites_joined`).
5. On the way, each orbit that we may want to rotate appears as a single loop (`orbits_are_reached`).
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-! ## Matched hubs -/

section
variable {N : SeriesMatrix ι} {M : SeriesMatrix κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} {e : ι ↪ ν}
  {e' : κ ↪ ν} {P Q Φ : SeriesMatrix ν}

/-- Let M = P N Q and Φ = Q⁻¹ N⁻¹ = M⁻¹ P. Cut the row o' and the column o of Φ at the same time K. The resulting
vectors differ from a row of Q⁻¹ and a column of P by moves at the hub. Each move adds the same loops to the hub, namely
the entry of Φ at which the row and the column cross, so the loops cancel. -/
theorem vectorsCorrespond_of_cut {o : ι} {o' : κ} {K : ℕ} {u : ι → Series} {v : κ → Series} (hP : Word polys P)
    (hQ : Word polys Q) (eq : pad e' M = P * pad e N * Q) (marks : padCols e m * Q ≡ padCols e' m' [ROWS pad e' M])
    (row : padVec e u = Q⁻¹ (e' o') - truncateVec K (Φ (e' o')) ᵥ* pad e N)
    (col : padVec e' v = Pᵀ (e o) - truncateVec K (Φᵀ (e o)) ᵥ* pad e' Mᵀ) :
    VectorsCorrespond ⟨0, u, Pi.single o 1, N⟩ m ⟨0, Pi.single o' 1, v, M⟩ m' := by
  rw [pad_transpose, vecMul_transpose, eq] at col
  let D : Hub ν := ⟨-truncate K (Φ (e' o') (e o)), Q⁻¹ (e' o'), Pi.single (e o) 1, pad e N⟩
  have left : Hub.pad ⟨0, u, Pi.single o 1, N⟩ e = D.hubMove (truncateVec K (Φ (e' o'))) 0 := by
    simp [Hub.pad, Hub.hubMove, D, row, padVec_single, truncateVec]
  have right : Hub.pad ⟨0, Pi.single o' 1, v, M⟩ e' = (D.act P Q).hubMove 0 (truncateVec K (Φᵀ (e o))) := by
    have exits : Q⁻¹ (e' o') ᵥ* Q = Pi.single (e' o') 1 := by
      rw [← mul_apply_eq_vecMul, hQ.inv_mul]; exact funext fun _ => one_eq_pi_single
    have entrances : P *ᵥ Pi.single (e o) 1 = Pᵀ (e o) := mulVec_single_one _ _
    simp only [Hub.act, D, exits, entrances]
    simp [Hub.pad, Hub.hubMove, col, eq, padVec_single, truncateVec]
  exact ⟨ν, ‹_›, ‹_›, e, e', P, Q, _, _, hP, hQ, ((truncateVec_polys K (Φ (e' o'))).vecMul hP.inv.matrixIn).neg,
    truncateVec_polys K (Φᵀ (e o)),
    by rw [left, right, Hub.act_hubMove _ _ _ hP hQ, Hub.hubMove_hubMove, add_neg_cancel, mulVec_zero, zero_add],
    by rwa [Hub.pad_W]⟩

/-- **Under an order isomorphism, some paths from a vertex o of N correspond to some paths to a vertex o' of M.** The
matrix Φ is non-negative in large degrees, so its row and its column give non-negative vectors if they are cut late. -/
theorem corresponding_vectors [Fintype τ] (hN : Rich N) (hM : Rich M) (coneN : GeneratesCone N m)
    (coneM : GeneratesCone M m') (h : RelatedByWords N m M m') (o : ι) (o' : κ) :
    ∃ u v, PosVec u ∧ PosVec v ∧ VectorsCorrespond ⟨0, u, Pi.single o 1, N⟩ m ⟨0, Pi.single o' 1, v, M⟩ m' := by
  obtain ⟨ν, _, _, e, e', P, Q, hP, hQ, eq, marks⟩ := h
  have late := eventually_nonneg hN.toPlain coneN coneM hP hQ eq marks
  generalize hΦ : Q⁻¹ * (pad e N)⁻¹ = Φ at late
  have unit := (hN.acyclic.pad e).unit
  have rows : Φ * pad e N = Q⁻¹ := by rw [← hΦ, nonsing_inv_mul_cancel_right _ _ unit]
  have cols : Φᵀ * pad e' Mᵀ = Pᵀ := by
    rw [pad_transpose, ← transpose_mul, eq, ← hΦ, mul_assoc, mul_nonsing_inv_cancel_left _ _ hQ.unit,
      mul_nonsing_inv_cancel_right _ _ unit]
  -- Neither the row nor the column is polynomial, because M⁻¹ = Φ P⁻¹ and N⁻¹ = Q Φ count infinitely many paths.
  have row_infinite : ¬ VectorIn polys (Φ (e' o')) := fun h => (hM.grows o' o').not_mem_polys <| by
    rw [← pad_apply e' M⁻¹, ← pad_inv hM.acyclic.unit, eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc, hΦ]
    exact h.vecMul hP.inv.matrixIn _
  have col_infinite : ¬ VectorIn polys (Φᵀ (e o)) := fun h => (hN.grows o o).not_mem_polys <| by
    rw [← pad_apply e N⁻¹, ← pad_inv hN.acyclic.unit, ← mul_nonsing_inv_cancel_left Q (pad e N)⁻¹ hQ.unit, hΦ]
    exact hQ.matrixIn.mulVec h _
  have cutRow := late_front hN.toPlain e (ξ := Φ (e' o')) (congrFun rows (e' o')) (hQ.inv.matrixIn _)
    (fun _ => late o' _) row_infinite
  have cutCol := late_front hM.toPlain.transpose e' (ξ := Φᵀ (e o)) (congrFun cols (e o)) (hP.matrixIn.transpose _)
    (fun i => late i _) col_infinite
  obtain ⟨K, ⟨u, hu, row⟩, v, hv, col⟩ := (cutRow.and cutCol).exists
  exact ⟨u, v, hu, hv, vectorsCorrespond_of_cut hP hQ eq marks row col⟩

end

/-- **New hubs in the middle of corresponding long paths are rich, and they match.** The paths leave the first hub of
`D` and arrive at the first hub of `E`, so the construction for `E` is the transpose of that for `D`. -/
theorem second_hubs {D : Hub ι} {E : Hub κ} {m : Matrix τ (Option ι) Series} {m' : Matrix τ (Option κ) Series}
    {u : Option ι → Series} {v : Option κ → Series} {o : ℕ → ℕ} (hD : RichHub D) (hE : RichHub E) (hu : PosVec u)
    (hv : PosVec v) (hm : MatrixIn polys m)
    (correspond : VectorsCorrespond ⟨0, u, Pi.single none 1, D.mat⟩ m ⟨0, Pi.single none 1, v, E.mat⟩ m')
    (counts : ∀ n, CountsOrbits (periodicPoints D.mat) o n) (q : ℕ) :
    ∃ (D' : Hub (Option ι)) (E' : Hub (Option κ)) (n : Matrix τ (Option ι) Series) (n' : Matrix τ (Option κ) Series),
      RichHub D' ∧ RichHub E' ∧ Chain D.mat m D'.mat (offHub n) ∧ Chain E.mat m' E'.mat (offHub n') ∧
      Matched D' n E' n' ∧ HoldsOrbits D'.W o q := by
  obtain ⟨L, ⟨x, _, hx, moveX, rfl, richD, holds⟩, y, _, hy, moveY, rfl, flipped, -⟩ :=
    ((hD.insertHub_rich hu q).and (hE.flip.insertHub_rich hv q)).exists
  have richE : RichHub ((insertHub (X ^ L) ⟨0, Pi.single none 1, v, E.mat⟩).act 1 (1 + yᵀ)) := by
    have := flipped.flip
    rwa [Hub.flip_act, insertHub_flip, Hub.mat_flip, transpose_add, transpose_one] at this
  have matched := correspond.matched (pow_mem X_mem_polys L)
    ⟨zero_mem _, hu.mem, (posVec_single _).mem, hD.presentation.polys⟩ hm rfl rfl
  exact ⟨_, _, _, _, richD, richE,
    chain_insertHub hD.presentation ⟨x, hx, moveX, .inl (by simp [add_mul])⟩ richD.toPlainHub m,
    chain_insertHub hE.presentation ⟨yᵀ, hy.transpose, moveY.transpose, .inr (by simp [mul_add])⟩ richE.toPlainHub m',
    matched.act (moveX.word hx) .one .one (moveY.transpose.word hy.transpose), holds o counts⟩

/-- **Chains lead from both graphs to rich hubs that match**, and the satellites hold the orbits. -/
theorem matched_hubs {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} (hA : Mixing A) (hB : Mixing B)
    (hR : IsPositiveEquivalence A B R) (q : ℕ) :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ') (_ : DecidableEq κ')
      (D : Hub ι') (E : Hub κ') (m : Matrix ι ι' Series) (m' : Matrix ι κ' Series), RichHub D ∧ RichHub E ∧
      Chain (presentationOf A) 1 D.mat (offHub m) ∧ Chain (presentationOf B) (toSeries R) E.mat (offHub m') ∧
      Matched D m E m' ∧ HoldsOrbits D.W (orbits A) q := by
  have := hA.nonempty; have := hB.nonempty
  obtain ⟨ι', _, _, D, hD, joinedD⟩ := first_hub hA.rich
  obtain ⟨κ', _, _, E, hE, joinedE⟩ := first_hub hB.rich
  obtain ⟨m, toD⟩ := joinedD.1 ι 1 .one
  obtain ⟨m', toE⟩ := joinedE.1 ι (toSeries R) (toSeries_polys R)
  obtain ⟨u, v, hu, hv, correspond⟩ := corresponding_vectors hD.rich hE.rich
    (toD.generatesCone .one generatesCone_one) (toE.generatesCone (toSeries_polys R) hR.generatesCone)
    ((toD.related.symm.trans hR.isEquivalence.related).trans toE.related) none none
  have counts := orbits_are_counted hA.nonneg
  rw [← toD.related.periodicPoints_eq (acyclic_presentationOf A).unit hD.presentation.acyclic.unit] at counts
  obtain ⟨D', E', n, n', hD', hE', toD', toE', matched⟩ :=
    second_hubs hD hE hu hv (toD.matrixIn.1 .one) correspond counts q
  exact ⟨_, _, _, _, _, _, D', E', n, n', hD', hE', toD.trans toD', toE.trans toE', matched⟩

/-! ## Joining the satellites -/

open Walks
variable [Radius] {c : ℝ} {W P Q : SeriesMatrix ι}

/-- Bring both matrices to diagonal forms x and x'. Words change neither the periodic points nor the determinant, so the
same short loops can be cut off both. -/
theorem separate_short_orbits (hc : 0 < c) (hP : Word polys P) (hQ : Word polys Q) (hW : Plain W)
    (hW' : Plain (P * W * Q)) (paths : MatrixIn 𝒪 W⁻¹) (v : ι) {o : ℕ → ℕ} {limit : ℕ}
    (counts : CountsOrbits (periodicPoints W) o limit) :
    ∃ x x', (∀ i, Loop (x i)) ∧ (∀ i, Loop (x' i)) ∧ Elimination c v W (diagonalGraph x) ∧ ∀ k, ∃ p,
      CutFromBoth c W (P * W * Q) x x' (k + 1) p ∧ (k + 1 < limit → coeff (k + 1) p = (k + 1 : ℕ) * o (k + 1)) := by
  have paths' : MatrixIn 𝒪 (P * W * Q)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; exact hQ.inv.matrixIn.to𝒪.mul (paths.mul hP.inv.matrixIn.to𝒪)
  obtain ⟨x, hx, h⟩ := diagonal_form hc hW paths v
  obtain ⟨x', hx', h'⟩ := diagonal_form hc hW' paths' v
  have points : ∑ i, loopPoints (x i) = periodicPoints W := by
    rw [← periodicPoints_diagonalGraph fun i => (hx i).pos.const, h.periodicPoints]
  have points' : ∑ i, loopPoints (x' i) = periodicPoints W := by
    rw [← periodicPoints_diagonalGraph fun i => (hx' i).pos.const, h'.periodicPoints,
      (WordsTake.related (m := W) ⟨P, Q, hP, hQ, rfl, .refl _⟩).periodicPoints_eq hW.acyclic.unit hW'.acyclic.unit]
  have det : ∏ i, (1 - x' i) = ∏ i, (1 - x i) := by
    have := h'.det
    rwa [det_mul, det_mul, hP.det, hQ.det, one_mul, mul_one, ← h.det, diagonalGraph, diagonalGraph, det_diagonal,
      det_diagonal] at this
  have start : CutFromBoth c W (P * W * Q) x x' 1 (periodicPoints W) :=
    ⟨_, _, x, x', h.cutStage hx, h'.cutStage hx', points, points', det⟩
  exact ⟨x, x', hx, hx', h, start.up_to hc counts⟩

/-- **The two satellite matrices are joined by safe steps over 𝒪**, once enough isolated vertices are added. No period
is needed for this. -/
theorem satellites_joined (hc : 0 < c) (hP : Word polys P) (hQ : Word polys Q) (hW : Plain W) (hW' : Plain (P * W * Q))
    (paths : MatrixIn 𝒪 W⁻¹) (v : ι) :
    ∀ᶠ s in atTop, SafeWalk c (pad (.inl : ι ↪ ι ⊕ Fin s) W) (pad .inl (P * W * Q)) := by
  obtain ⟨x, x', hx, hx', -, cuts⟩ :=
    separate_short_orbits hc hP hQ hW hW' paths v (o := 0) (limit := 0) fun k _ h => absurd h k.not_lt_zero
  choose p cuts _ using cuts
  exact walks_meet hc v hx hx' cuts

/-- **An orbit of each length that is present can be put on a vertex of its own**, and so can two short orbits of the
same length. -/
theorem orbits_are_reached {o : ℕ → ℕ} {q : ℕ} (hc : 0 < c) (hW : Plain W) (paths : MatrixIn 𝒪 W⁻¹)
    (holds : HoldsOrbits W o q) :
    ∀ᶠ s in atTop, (∀ d, 1 ≤ d → 0 < o d → HasOrbit c (pad (.inl : ι ↪ ι ⊕ Fin s) W) d) ∧
      ∀ d, 1 ≤ d → d ≤ q → 2 ≤ o d → HasTwoOrbits c (pad (.inl : ι ↪ ι ⊕ Fin s) W) d := by
  obtain ⟨limit, v, f, hq, counts, firstReturns, long⟩ := holds
  obtain ⟨x, x', hx, -, diagonal, cuts⟩ :=
    separate_short_orbits hc .one .one hW (by rwa [one_mul, mul_one]) paths v counts
  choose p cuts count using cuts
  choose n y z z' stage _ points _ using cuts
  filter_upwards [eventually_gt_atTop ((range limit).sup n + 2)] with s hs
  have space {k : ℕ} (hk : k + 1 < limit) : n k + 2 < s := by
    have := le_sup (f := n) (Finset.mem_range.2 (k.lt_succ_self.trans hk))
    omega
  constructor <;> intro d hd <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  · intro present
    by_cases short : k + 1 < limit
    · -- A short orbit appears as a loop when the shorter ones have been cut off.
      obtain ⟨i, loop⟩ := (stage k).exists_loop (by rw [points, count k short]; positivity)
      exact (stage k).hasOrbit hc (space short) hd loop
    · -- A long orbit is a first return to v, and these are the loops at v in the diagonal form.
      have const i := (hx i).pos.const
      rw [← diagonal.returns, diagonalGraph_inv const, diagonal_apply_eq] at firstReturns
      have loops : x v = f := by linear_combination (1 - x v) * firstReturns - (1 - f) * mul_geomSeries (const v)
      exact (diagonal.cutStage hx).hasOrbit hc (by omega) hd (i := v) (loops ▸ long _ (by omega))
  · intro short two
    refine (stage k).hasTwoOrbits hc (space (by omega)) hd ?_
    rw [points, count k (by omega)]
    exact_mod_cast lt_mul_of_one_lt_right k.succ_pos two

end
end ShiftConjugacy
