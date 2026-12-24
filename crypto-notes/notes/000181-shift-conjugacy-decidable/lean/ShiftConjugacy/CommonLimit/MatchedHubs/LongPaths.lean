import ShiftConjugacy.CommonLimit.MatchedHubs.NewHub
import ShiftConjugacy.CommonLimit.MatchedHubs.Vectors
import ShiftConjugacy.CommonLimit.FirstHub
import ShiftConjugacy.PolynomialGraphs.PeriodicPoints
/-!
# If its paths are long, the new hub is rich

The new hub is entered from the old one by an edge t^L, and is left by edges t^L u. To pay for these paths, t^(2L) u is
subtracted from the row of the old hub, which may go negative. But this is a fixed number of very long edges, and the
old hub has ever more paths of that length. Recoding those paths into edges repairs the row.

The old hub is now a satellite. Only long edges have changed, so the satellites keep all the short orbits, and the first
returns to the old hub supply an orbit of every greater length.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Hub ι} {u : Option ι → Series}

/-! ## Repairing the row of the old hub -/

/-- A growing series outweighs the first d + 1 coefficients of t^n y, if n is large. -/
theorem Grows.outweighs {x : Series} (h : Grows x) (nonneg : 0 ≤ x) (y : Series) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ k, k ≤ n + d → 0 ≤ coeff k (x - X ^ n * y) ∧ (n ≤ k → 0 < coeff k (x - X ^ n * y)) := by
  obtain ⟨K, large⟩ := eventually_atTop.1 (eventually_all.2 fun j : Fin (d + 1) => h.eventually_gt_atTop (coeff j y))
  filter_upwards [eventually_ge_atTop K] with n hn k hk
  rw [map_sub, coeff_X_pow_mul']
  split_ifs
  · have : coeff (k - n) y < coeff k x := large k (by omega) ⟨k - n, by omega⟩
    omega
  · have := coeff_nonneg nonneg k
    omega

/-- The edges t^n u are subtracted from the row of the hub. -/
def Hub.subtract (D : Hub ι) (u : Option ι → Series) (n : ℕ) : Hub ι :=
  ⟨D.h - X ^ n * u none, D.a - (X ^ n : Series) • (u ∘ some), D.b, D.W⟩

theorem Hub.row_subtract (n : ℕ) (j : ι) :
    ((D.subtract u n).a ᵥ* (D.subtract u n).W⁻¹) j = (D.a ᵥ* D.W⁻¹) j - X ^ n * ((u ∘ some) ᵥ* D.W⁻¹) j := by
  simp only [Hub.subtract, sub_vecMul, smul_vecMul]; rfl

theorem Hub.firstReturns_subtract (n : ℕ) :
    (D.subtract u n).firstReturns = D.firstReturns - X ^ n * (u none + ((u ∘ some) ᵥ* D.W⁻¹) ⬝ᵥ D.b) := by
  simp only [Hub.subtract, Hub.firstReturns, sub_vecMul, smul_vecMul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- **The paths through the satellites outnumber the subtracted edges**, so one move makes the matrix a graph again. It
has first returns of every length from n on. -/
theorem RichHub.repair (h : RichHub D) (hu : VectorIn polys u) : ∀ᶠ n in atTop, ∃ K,
    RichHub ((D.subtract u n).push K) ∧ ∀ k, n ≤ k → 0 < coeff k ((D.subtract u n).push K).firstReturns := by
  -- Choose d beyond the degree of u, and so that paths of all lengths ≥ d lead from the satellite o to the hub.
  obtain ⟨o, -⟩ := Function.ne_iff.1 h.a_ne
  obtain ⟨d, beyond⟩ := eventually_atTop.1
    ((eventually_all.2 fun j => mem_polys.1 (hu j)).and ((h.col o).eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop 1,
    eventually_all.2 fun j => (h.row j).outweighs (h.row_nonneg j) (((u ∘ some) ᵥ* D.W⁻¹) j) d,
    h.firstReturns.outweighs h.firstReturns_nonneg (u none + ((u ∘ some) ᵥ* D.W⁻¹) ⬝ᵥ D.b) (d + d)]
    with n pos paths returns
  simp only [← Hub.row_subtract] at paths
  rw [← Hub.firstReturns_subtract] at returns
  -- Recode up to time n + d. Before that time there are enough paths, and after it nothing was subtracted.
  have untouched {x} (j k) (hx : Edges x) (hk : n + d ≤ k) : 0 ≤ coeff k (x - X ^ n * u j) := by
    rw [map_sub, coeff_X_pow_mul', (beyond (k - n) (by omega)).1 j, ite_self, sub_zero]
    exact coeff_nonneg hx.nonneg k
  have long := edges_X_pow pos
  have satellites : Plain (D.subtract u n).W := h.W
  have polynomial : (D.subtract u n).IsPolynomial := ⟨sub_mem h.h.mem (mul_mem long.mem (hu _)),
    h.isPolynomial.a.sub (.smul long.mem fun _ => hu _), h.isPolynomial.b, h.W.polys⟩
  have graph : PlainHub ((D.subtract u n).push (n + d)) := by
    refine plainHub_push polynomial satellites h.b (by omega) ?_ (fun j => nonneg_iff_coeff.2 fun k => ?_)
      (fun k hk => (returns k (by omega)).1) (fun j k => untouched _ k (h.a j)) fun k => untouched _ k h.h
    · simp only [Hub.subtract, map_sub, map_mul, long.const, h.h.const, zero_mul, sub_zero]
    · rw [truncateVec, coeff_truncate]; split_ifs with hk; exacts [(paths j k hk.le).1, le_rfl]
  have exit : 0 < coeff (n + d) (((D.subtract u n).push (n + d)).a o) := by
    rw [Hub.push_a satellites, satellites.coeff_front]; exact (paths o _ le_rfl).2 (by omega)
  refine ⟨n + d, ⟨graph, h.grows, Function.ne_iff.2 ⟨o, ne_zero_of_coeff_pos exit⟩, by rw [Hub.push_b]; exact h.b_ne⟩,
    fun k hk => ?_⟩
  by_cases short : k ≤ n + (d + d)
  · rw [Hub.push, Hub.firstReturns_hubMove satellites.acyclic.unit]; exact (returns k short).2 hk
  -- A longer return takes the edge of length n + d to o, and comes back from there.
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n + d ≤ k by omega)
  refine (mul_pos exit ?_).trans_le
    ((le_coeff_mul (graph.a_nonneg o) (graph.col_nonneg o) _ j).trans (le_iff_coeff.1 (graph.le_firstReturns o) _))
  rw [Hub.push_b]; exact (beyond j (by omega)).2

/-! ## The new hub -/

theorem PosVec.lengthen {κ : Type} {u : κ → Series} (h : PosVec u) {L : ℕ} (hL : 1 ≤ L) :
    (∀ j, Edges (((X ^ L : Series) • u) j)) ∧ (X ^ L : Series) • u ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h.ne
  exact ⟨fun j => (edges_X_pow hL).mul_right (h.mem j) (h.nonneg j),
    Function.ne_iff.2 ⟨j, (mul_pos (X_pow_pos L) (lt_of_le_of_ne' (h.nonneg j) hj)).ne'⟩⟩

theorem posVec_single (o : ι) : PosVec (Pi.single o 1) :=
  ⟨by mem, Pi.single_nonneg.2 zero_le_one, Function.ne_iff.2 ⟨o, by simp⟩⟩

/-- If a move makes the new matrix a graph, then a chain leads to it from the old one. -/
theorem chain_insertHub {τ : Type} {s : Series} {P Q : SeriesMatrix ι} (hW : Presentation D.W)
    (move : DifferByMove D.W (P * D.W * Q) Q) (h : PlainHub ((insertHub s D).act P Q)) (m : Matrix τ ι Series) :
    Chain D.W m ((insertHub s D).act P Q).mat (offHub (m * Q)) := by
  rw [insertHub_act] at h ⊢
  obtain ⟨graph, subdivide⟩ := PlainHub.remove (N := P * D.W * Q) h (m * Q)
  exact (move.chain hW graph m).trans subdivide

/-- A graph holds the orbits of `N` if it differs from `N` only in edges of length at least `n`, and has first returns
of all those lengths. -/
theorem PlainHub.holdsOrbits (h : PlainHub D) {N E : SeriesMatrix (Option ι)} {n q : ℕ} {o : ℕ → ℕ} (hN : Acyclic N)
    (near : D.mat = N + (X ^ n : Series) • E) (returns : ∀ k, n ≤ k → 0 < coeff k D.firstReturns)
    (counts : CountsOrbits (periodicPoints N) o n) (long : q < n) : HoldsOrbits D.mat o q := by
  refine ⟨n, none, D.firstReturns, long, fun k pos short => ?_, ?_, returns⟩
  · rw [← counts k pos short]
    exact coeff_congr (periodicPoints_congr hN.unit h.presentation.acyclic.unit near) short
  · simp only [h.inv, bordered_none_none]; rw [mul_comm, mul_geomSeries h.firstReturns_const]

/-- **If the paths are long, one row move makes the new matrix a rich hub**, whose satellites hold the orbits. -/
theorem RichHub.insertHub_rich (h : RichHub D) (hu : PosVec u) (q : ℕ) :
    ∀ᶠ L in atTop, ∃ z E, MatrixIn polys z ∧ Separated z ∧
      E = (insertHub (X ^ L) ⟨0, u, Pi.single none 1, D.mat⟩).act (1 + z) 1 ∧ RichHub E ∧
      ∀ o, (∀ n, CountsOrbits (periodicPoints D.mat) o n) → HoldsOrbits E.W o q := by
  obtain ⟨n, repair⟩ := eventually_atTop.1 (h.repair hu.mem)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n, eventually_gt_atTop q] with L pos long longer
  -- The new satellites F are the old graph, with its row repaired by the move x.
  obtain ⟨F, x, hx, moved, richF, returns⟩ : ∃ F x, VectorIn polys x ∧ F = (D.subtract u (L + L)).hubMove x 0 ∧
      RichHub F ∧ ∀ k, L + L ≤ k → 0 < coeff k F.firstReturns :=
    let ⟨K, repaired⟩ := repair (L + L) (by omega)
    ⟨(D.subtract u (L + L)).push K, _, truncateVec_polys _ _, rfl, repaired⟩
  have satellites : F.mat =
      (D.hubMove x 0).mat + vecMulVec ((X ^ L : Series) • Pi.single none 1) ((X ^ L : Series) • u) := by
    refine Matrix.ext ?_
    rintro (_ | i) (_ | j) <;> simp [moved, Hub.mat, Hub.hubMove, Hub.subtract, vecMulVec_apply] <;> ring
  obtain ⟨exits, exits_ne⟩ := hu.lengthen pos
  obtain ⟨entrance, entrance_ne⟩ := (posVec_single (none : Option ι)).lengthen pos
  have rich : RichHub ⟨0, (X ^ L : Series) • u, (X ^ L : Series) • Pi.single none 1, F.mat⟩ :=
    ⟨⟨.zero, exits, entrance, richF.plain⟩, richF.rich.grows, exits_ne, entrance_ne⟩
  refine ⟨bordered 0 x 0 0, _, by mem, separated_row x, ?_, rich, fun o counts => ?_⟩
  · have move : 1 + bordered 0 x 0 0 = bordered 1 x 0 1 := by simp [← bordered_one, bordered_add]
    have fixed : bordered 1 x 0 1 *ᵥ Pi.single none 1 = Pi.single none 1 := by funext i; cases i <;> simp
    rw [move, insertHub_act]
    simp only [insertHub, Hub.act, fixed, satellites, vecMul_one, Hub.mat_hubMove, bordered_one]
  · have graph := (PlainHub.remove (satellites ▸ rich.toPlainHub) D.mat).1
    have recode := (D.move_row hx).chain h.presentation graph D.mat
    rw [← recode.related.periodicPoints_eq h.presentation.acyclic.unit graph.acyclic.unit] at counts
    rw [smul_vecMulVec, vecMulVec_smul, smul_smul, ← pow_add] at satellites
    exact richF.holdsOrbits graph.acyclic satellites returns (counts _) (by omega)

end
end ShiftConjugacy
