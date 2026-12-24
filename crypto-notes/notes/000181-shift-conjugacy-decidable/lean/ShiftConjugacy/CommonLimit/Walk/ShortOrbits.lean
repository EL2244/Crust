import ShiftConjugacy.CommonLimit.Walk.DiagonalForm
/-!
# Separating the short orbits

This is Step 1 in the proof of Proposition 8.6. For k = 1, 2, … in turn, the loops t^k of a diagonal graph are cut off
one at a time, each to a new vertex. Once the shorter loops are gone, every orbit of length k is such a loop. So the
periodic points say how many cuts there will be, and two graphs with the same periodic points undergo the same cuts.
-/
namespace ShiftConjugacy.Walks
open PowerSeries Matrix Finset Filter
open Function (update)
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c : ℝ} {x x₀ x₀' : ι → Series}
  {W W' : SeriesMatrix ι} {e z p : Series} {k n : ℕ} {y : ℕ → Series}

/-! ## The periodic points of a diagonal graph -/

/-- The periodic points of one vertex with loops z. -/
def loopPoints (z : Series) : Series := tDeriv z * geomSeries z

theorem periodicPoints_diagonalGraph (h : ∀ i, constantCoeff (x i) = 0) :
    periodicPoints (diagonalGraph x) = ∑ i, loopPoints (x i) := by
  rw [periodicPoints, diagonalGraph_inv h]; simp [Matrix.trace, diagonalGraph, loopPoints, mul_comm]

/-- If no loop is shorter than k, the points of period k are those of the loops t^k. -/
theorem coeff_loopPoints (h : X ^ k ∣ z) : coeff k (loopPoints z) = k * coeff k z := by
  have order : X ^ k ∣ tDeriv z :=
    X_pow_dvd_iff.2 fun m hm => by rw [coeff_tDeriv, X_pow_dvd_iff.1 h m hm, mul_zero]
  rw [loopPoints, coeff_mul_of_dvd order, coeff_tDeriv, const_geomSeries, mul_one]

/-- A cut shares out the periodic points. -/
theorem loopPoints_remainder (hz : Pos z) (he : Pos e) (h : e ≤ z) :
    loopPoints (remainder z e) = loopPoints z - loopPoints e := by
  have product : (1 - e) * (1 - remainder z e) = 1 - z := by
    rw [one_sub_remainder he, ← mul_assoc, mul_geomSeries he.const, one_mul]
  have derivative := congrArg tDeriv product
  simp only [tDeriv_mul, map_sub, tDeriv_one] at derivative
  rw [one_sub_remainder he] at derivative
  simp only [loopPoints, geomSeries_remainder hz he h]
  linear_combination -geomSeries z * derivative - tDeriv e * geomSeries e * mul_geomSeries hz.const

theorem coeff_geomSeries_X_pow (hk : 1 ≤ k) (m : ℕ) :
    coeff m (geomSeries (X ^ k : Series)) = if k ∣ m then 1 else 0 := by
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [geomSeries_eq (pos_X_pow hk).const, map_add, coeff_one, ite_eq_right hm.ne', zero_add, coeff_X_pow_mul']
  by_cases h : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ite_eq_left h, Nat.add_sub_cancel_left, ih d (by omega)]
    simp only [Nat.dvd_add_right (dvd_refl k)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Nat.le_of_dvd hm h')]

/-- The loop t^k is a single orbit. -/
theorem coeff_loopPoints_X_pow (hk : 1 ≤ k) {m : ℕ} (hm : m ≠ 0) :
    coeff m (loopPoints (X ^ k)) = if k ∣ m then (k : ℤ) else 0 := by
  have derivative : tDeriv (X ^ k) = C (k : ℤ) * X ^ k := PowerSeries.ext fun m => by
    rw [coeff_tDeriv, coeff_C_mul, coeff_X_pow]; split_ifs with h <;> simp [h]
  have points : loopPoints (X ^ k) = C (k : ℤ) * (geomSeries (X ^ k) - 1) := by
    rw [loopPoints, derivative]; linear_combination -C (k : ℤ) * geomSeries_eq (pos_X_pow hk).const
  rw [points, coeff_C_mul, map_sub, coeff_geomSeries_X_pow hk, coeff_one, ite_eq_right hm]; simp

theorem diagonalGraph_elim (x : ι → Series) (y : κ → Series) :
    diagonalGraph (Sum.elim x y) = fromBlocks (diagonalGraph x) 0 0 (diagonalGraph y) := by
  rw [diagonalGraph, diagonalGraph, diagonalGraph, fromBlocks_diagonal]
  exact congrArg diagonal (Sum.comp_elim (1 - ·) x y)

/-! ## Cutting the loops off one graph -/

variable [Radius]

/-- The paths at a new vertex have no greater norm than those of one loop t. The bound is the same for all of them. -/
def Tame (z : Series) : Prop := Pos z ∧ NormLE (geomSeries z) (1 / (1 - r))

theorem Tame.loop (h : Tame z) : Loop z := ⟨h.1, h.2.mem⟩

theorem Pos.tame (h : Pos z) (bound : NormLE z r) : Tame z := ⟨h, bound.geomSeries h.const Radius.lt_one⟩

/-- A stage in the cutting of `W`, whose diagonal form is `x₀`. So far the `n` loops `y` have been put on new vertices,
and the loops `x` that are left at the old vertices have length at least `k`. -/
structure CutStage (c : ℝ) (W : SeriesMatrix ι) (x₀ : ι → Series) (k n : ℕ) (y : ℕ → Series) (x : ι → Series) :
    Prop where
  tame : ∀ j, Tame (y j)
  isolated : ∀ j, n ≤ j → y j = 0
  loop : ∀ i, Loop (x i)
  long : ∀ i, X ^ k ∣ x i
  fewer_paths : ∀ i, geomSeries (x i) ≤ geomSeries (x₀ i)
  walk : ∀ s, n ≤ s → SafeWalk c (pad .inl W) (diagonalGraph (Sum.elim x fun j : Fin s => y j))

theorem Elimination.cutStage {o : ι} (h : Elimination c o W (diagonalGraph x)) (hx : ∀ i, Loop (x i)) :
    CutStage c W x 1 0 (fun _ => 0) x where
  tame _ := pos_zero.tame (normLE_zero Radius.pos.le)
  isolated _ _ := rfl
  loop := hx
  long i := by rw [pow_one]; exact X_dvd_iff.2 (hx i).pos.const
  fewer_paths _ := le_rfl
  walk s _ := by
    have isolated : diagonalGraph (fun _ : Fin s => 0) = 1 := by simp [diagonalGraph]
    rw [diagonalGraph_elim, isolated, ← pad_inl]; exact h.walk s

namespace CutStage

theorem loops (h : CutStage c W x₀ k n y x) (s : ℕ) : ∀ l, Loop (Sum.elim x (fun j : Fin s => y j) l) := by
  rintro (i | j); exacts [h.loop i, (h.tame j).loop]

theorem count (h : CutStage c W x₀ k n y x) : coeff k (∑ i, loopPoints (x i)) = k * ∑ i, coeff k (x i) := by
  simp only [map_sum, coeff_loopPoints (h.long _), Finset.mul_sum]

theorem exists_loop (h : CutStage c W x₀ k n y x) (points : 0 < coeff k (∑ i, loopPoints (x i))) :
    ∃ i, 0 < coeff k (x i) := by
  by_contra! none
  rw [h.count, sum_eq_zero fun i _ => le_antisymm (none i) (coeff_nonneg (h.loop i).pos.nonneg k)] at points
  simp at points

/-- If no point of period k is left, go on to the next length. -/
theorem next (h : CutStage c W x₀ k n y x) (hk : 1 ≤ k) (none : coeff k (∑ i, loopPoints (x i)) = 0) :
    CutStage c W x₀ (k + 1) n y x := by
  refine { h with long := fun i => X_pow_dvd_iff.2 fun m hm => ?_ }
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
  · exact X_pow_dvd_iff.1 (h.long i) m hm
  rw [h.count] at none
  exact (sum_eq_zero_iff_of_nonneg fun i _ => coeff_nonneg (h.loop i).pos.nonneg m).1
    ((mul_eq_zero.1 none).resolve_left (by omega)) i (mem_univ _)

/-- Otherwise cut off a loop t^k. This takes one orbit out of the periodic points, and a factor 1 - t^k out of the
determinant. -/
theorem cut (hc : 0 < c) (h : CutStage c W x₀ k n y x) (hk : 1 ≤ k) (points : 0 < coeff k (∑ i, loopPoints (x i))) :
    ∃ x', CutStage c W x₀ k (n + 1) (update y n (X ^ k)) x' ∧
      ∑ i, loopPoints (x' i) = ∑ i, loopPoints (x i) - loopPoints (X ^ k) ∧
      ∏ i, (1 - x' i) = geomSeries (X ^ k) * ∏ i, (1 - x i) := by
  obtain ⟨i, hi⟩ := h.exists_loop points
  have hx := (h.loop i).pos
  have he := pos_X_pow hk
  have hle := X_pow_le hx.nonneg hi
  have stage : CutStage c W x₀ k (n + 1) (update y n (X ^ k)) (update x i (remainder (x i) (X ^ k))) :=
    { tame := all_update h.tame n (he.tame ((normLE_X_pow k).mono ((r_pow_anti hk).trans_eq (pow_one _))))
      isolated := fun j hj => by rw [Function.update_apply, ite_eq_right (by omega), h.isolated j (by omega)]
      loop := all_update h.loop i ((h.loop i).remainder he hle)
      long := all_update (p := (X ^ k ∣ ·)) h.long i ((dvd_sub (h.long i) dvd_rfl).mul_right _)
      fewer_paths := fun l => by
        rw [Function.update_apply]; split_ifs with hl
        exacts [hl ▸ (geomSeries_remainder_le hx he hle).trans (h.fewer_paths i), h.fewer_paths l]
      walk := fun s hs => by
        have last := walk_cutting (ι := ι ⊕ Fin s) (i := .inl i) (j := .inr ⟨n, hs⟩) hc (h.loops s) (by simp)
          (h.isolated n le_rfl) he hle
        convert (h.walk s (by omega)).trans last using 2
        funext l
        rcases l with l | l <;> simp only [Function.update_apply, Sum.elim_inl, Sum.elim_inr] <;> simp [Fin.ext_iff] }
  have orbit (l) : loopPoints (update x i (remainder (x i) (X ^ k)) l) =
      loopPoints (x l) - if l = i then loopPoints (X ^ k) else 0 := by
    by_cases hl : l = i <;> simp [hl, loopPoints_remainder hx he hle]
  have factor (l) : 1 - update x i (remainder (x i) (X ^ k)) l =
      (if l = i then geomSeries (X ^ k) else 1) * (1 - x l) := by
    by_cases hl : l = i <;> simp [hl, one_sub_remainder he]
  exact ⟨_, stage, by simp [orbit], by simp only [factor, prod_mul_distrib, Fintype.prod_ite_eq']⟩

end CutStage

/-! ## Cutting two graphs in step -/

/-- The same loops have been cut off both graphs. What is left of them has loops of length at least `k`, the same
periodic points `p`, and the same determinant. -/
def CutFromBoth (c : ℝ) (W W' : SeriesMatrix ι) (x₀ x₀' : ι → Series) (k : ℕ) (p : Series) : Prop :=
  ∃ n y x x', CutStage c W x₀ k n y x ∧ CutStage c W' x₀' k n y x' ∧
    ∑ i, loopPoints (x i) = p ∧ ∑ i, loopPoints (x' i) = p ∧ ∏ i, (1 - x' i) = ∏ i, (1 - x i)

/-- Cut off all the loops t^k. Their points go from every period that is a multiple of k. -/
theorem CutFromBoth.next (hc : 0 < c) (h : CutFromBoth c W W' x₀ x₀' k p) (hk : 1 ≤ k) :
    ∃ p', CutFromBoth c W W' x₀ x₀' (k + 1) p' ∧
      ∀ m, m ≠ 0 → coeff m p' = coeff m p - if k ∣ m then coeff k p else 0 := by
  induction left : (coeff k p).toNat using Nat.strong_induction_on generalizing p with | _ N ih => ?_
  obtain ⟨n, y, x, x', h, h', points, points', det⟩ := h
  have nonneg : 0 ≤ coeff k p := by
    rw [← points, h.count]; exact mul_nonneg (by omega) (sum_nonneg fun i _ => coeff_nonneg (h.loop i).pos.nonneg k)
  obtain none | some := nonneg.eq_or_lt
  · exact ⟨p, ⟨n, y, x, x', h.next hk (by rw [points, ← none]), h'.next hk (by rw [points', ← none]),
      points, points', det⟩, by simp [← none]⟩
  obtain ⟨z, hz, orbit, factor⟩ := h.cut hc hk (by rwa [points])
  obtain ⟨z', hz', orbit', factor'⟩ := h'.cut hc hk (by rwa [points'])
  have both : CutFromBoth c W W' x₀ x₀' k (p - loopPoints (X ^ k)) :=
    ⟨_, _, z, z', hz, hz', by rw [orbit, points], by rw [orbit', points'], by rw [factor, factor', det]⟩
  have fewer : coeff k (p - loopPoints (X ^ k)) = coeff k p - k := by
    rw [map_sub, coeff_loopPoints_X_pow hk (by omega), ite_eq_left dvd_rfl]
  obtain ⟨p', finished, count⟩ := ih (coeff k p - k).toNat (by omega) both (by rw [fewer])
  refine ⟨p', finished, fun m hm => ?_⟩
  rw [count m hm, fewer, map_sub, coeff_loopPoints_X_pow hk hm]; split_ifs <;> ring

/-- **Cut off all the loops of length at most k.** What is left still has all the orbits of length k + 1. -/
theorem CutFromBoth.up_to (hc : 0 < c) (h : CutFromBoth c W W' x₀ x₀' 1 p) {o : ℕ → ℕ} {limit : ℕ}
    (counts : CountsOrbits p o limit) (k : ℕ) :
    ∃ p', CutFromBoth c W W' x₀ x₀' (k + 1) p' ∧ (k + 1 < limit → coeff (k + 1) p' = (k + 1 : ℕ) * o (k + 1)) := by
  suffices ∃ p', CutFromBoth c W W' x₀ x₀' (k + 1) p' ∧
      ∀ m, k < m → m < limit → coeff m p' = ∑ d ∈ Ico (k + 1) (m + 1), if d ∣ m then (d * o d : ℤ) else 0 from
    this.imp fun p' ⟨both, count⟩ => ⟨both, fun short => by rw [count _ (by omega) short]; simp⟩
  induction k with
  | zero => exact ⟨p, h, fun m pos short => (counts m pos short).trans (sum_filter ..)⟩
  | succ k ih =>
    obtain ⟨p₁, before, count⟩ := ih
    obtain ⟨p₂, after, lost⟩ := before.next hc (by omega)
    refine ⟨p₂, after, fun m long short => ?_⟩
    rw [lost m (by omega), count m (by omega) short, sum_eq_sum_Ico_succ_bot (by omega),
      count (k + 1) (by omega) (by omega)]
    simp

end
end ShiftConjugacy.Walks
