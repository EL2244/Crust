import RigidMatrices.Curve.Laws
import RigidMatrices.Curve.Jets
import RigidMatrices.Curve.Place

/-!
# The curves exist

`Curve/Laws.lean` lists what the verifier needs of a curve with `n` rational points and genus `O(n)`. The paper derives
these facts from the tower of Garcia and Stichtenoth, the Riemann–Roch theorem and the Hasse–Weil bound. Here they are
proved directly, for the Fermat tower, by computing with the Laurent series of functions at the rational points.
Everything comes from three properties of the tower over the line with coordinate `v`.

* Over `v = ∞` it splits completely (`Tower/Split`). This gives the `n` points.
* Over `v ∈ K` it is tamely ramified, and elsewhere not at all (`Tower/Tame`). This gives interpolation at a bounded
  degree (`Normalization`) and the change of multiplicity by the Frobenius map (`Merge`).
* Over the zero of a certain polynomial it stays prime (`Tower/Inert`). This gives the place `Q` (`Place`).
-/

-- Mathlib's own setting. Instances on a subalgebra of the Laurent series need it.
set_option maxSynthPendingDepth 3

namespace RigidMatrices

open Curve

/-- Some power of the base exceeds `m` by at most one factor. -/
private theorem exists_pow_near {base m : ℕ} (large : 1 < base) (pos : 0 < m) :
    ∃ e, m < base ^ e ∧ base ^ e ≤ m * base :=
  ⟨Nat.log base m + 1, Nat.lt_pow_succ_log_self large m, Nat.mul_le_mul_right base (Nat.pow_log_le_self base pos.ne')⟩

/-- The levels of the tower, with the place above the zero of `π`, have every shape whose constants suit `π` and some
power `q` of the Frobenius map. -/
private theorem curvesOfShape {K : Type} [Field K] [Fintype K] {ℓ q : ℕ} {σ : CurveShape} {π : Polynomial K}
    (hK : SquareOrder K ℓ) (monic : π.Monic) (inert : StaysPrime ℓ π) (degree : π.natDegree = σ.degree + 1)
    (hq : FrobeniusPower K q) (two : σ.merged = 2) (precise : 7 * Fintype.card K < σ.slack)
    (lower : q * σ.slack < σ.steps * σ.full + σ.slack + q)
    (upper : σ.steps * σ.full + σ.slack + σ.batch * (5 * Fintype.card K) ≤ q * σ.slack)
    (room : σ.batch * (5 * Fintype.card K) + q * σ.level ≤ σ.mergedLevel) : CurvesOfShape K σ := by
  refine ⟨ℓ + 1 + Fintype.card K * π.natDegree, fun m pos => ?_⟩
  -- The curve is the first level of the tower that has more than `m` points above the pole of `v`.
  obtain ⟨j, enough, notMore⟩ := exists_pow_near (base := ℓ + 1) (by have := hK.two_le; omega) pos
  obtain ⟨T⟩ := exists_tower hK ((ℓ + 1) ^ j)
  have tame := T.isTame
  obtain ⟨u, leading, maximal⟩ := T.exists_place monic (by omega) inert
  obtain ⟨x, degrees, merges⟩ := tame.change_of_multiplicity hq precise lower upper
  obtain ⟨_, size⟩ := tame.card_quotient_le leading
  let _ := Ideal.Quotient.field (Ideal.span {u})
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := K)] at size
  rw [degree] at leading
  rw [← two] at merges
  refine ⟨_, T.regular j ⧸ Ideal.span {u}, inferInstance, .ofFinite _, enough.le, ?_, ?_,
    tame.laws (by omega) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective leading (Ideal.Quotient.eq_zero_iff_dvd u)
      hq degrees room merges⟩
  · exact notMore.trans (Nat.mul_comm m _ ▸ Nat.mul_le_mul_left m (Nat.le_add_right _ _))
  · calc _ ≤ (Fintype.card K ^ (ℓ + 1) ^ j) ^ π.natDegree := by rwa [Fintype.card_eq_nat_card]
      _ ≤ ((2 ^ Fintype.card K) ^ (ℓ + 1) ^ j) ^ π.natDegree := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2 ^ (Fintype.card K * π.natDegree * (ℓ + 1) ^ j) := by
        rw [← pow_mul, ← pow_mul, mul_assoc, mul_comm π.natDegree]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- **Over a finite field whose size is a square, there are curves that obey the laws.** -/
theorem hasCurves (K : Type) [Field K] [Fintype K] (square : IsSquare (Fintype.card K)) : HasCurves K := by
  obtain ⟨ℓ, card⟩ := square
  obtain ⟨μ, precise⟩ : ∃ μ, μ = 7 * Fintype.card K := ⟨_, rfl⟩
  refine ⟨2 * Fintype.card K * μ + 2, fun batch => ?_⟩
  -- First the place is chosen, and then a power `q` of the Frobenius map that is comparable to its degree.
  obtain ⟨π, monic, high, inert⟩ := exists_staysPrime ⟨card⟩ (batch * (5 * Fintype.card K) + 2 * (μ + 1))
  obtain ⟨degree, hdegree⟩ : ∃ degree, π.natDegree = degree + 1 := ⟨π.natDegree - 1, by omega⟩
  obtain ⟨e, above, below⟩ := exists_pow_near (Fintype.one_lt_card (α := K)) (m := (degree + (μ + 1)) * 2) (by omega)
  have hq : FrobeniusPower K (Fintype.card K ^ e) := ⟨e, rfl⟩
  generalize Fintype.card K ^ e = q at hq above below
  let σ : CurveShape :=
    { slack := μ + 1, degree, batch, merged := 2, steps := q * μ / (degree + (μ + 1)) + 1
      mergedLevel := batch * (5 * Fintype.card K) + q * (degree + (μ + 1) + 2 * (μ + 1))
      slack_pos := by omega, slack_le := by omega }
  -- So the excess `q μ` of the merged precision is a bounded multiple of the degree.
  have few : q * μ / (degree + (μ + 1)) ≤ 2 * Fintype.card K * μ :=
    Nat.div_le_of_le_mul ((Nat.mul_le_mul_right μ below).trans_eq (by ring))
  have precision : q * μ < σ.steps * σ.full ∧ σ.steps * σ.full ≤ q * μ + (degree + (μ + 1)) :=
    ⟨(Nat.div_lt_iff_lt_mul (show 0 < degree + (μ + 1) by omega)).1 (Nat.lt_succ_self _),
      (Nat.succ_mul _ _).trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)⟩
  have fields : σ.slack = μ + 1 ∧ q * σ.slack = q * μ + q ∧
      σ.batch * (5 * Fintype.card K) = batch * (5 * Fintype.card K) := ⟨rfl, rfl, rfl⟩
  exact ⟨σ, Nat.le_add_left _ _, Nat.add_le_add few (by omega), le_rfl,
    curvesOfShape ⟨card⟩ monic inert hdegree hq rfl (by omega) (by omega) (by omega) le_rfl⟩

end RigidMatrices
