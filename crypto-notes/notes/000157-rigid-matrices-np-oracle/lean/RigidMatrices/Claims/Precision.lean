import RigidMatrices.Claims.Jets

/-!
# Changing the level and the precision

These are the ways in which a statement "this series is a jet" is rewritten. Shortening lowers the level and the
precision together. The Frobenius map multiplies both, and so makes room to merge many statements. And a high precision
follows from a lower one, together with the statement that a certain function has the value zero.
-/

noncomputable section

namespace RigidMatrices.Claims.IsJet

open Finset PowerSeries

variable {K L : Type} [Field K] [Field L] {σ : CurveShape} {M n j μ μ' : ℕ} {J : Jets K σ M n L}
  {f g : Series K n} {y z : L}

/-- **Shortening.** Subtract a function that has the same leading coefficient and the value zero, and divide by `X`. -/
theorem shorten (lift : IsJet J (2 * σ.slack) M g z) (leading : coeff 0 g = coeff 0 f) (high : σ.level ≤ j)
    (hj : j < M) (hμ : μ < M) : IsJet J (j + 1) (μ + 1) f y ↔ IsJet J j μ (drop 1 (f - ofJet J.unit * g)) y := by
  obtain ⟨i, hi⟩ : ∃ i, j + 1 = i + 2 * σ.slack := ⟨j + 1 - 2 * σ.slack, by unfold CurveShape.level at high; omega⟩
  have known : IsJet J (j + 1) (μ + 1) (ofJet J.unit * g) 0 := by
    have := (unit (j := i) (by unfold CurveShape.level at high; omega) (by omega) hμ).mul (lift.mono hμ) (by omega)
    rwa [← hi, zero_mul] at this
  rw [← shift (f := drop 1 _) 1 hj hμ, X_pow_mul_drop fun k hk => by
    rw [Nat.lt_one_iff.1 hk, map_sub, coeff_mul_range, sum_range_one, J.laws.unit_leading, one_mul, leading, sub_self]]
  exact ⟨fun h => by simpa using h.sub known, fun h => by simpa using h.add known⟩

/-- **The Frobenius map** multiplies the precision as well as the level. -/
theorem frobenius [Fintype K] {q e : ℕ} (h : IsJet J j μ f y) (hq : q = Fintype.card K ^ e) (hj : q * j ≤ M)
    (hμ : q * μ ≤ M) : IsJet J (q * j) (q * μ) (f ^ q) (y ^ q) := by
  obtain ⟨g, hg, same⟩ := h.extend
  have pos : 0 < q := hq ▸ Nat.pow_pos Fintype.card_pos
  have power (i) (hi : 1 ≤ i) (room : i * j ≤ M) : IsJet J (i * j) M (g ^ i) (y ^ i) := by
    induction i, hi using Nat.le_induction with
    | base => simpa using hg
    | succ i _ ih =>
      rw [Nat.succ_mul] at room ⊢
      rw [pow_succ, pow_succ]
      exact (ih (by omega)).mul hg room
  refine ((power q pos hj).mono hμ).congr fun k hk => ?_
  rw [coeff_pow_card hq, coeff_pow_card hq, same _ (Nat.div_lt_of_lt_mul hk)]

/-- **Merging.** The law of the curve that replaces a batch of short claims by a few long ones. -/
theorem merge (J : Jets K σ M n L) (x : Fin σ.batch → Series K n) :
    (∀ l, ∃ y, IsJet J σ.level (σ.level + σ.slack) (x l) y) ↔
      ∀ i, ∃ y, IsJet J σ.mergedLevel (σ.mergedLevel + σ.steps * σ.full + σ.slack)
        (∑ l, ∑ k : Fin (σ.level + σ.slack), C (coeff k.val (x l)) * ofJet (J.mix i l k)) y := by
  have law := J.laws.merge fun l k => coeff k.val (x l)
  refine Iff.trans ?_ law
  exact forall_congr' fun l => exists_congr fun y => (congr_iff (J := J) (agree_ofJet (x l) le_rfl)).symm

/-- **Raising the precision** from `μ'` by at most `σ.full`. Suppose that `f` agrees with a function `g` to the
precision `μ'`. If `unit * f` is a function with value zero, then so is `unit * (f - g)`. That function has a low level,
so it is zero. -/
theorem precision_iff {i : ℕ} (level : j + σ.full ≤ i) (le : μ' ≤ i + σ.slack) (close : i + σ.slack ≤ μ' + σ.full)
    (room : i + σ.slack ≤ M) :
    IsJet J j (i + σ.slack) f y ↔ IsJet J j μ' f y ∧ IsJet J i (i + σ.slack) (ofJet J.unit * f) 0 := by
  have times {g} (h : IsJet J j (i + σ.slack) g y) : IsJet J i (i + σ.slack) (ofJet J.unit * g) 0 := by
    have := (unit (j := i - j) (by omega) (by omega) room).mul h (by omega)
    rwa [Nat.sub_add_cancel (by omega), zero_mul] at this
  refine ⟨fun h => ⟨h.mono le, times h⟩, fun ⟨h, vanishing⟩ => ?_⟩
  obtain ⟨g, hg, same⟩ := h.extend
  unfold CurveShape.full at level close
  obtain ⟨e, rfl⟩ : ∃ e, i = σ.degree + e := ⟨i - σ.degree, by omega⟩
  have low (k) (hk : k < e) : coeff k ((f - g) * ofJet J.unit) = 0 := by
    rw [sub_mul, map_sub, agree_mul same (fun _ _ => rfl) k (by omega), sub_self]
  have difference := vanishing.sub (times (hg.mono room))
  rw [← mul_sub, mul_comm, sub_self, ← X_pow_mul_drop low, add_right_comm, shift e (by omega) (by omega)] at difference
  refine (hg.mono room).congr fun k hk => (sub_eq_zero.1 ?_).symm
  rw [← map_sub]
  refine coeff_eq_zero_of_mul J.laws.unit_leading (fun k hk => ?_) k hk
  obtain lt | ge := Nat.lt_or_ge k e
  · exact low k lt
  · rw [← Nat.sub_add_cancel ge, ← coeff_drop]
    exact difference.injective _ (by omega)

end RigidMatrices.Claims.IsJet
