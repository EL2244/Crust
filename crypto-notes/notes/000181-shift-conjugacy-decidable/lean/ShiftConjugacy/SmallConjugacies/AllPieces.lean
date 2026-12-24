import ShiftConjugacy.Signs
import ShiftConjugacy.Reducible
/-!
# All the pieces

A filtered shift equivalence is realizable if and only if it is realizable on every piece. With positive signs it is an
order isomorphism (Lemma 14.1), so its components can be tested one by one (Theorem 13.2), and each of them on one piece
(Proposition 13.1).
-/
namespace ShiftConjugacy.Signs.FilteredEquivalence
open Matrix Finset Components
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l π : ℕ} {v : ι} {w : κ}
variable (h : FilteredEquivalence A B R S l)
include h

/-- After a delay, an order isomorphism is a shift equivalence in Williams' sense, and it pairs off the same pieces. -/
theorem exists_nonneg (pos : EventuallyNonneg (A ^ l) R) (pos' : EventuallyNonneg (B ^ l) S) :
    ∃ n S' m, NonnegEquivalence A B (A ^ (l * n) * R) S' (l * (m + 1)) ∧
      ∀ v w, R v w ≠ 0 → S w v ≠ 0 → ∃ w', (A ^ (l * n) * R) v w' ≠ 0 ∧ S' w' v ≠ 0 ∧ w ∈ component (B ^ l) w' := by
  obtain ⟨n, hR⟩ := pos
  obtain ⟨m, hS⟩ := pos'
  rw [← pow_mul] at hR hS
  have e := h.delay (l * n) (l * m)
  rw [show l * n + l * m + l = l * (n + m + 1) by ring] at e
  refine ⟨n, _, _, ⟨e, h.nonneg_A, h.nonneg_B, hR, hS⟩, fun v w out back => ?_⟩
  obtain ⟨w', out', back'⟩ := exists_middle (e.RS ▸ pow_mul_ne_zero h.nonneg_A (h.edge out back) (n + m + 1))
  refine ⟨w', out', back', ?_⟩
  rw [pow_mul] at out' back'
  obtain ⟨i, path, r⟩ := exists_middle out'
  obtain ⟨j, path', s⟩ := exists_middle back'
  exact mem_component.2 ⟨(Reaches.of_pow path').trans (.edge (h.symm.edge s out)),
    .edge (h.symm.round_trip back (.of_pow path) r)⟩

/-- The delay makes no difference on a piece. -/
theorem realizableOn_delay (out : R v w ≠ 0) (back : S w v ≠ 0) (gap : Gap A v π) (dvd : π ∣ l) (n : ℕ) :
    RealizableOn (component (A ^ l) v) (component (B ^ l) w) (A ^ π) (B ^ π) (A ^ (l * n) * R) ↔
      RealizableOn (component (A ^ l) v) (component (B ^ l) w) (A ^ π) (B ^ π) R := by
  refine Iff.trans ?_ (realizableBySteps_pow_mul (l / π * n))
  rw [h.pow_mul_onPieces out back gap dvd, ← mul_assoc, Nat.mul_div_cancel' dvd]

/-- **A realizable equivalence is realizable on each piece.** It is realizable for A^π and B^π too, and the piece is a
component of A^π. -/
theorem realizableOn_piece (r : RealizableBySteps A B R) (out : R v w ≠ 0) (back : S w v ≠ 0) (gap : Gap A v π)
    (gap' : Gap B w π) (dvd : π ∣ l) : RealizableOn (component (A ^ l) v) (component (B ^ l) w) (A ^ π) (B ^ π) R := by
  obtain ⟨n, S', m, e, partner⟩ := h.exists_nonneg ((eventuallyNonneg_pow h.nonneg_A h.lag_pos).2 r.eventuallyNonneg)
    ((eventuallyNonneg_pow h.nonneg_B h.lag_pos).2 (r.symm h.toIsShiftEquivalence).eventuallyNonneg)
  obtain ⟨w', out', back', hw⟩ := partner v w out back
  rw [← h.realizableOn_delay out back gap dvd n, ← gap.component_eq h.nonneg_A h.lag_pos dvd,
    ← gap'.component_eq h.nonneg_B h.lag_pos dvd]
  obtain ⟨q, rfl⟩ := dvd
  have powers : NonnegEquivalence (A ^ π) (B ^ π) (A ^ (π * q * n) * R) S' (q * (m + 1)) :=
    ⟨⟨pow_intertwine e.AR π, pow_intertwine e.BS π, by rw [e.RS, ← pow_mul, mul_assoc],
      by rw [e.SR, ← pow_mul, mul_assoc]⟩, h.nonneg_A.pow π, h.nonneg_B.pow π, e.nonneg_R, e.nonneg_S⟩
  rw [pow_mul] at hw
  rw [component_eq (component_power_subset hw)]
  exact (realizable_iff_components powers (Nat.mul_pos (Nat.pos_of_mul_pos_left h.lag_pos) m.succ_pos)).1
    (realizable_power h.nonneg_A ((realizableBySteps_pow_mul _).2 r) (Nat.pos_of_mul_pos_right h.lag_pos)) v w'
    ⟨out', v, back', .refl⟩

/-- **Conversely, it is enough to test the signs, and then the first returns to each piece.** -/
theorem realizable_of_pieces (signs : PositiveSigns A B R S l)
    (r : ∀ v w, R v w ≠ 0 → S w v ≠ 0 → Gap A v (period A v) → Gap B w (period A v) →
      RealizableOn (component (A ^ l) v) (component (B ^ l) w) (A ^ period A v) (B ^ period A v) R) :
    RealizableBySteps A B R := by
  -- By Lemma 14.1 a delay makes R and S non-negative, and Theorem 13.2 applies.
  obtain ⟨n, S', m, e, partner⟩ := h.exists_nonneg (signs.eventuallyNonneg h) ((signs.symm h).eventuallyNonneg h.symm)
  rw [← realizableBySteps_pow_mul (l * n), realizable_iff_components e (Nat.mul_pos h.lag_pos m.succ_pos)]
  intro v w₀ p
  have cycle := (e.onCycle_partner (Nat.mul_pos h.lag_pos m.succ_pos) p).1
  obtain ⟨w, out, back⟩ := h.exists_partner cycle
  obtain ⟨w', out', back', hw⟩ := partner v w out back
  have gap := cycle.gap h.nonneg_A
  have gap' : Gap B w' (period A v) := period_of_partner e out' back' ▸
    (e.onCycle_partner (Nat.mul_pos h.lag_pos m.succ_pos) ⟨out', v, back', .refl⟩).2.gap h.nonneg_B
  have dvd := period_dvd (h.edge out back)
  rw [← e.partner_unique e p ⟨out', v, back', .refl⟩]
  -- Pass from the component of v to its piece, and undo the delay there.
  refine realizableOn_component_of_piece e out' back' cycle rfl ?_
  rw [gap.component_eq h.nonneg_A h.lag_pos dvd, gap'.component_eq h.nonneg_B h.lag_pos dvd, ← component_eq hw,
    h.realizableOn_delay out back gap dvd]
  exact r v w out back gap (gap'.of_mem h.nonneg_B (component_power_subset hw))

end ShiftConjugacy.Signs.FilteredEquivalence
