import ShiftConjugacy.Definitions
/-! The periods of a sequence are the multiples of the least one, and an orbit of length k has k points. -/
namespace ShiftConjugacy.Periods
open Finset Function SymbolicDynamics.FullShift
variable {α : Type} {x : ℤ → α} {k : ℕ}

theorem periodic_emod {k : ℤ} (h : Periodic x k) (i : ℤ) : x (i % k) = x i := by
  simpa [Int.emod_def, mul_comm] using h.sub_int_mul_eq (x := i) (i / k)

@[simp] theorem iterate_shift (k : ℕ) (x : ℤ → α) : (shift 1)^[k] x = shift (k : ℤ) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, Nat.cast_succ, shift_add]

theorem periodic_iff_shift_eq {k : ℤ} : Periodic x k ↔ shift k x = x := by simp [funext_iff, add_comm]

theorem periodic_iff_dvd {k : ℤ} : Periodic x k ↔ (leastPeriod x : ℤ) ∣ k := by
  rw [Int.natCast_dvd, leastPeriod, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, iterate_shift,
    ← periodic_iff_shift_eq]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rfl
  · rw [Int.natAbs_neg]; exact ⟨fun h => neg_neg (n : ℤ) ▸ h.neg, .neg⟩

theorem periodic_leastPeriod (x : ℤ → α) : Periodic x (leastPeriod x : ℤ) := periodic_iff_dvd.2 dvd_rfl

theorem periodic_natCast_iff : Periodic x (k : ℤ) ↔ leastPeriod x ∣ k := periodic_iff_dvd.trans Int.natCast_dvd_natCast

@[simp] theorem leastPeriod_shift (a : ℤ) (x : ℤ → α) : leastPeriod (shift a x) = leastPeriod x := by
  refine Nat.dvd_right_iff_eq.1 fun k => ?_
  simp only [← periodic_natCast_iff]
  exact ⟨fun h => by simpa using h.const_add (-a), (·.const_add a)⟩

/-- A finite invariant set of points of least period `k` falls into orbits of `k` points each. -/
theorem dvd_card (hk : 0 < k) (s : Finset (ℤ → α)) (least : ∀ x ∈ s, leastPeriod x = k)
    (invariant : ∀ x ∈ s, ∀ a, shift a x ∈ s) : k ∣ s.card := by
  classical
  have periodic (x) (hx : x ∈ s) : x ∈ periodicPts (shift 1) :=
    minimalPeriod_pos_iff_mem_periodicPts.1 (hk.trans_eq (least x hx).symm)
  rw [card_eq_sum_card_image (periodicOrbit (shift 1))]
  refine dvd_sum (forall_mem_image.2 fun x hx => ?_)
  have orbit : {y ∈ s | periodicOrbit (shift 1) y = periodicOrbit (shift 1) x} =
      (range (leastPeriod x)).image ((shift 1)^[·] x) := by
    ext y
    simp only [mem_filter, mem_image, mem_range]
    refine ⟨fun ⟨hy, same⟩ => ?_, ?_⟩
    · simpa only [leastPeriod, same, periodicOrbit_def _ x, Cycle.mem_coe_iff, List.mem_map, List.mem_range] using
        self_mem_periodicOrbit (periodic y hy)
    · rintro ⟨a, _, rfl⟩
      exact ⟨by simpa using invariant x hx a, periodicOrbit_apply_iterate_eq (periodic x hx) a⟩
  rw [orbit, card_image_of_injOn (by rw [coe_range]; exact iterate_injOn_Iio_minimalPeriod), card_range, least x hx]

end ShiftConjugacy.Periods
