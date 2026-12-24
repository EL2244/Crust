import SeatCounting
/-! Theorem S(b) and (d) in one statement, an instance at the specification's limits, and counterexamples. -/
open Finset
namespace Seat
/-- The ring itself gives the balance modulo 2^64, and so over the integers when the total is small. -/
theorem ring_balance {c s net vb w} (R : Ring c s net vb w) (hc : 0 < c) (h : |∑ j ∈ Ico 0 c, net j - w - vb| < Q) :
    ∑ j ∈ Ico 0 c, net j - w = vb := by
  have tel : ∀ i ≤ c, s i ≡ s 0 + ∑ j ∈ Ico 0 i, (net j - (if j = 0 then vb else 0) - (if j + 1 = c then w else 0)) [ZMOD Q] := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_Ico_succ_top (Nat.zero_le _)]
      refine (R.1 i hi).trans ?_
      have := (ih (by omega)).add_right (net i - (if i = 0 then vb else 0) - (if i + 1 = c then w else 0))
      convert this using 1 <;> ring
  have a := tel c le_rfl
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [sum_sub_distrib, R.2, sum_ite_eq', Nat.add_right_cancel_iff, mem_Ico] at a
  rw [if_pos (by omega), if_pos (by omega)] at a
  have := (Int.modEq_iff_dvd.1 a)
  have z := Int.eq_zero_of_abs_lt_dvd (m := Q) (x := ∑ j ∈ Ico 0 (d+1), net j - w - vb) (by convert this using 1; ring) h
  omega
/-- Guests r < k sign the groups from b r to b (r+1); the holder signs from b k to c. A r bounds the net of guest r and B bounds v(K).
Rule 2 is the one test t. Then every put is the true net, and the holder's equation holds with the sum of the puts that the devices read. -/
theorem puts_and_holder {c s net vb w} (R : Ring c s net vb w) (b : ℕ → ℕ) (k : ℕ) (h0 : b 0 = 0) (m : ∀ r < k, b r < b (r+1))
    (hk : b k < c) (A : ℕ → ℤ) (B vK : ℤ) (hN : ∀ r < k, |∑ j ∈ Ico (b r) (b (r+1)), net j| ≤ A r) (hK : vK ≤ B) (hB : 0 ≤ B)
    (hAB : ∀ r < k, A r + B < Q) (t : ∑ r ∈ range k, put s vb (b r) (b (r+1)) ≤ vK)
    (inp priv vin pay sur : ℤ) (small : |∑ j ∈ Ico 0 c, net j - w - vb| < Q) (hh : ∑ j ∈ Ico (b k) c, net j = inp - priv - vK)
    (hs : vin + vb = pay + sur) :
    (∀ r < k, put s vb (b r) (b (r+1)) = ∑ j ∈ Ico (b r) (b (r+1)), net j ∧ 0 ≤ put s vb (b r) (b (r+1))) ∧
    0 ≤ vK - ∑ r ∈ range k, put s vb (b r) (b (r+1)) ∧
    inp + vin = priv + (vK - ∑ r ∈ range k, put s vb (b r) (b (r+1))) + w + pay + sur := by
  have mono : ∀ r ≤ k, b r ≤ b k := fun r hr => by
    induction hr using Nat.decreasingInduction with
    | self => rfl
    | of_succ r h ih => exact (m r h).le.trans ih
  have nn : ∀ r, 0 ≤ put s vb (b r) (b (r+1)) := fun r => Int.emod_nonneg _ (by unfold Q; norm_num)
  have e : ∀ r < k, put s vb (b r) (b (r+1)) = ∑ j ∈ Ico (b r) (b (r+1)), net j ∧ 0 ≤ put s vb (b r) (b (r+1)) := fun r hr =>
    put_true R _ _ (m r hr) ((mono _ hr).trans_lt hk) (A r) B vK (hN r hr) hK hB (hAB r hr)
      ((single_le_sum (fun r _ => nn r) (mem_range.2 hr)).trans t)
  refine ⟨e, by omega, holder c (b k) hk.le net vb w _ inp priv vK vin pay sur (ring_balance R (by omega) small) ?_ hh hs⟩
  rw [← tiles b net h0 k fun r hr => (m r hr).le]
  exact sum_congr rfl fun r hr => (e r (mem_range.1 hr)).1
/-- The specification's limits: values below 2^51 and 4,095 actions. -/
def MAX : ℤ := 2^51
/-- The bounds of put_true and ring_balance hold for every split of 4,095 actions. -/
theorem sizes : (∀ n k : ℕ, n + k ≤ 4095 → n * MAX + k * MAX < Q) ∧ (4095 + 2) * MAX < Q :=
  ⟨fun n k h => by unfold MAX Q; omega, by decide⟩
/-- Alice and Bob of the page: nets 5 and -4 (8 less 10 and 2), fee note 1, v(K) = 10, and a mask that wraps. -/
theorem member : Ring 2 (fun j => if j = 1 then 3 else Q - 2) (fun j => if j = 0 then 5 else -4) 0 1 ∧
    |∑ j ∈ Ico 0 1, (fun j : ℕ => if j = 0 then (5:ℤ) else -4) j| ≤ 4 * MAX ∧ 4 * MAX + MAX < Q ∧
    put (fun j => if j = 1 then 3 else Q - 2) 0 0 1 ≤ 10 :=
  ⟨⟨fun j hj => by interval_cases j <;> decide, by simp⟩, by decide, by decide, by decide⟩
/-- The same payment meets every hypothesis of puts_and_holder: Bob spends 8, keeps 2, puts 10 - 5 and has the fee note of 1. -/
theorem member_joint : (8:ℤ) + 0 = 2 + (10 - ∑ r ∈ range 1, put (fun j => if j = 1 then 3 else Q - 2) 0 r (r+1)) + 1 + 0 + 0 :=
  (puts_and_holder member.1 (fun r => r) 1 rfl (fun r _ => by omega) (by omega) (fun _ => 4 * MAX) MAX 10
    (fun r hr => by interval_cases r; decide) (by decide) (by decide) (fun _ _ => by decide) (by decide) 8 2 0 0 0
    (by decide) (by decide) rfl).2.2
/-- A negative put on a true ring of three groups: nets 20, -10, -10, v(K) = 10. Signed steps sum to v(K); the unsigned test refuses. -/
theorem negative_put : let s : ℕ → ℤ := fun j => if j = 1 then 20 else if j = 2 then 10 else 0
    Ring 3 s (fun j => if j = 0 then 20 else -10) 0 0 ∧ (s 1 - s 0) + (s 2 - s 1) ≤ 10 ∧ ¬ put s 0 1 2 ≤ 10 :=
  ⟨⟨fun j hj => by interval_cases j <;> decide, by simp⟩, by decide, by decide⟩
/-- Without A + B < 2^64: a tile that takes 2^64 - 5 shows a put of 5. -/
theorem needs_size : let s : ℕ → ℤ := fun j => if j = 1 then 5 else 0
    Ring 2 s (fun j => if j = 0 then 5 - Q else Q - 5) 0 0 ∧ put s 0 0 1 = 5 :=
  ⟨⟨fun j hj => by interval_cases j <;> decide, by simp⟩, by decide⟩
/-- Without h < c: over the holder's tile the step is the net less w. -/
theorem needs_guest : let s : ℕ → ℤ := fun j => if j = 1 then -5 else 0
    Ring 2 s (fun j => if j = 0 then -5 else 6) 0 1 ∧ put s 0 1 2 = 5 :=
  ⟨⟨fun j hj => by interval_cases j <;> decide, by simp⟩, by decide⟩
/-- The test of marks with one direction dropped: a run looks for its mark on the tile that it signs, and on no other. -/
def OwnMark {W} (k : ℕ) (z : ℕ → W) (mark : W → ℕ → W) (vr : W) (r : ℕ) : Prop := r ≤ k ∧ ∀ g < k, g = r → z g = mark vr g
/-- Two guests and a holder; the mark of vr on tile g is vr + g. Each tile can pass the test of marks. If both guest tiles carry the marks of vr = 5,
both pass OwnMark, no tile passes the test of marks, and under vr = 7 neither passes OwnMark. -/
theorem seats : let mark : ℕ → ℕ → ℕ := fun vr g => vr + g
    (∀ r ≤ 2, SeatRule 2 (fun g => if g = r then mark 5 g else 0) mark 5 r) ∧
    OwnMark 2 (mark 5) mark 5 0 ∧ OwnMark 2 (mark 5) mark 5 1 ∧ (∀ r, ¬ SeatRule 2 (mark 5) mark 5 r) ∧ ∀ r < 2, ¬ OwnMark 2 (mark 5) mark 7 r := by
  intro mark
  refine ⟨fun r hr => ⟨hr, fun g _ => ?_⟩, ⟨by omega, fun _ _ _ => rfl⟩, ⟨by omega, fun _ _ _ => rfl⟩, fun r h => ?_, fun r hr h => ?_⟩
  · simp only [mark]; split <;> omega
  · have := (h.2 0 (by omega)).1 rfl; have := (h.2 1 (by omega)).1 rfl; omega
  · have := h.2 r hr rfl; simp only [mark] at this; omega
/-- If a draw need not name its height, one id serves two blocks. -/
theorem needs_height : let use : ℕ × ℕ → Option (Unit ⊕ ℕ × ℕ) := fun p => if p.2 = 0 then some (.inr (0, 0)) else none
    (∀ p q h h', p.1 = q.1 → use p = some (.inr h) → use q = some (.inr h') → p = q) ∧ use (0, 0) = use (1, 0) :=
  ⟨fun p q h h' e a b => by
    simp only [Option.ite_none_right_eq_some] at a b
    exact Prod.ext e (a.1.trans b.1.symm), rfl⟩
end Seat
#print axioms Seat.puts_and_holder
#print axioms Seat.ring_balance
#print axioms Seat.sizes
#print axioms Seat.member
#print axioms Seat.member_joint
#print axioms Seat.negative_put
#print axioms Seat.needs_size
#print axioms Seat.needs_guest
#print axioms Seat.seats
#print axioms Seat.needs_height
