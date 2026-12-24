import QuantumLubyRackoff.FourRounds.Entry

/-! # One query, when there is an entry at x

Now the cells D₂(a) and D₃(b) hold values, and we show that decompressing them hardly changes the state. A cell that points
to another entry has only `t` possible values, so it is far from uniform. This covers every case but one: if the entry is
partial, then D₃(b) points to nothing, and we use the validity of the ideal state instead. These are the other two cases of
Lemma 12.5. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)
variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G] {ℓ r : G} {t : ℕ} {ψ : Ket (Table G)}

/-- A cell is hardly disturbed if its value, added to a word `w` that the other cells determine, is an input recorded for
another inner function `next`. -/
theorem disturbance_of_pointer (small : SizeLE t ψ) (free : ShiftFree r ψ) (α : (G → G) → Address (InnerRound × G) (Option G))
    (w : (G → G) → G) (next : InnerRound)
    (points : ∀ f D cell, (toTriples f *ᵥ ψ) D ≠ 0 → (α f).find D = some cell →
      cell.1 ≠ next ∧ ∃ v u, D cell = some v ∧ D (next, w f + v) = some u) :
    (rms random fun f => (α f).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) ≤ √(2 * t / Fintype.card G) * ‖ψ‖₂ := by
  refine rms_le_sqrt_mul ((Law.ex_mono _ fun f => Address.Filled.disturbance_le (k := t) ?_ ?_).trans ?_)
  · exact fun D cell found blank => not_not.1 fun ne => by simpa [blank] using (points f D cell ne found).2
  · intro D cell found _
    rcases eq_empty_or_nonempty {v | (toTriples f *ᵥ ψ) (update D cell (some v)) ≠ 0} with empty | ⟨v₀, mem⟩
    · simp only [empty, card_empty, Nat.zero_le]
    obtain ⟨I, ne, S, reading, -⟩ := exists_reading (mem_filter.1 mem).2
    obtain ⟨key, source⟩ : ∃ key : Chain G → G, ∀ x u, update D cell (some v₀) (next, x) = some u → ∃ i ∈ S, key i = x := by
      rcases next with (_ | _) | _
      exacts [⟨_, reading.two.source⟩, ⟨_, reading.four.source⟩, ⟨_, reading.three.source⟩]
    refine (card_le_card_of_surjOn (s := S) (fun i => w f + key i) fun v hv => ?_).trans
      (by simpa [reading.card_eq] using small I ne)
    obtain ⟨other, v', u, value, target⟩ := points f _ cell (mem_filter.1 hv).2 ((α f).stable _ found)
    obtain rfl : v = v' := by simpa using value
    have elsewhere : (next, w f + v) ≠ cell := fun same => other (same ▸ rfl)
    obtain ⟨i, hi, same⟩ := source (w f + v) u (by simpa only [update_of_ne elsewhere] using target)
    exact ⟨i, hi, by simp [same]⟩
  · rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (free.mean_normSq_le_self fun _ _ => True) (by positivity)

/-- D₂(a) points to the entry at b. -/
theorem HasEntry.disturbance₂ (has : HasEntry (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => (cell₂ false (ℓ + f r)).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) ≤
      √(2 * t / Fintype.card G) * ‖ψ‖₂ := by
  refine disturbance_of_pointer small free _ (fun _ => r) middle ?_
  rintro f D _ ne ⟨⟩
  obtain ⟨I, b, c, d, -, -, h₂, h₃, -⟩ := has.exists_chain ne
  simp [h₂, h₃]

/-- For a complete entry, D₃(b) points to the entry at c. -/
theorem HasCompleteEntry.disturbance₃ (has : HasCompleteEntry (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => (cell₃ false (ℓ + f r) r).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) ≤
      √(2 * t / Fintype.card G) * ‖ψ‖₂ := by
  refine disturbance_of_pointer small free _ (fun f => ℓ + f r) (side true) fun f D cell ne found => ?_
  obtain ⟨I, b, c, _ | d, hI, entry, h₂, h₃, h₄⟩ := has.1.exists_chain ne
  · exact absurd (has.2 I c entry) hI
  obtain rfl : (middle, b) = cell := by simpa [cell₃, h₂] using found
  simp [h₃, h₄]

/-- The sum of the amplitudes of the partial entries at `x` whose half c is new. This is the paper's −ψ₀′. -/
def sumOverNew (x : G × G) (ψ : Ket (Table G)) : Ket (Table G) := fun J => ∑ c ∈ (used J)ᶜ, (remove x (c, none) *ᵥ ψ) J

omit [Module (ZMod 2) G] in
/-- It is small, because the sum over all c is zero and only `t` of them are not new. -/
theorem Valid.normSq_sumOverNew_le {x : G × G} (valid : Valid x ψ) (small : SizeLE t ψ) :
    normSq (sumOverNew x ψ) ≤ t * normSq ψ := by
  have entry (J : Table G) : ‖sumOverNew x ψ J‖ ^ 2 ≤ t * ∑ c, ‖(remove x (c, none) *ᵥ ψ) J‖ ^ 2 := by
    have total : ∑ c, (remove x (c, none) *ᵥ ψ) J = 0 := by simp [remove_mulVec, valid J]
    rw [sumOverNew, eq_neg_of_add_eq_zero_left ((sum_compl_add_sum (used J) _).trans total), norm_neg]
    refine (norm_sum_sq_le _ _).trans ?_
    rw [mul_sum, mul_sum]
    refine (sum_le_sum fun c _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    by_cases zero : (remove x (c, none) *ᵥ ψ) J = 0
    · simp [zero]
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_used_le J).trans (small.remove _ _ J zero))) (sq_nonneg _)
  refine (sum_le_sum fun J _ => entry J).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_normSq_remove_le x ψ)) t.cast_nonneg
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun c _ =>
    single_le_sum (f := fun d => normSq (remove x (c, d) *ᵥ ψ)) (fun _ _ => normSq_nonneg _) (mem_univ none)

theorem ShiftFree.sumOverNew (free : ShiftFree r ψ) (ℓ : G) : ShiftFree r (sumOverNew (ℓ, r) ψ) := fun v ne J short => by
  simp only [Four.sumOverNew, used_relabel]
  rw [sum_comm]
  exact sum_eq_zero fun c _ => free.onCell ℓ _ v ne J short

omit [Module (ZMod 2) G] in
theorem sum_toTriplesIf_fitsC (f : G → G) (x : G × G) (a b : G) :
    ∑ c, toTriplesIf (FitsC a r b c) f *ᵥ remove x (c, none) *ᵥ ψ = toTriplesIf (FitsB a r b) f *ᵥ sumOverNew x ψ := by
  classical
  ext D
  simp only [Finset.sum_apply, toTriplesIf_mulVec]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [sumOverNew, mul_sum, ← univ_inter (used J)ᶜ, ← sum_ite_mem]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : ∃ S, Reading S (relabel f J) D
  · obtain ⟨S, h⟩ := h
    have fits : FitsC a r b c S ↔ c ∈ (used J)ᶜ ∧ FitsB a r b S := by
      rw [mem_compl, ← used_relabel f, h.mem_used, FitsC, and_comm]
      simp only [not_exists, not_and]
    simp only [h.triplesOf_eq, fits, ite_and, ite_mul, zero_mul]
  · simp [triplesOf, not_exists.1 h]

/-- For a partial entry, the uniform component of D₃(b) is the image under Ψ of that sum. -/
theorem HasPartialEntry.disturbance₃ (has : HasPartialEntry (ℓ, r) ψ) (valid : Valid (ℓ, r) ψ) (small : SizeLE t ψ)
    (free : ShiftFree r ψ) :
    (rms random fun f => (cell₃ false (ℓ + f r) r).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) ≤
      √(2 * t / Fintype.card G) * ‖ψ‖₂ := by
  have fixedKey (f : G → G) : normSq ((cell₃ false (ℓ + f r) r).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) ≤
      2 / Fintype.card G * (unif G).ex fun b => normSq (toTriplesIf (FitsB (ℓ + f r) r b) f *ᵥ sumOverNew (ℓ, r) ψ) := by
    rw [has.toTriples_eq, cell₃_place, place_sub, ← Law.ex_const_mul]
    refine (normSq_place_le _ _ _).trans (Law.ex_mono _ fun b => (disturbance_place_le _ _ _).trans_eq ?_)
    simp only [mulVec_smul, smul_inv_smul₀ (amplitude_ne_zero (G := G)), sum_toTriplesIf_fitsC]
  refine rms_le_sqrt_mul ((Law.ex_mono _ fixedKey).trans ?_)
  rw [Law.ex_const_mul, Law.ex_comm, mul_div_right_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun b =>
    ((free.sumOverNew ℓ).mean_normSq_le_self fun u => FitsB (ℓ + u) r b).trans (valid.normSq_sumOverNew_le small))
    (by positivity)

omit [Module (ZMod 2) G] in
/-- The first step of F_x does nothing here, so the error is the disturbance of the two cells. -/
theorem HasEntry.mismatch_eq (has : HasEntry (ℓ, r) ψ) (valid : Valid (ℓ, r) ψ) (f : G → G) : mismatch f ℓ r ψ =
    (cell₃ false (ℓ + f r) r).compress *ᵥ ((cell₂ false (ℓ + f r)).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) +
      ((cell₃ false (ℓ + f r) r).compress *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ ψ) := by
  have fixed : onCell (ℓ, r) decompressLeft *ᵥ ψ = ψ := funext fun I => by
    conv_rhs => rw [← update_eq_self (ℓ, r) I]
    rw [onCell_mulVec]
    rcases I (ℓ, r) with _ | ⟨c, _ | d⟩ <;>
      simp [decompressLeft_none, decompressLeft_partial, decompressLeft_complete, valid I, has _ (update_self (ℓ, r) none I)]
  rw [mismatch, fixed, mulVec_sub, sub_add_sub_cancel]

theorem partial_entry (has : HasPartialEntry (ℓ, r) ψ) (valid : Valid (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => mismatch f ℓ r ψ) ≤ 2 * √(2 * t / Fintype.card G) * ‖ψ‖₂ := by
  simp only [has.1.mismatch_eq valid]
  exact (rms_compress_add_le (has.1.disturbance₂ small free) (has.disturbance₃ valid small free)).trans_eq (by ring)

theorem complete_entry (has : HasCompleteEntry (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => mismatch f ℓ r ψ) ≤ 2 * √(2 * t / Fintype.card G) * ‖ψ‖₂ := by
  simp only [has.1.mismatch_eq fun J => sum_eq_zero fun c _ => has.2 _ c (update_self ..)]
  exact (rms_compress_add_le (has.1.disturbance₂ small free) (has.disturbance₃ small free)).trans_eq (by ring)

end QuantumLubyRackoff.Four
