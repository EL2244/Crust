import QuantumLubyRackoff.FourRounds.Shifts
import QuantumLubyRackoff.FourRounds.Growth
import QuantumLubyRackoff.FourRounds.Constants

/-! # The shift-invariant component is small (Lemma 12.2)

The operators B₁ and B₂ remove one or two entries from a row, summed over all shifts. They bound the shift-invariant
component, and only a few of their terms touch any one cell. We leave out the paper's factor 1/√N from their definitions. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)
set_option synthInstance.maxSize 512
variable {G W : Type} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] {t : ℕ} {ψ : Ket (Table G)}

/-! ## Removing an entry in all possible ways counts the entries -/

theorem sum_outcomeProb_row (v : G) (ψ : Ket (Table G)) (E : Table G → Prop) [DecidablePred E] :
    ∑ ℓ, outcomeProb ψ (fun I => (I (ℓ, v)).isSome ∧ E I) = ∑ I, rowSize v I * if E I then ‖ψ I‖ ^ 2 else 0 := by
  simp only [outcomeProb_eq]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => by simp only [ite_and]; rw [← sum_filter, sum_const, nsmul_eq_mul, rowSize]

theorem count_entries (v : G) (k : ℕ) (ψ : Ket (Table G)) :
    (k + 1) * outcomeProb ψ (rowSize v · = k + 1) = ∑ ℓ, ∑ y, outcomeProb (remove (ℓ, v) y *ᵥ ψ) (rowSize v · = k) := by
  have grows (ℓ : G) (J : Table G) (y) (blank : J (ℓ, v) = none) :
      rowSize v (update J (ℓ, v) (some y)) = k + 1 ↔ rowSize v J = k := by
    have row : univ.filter (fun ℓ' => (update J (ℓ, v) (some y) (ℓ', v)).isSome) =
        insert ℓ (univ.filter fun ℓ' => (J (ℓ', v)).isSome) := by
      ext ℓ'
      by_cases same : ℓ' = ℓ <;> simp [same]
    rw [rowSize, row, card_insert_of_notMem (by simp [blank]), rowSize, Nat.add_right_cancel_iff]
  rw [sum_congr rfl fun ℓ _ => sum_outcomeProb_remove (E' := (rowSize v · = k + 1)) _ ψ (grows ℓ), sum_outcomeProb_row,
    outcomeProb_eq, mul_sum]
  exact sum_congr rfl fun I _ => by split_ifs with h <;> simp [h]

variable [AddCommGroup G]

theorem SizeLE.sum_normSq_row_le (h : SizeLE t ψ) (ℓ v : G) :
    ∑ Δ, ∑ y, normSq (Four.remove (ℓ + Δ, v) y *ᵥ ψ) ≤ t * normSq ψ := by
  have count := sum_outcomeProb_row v ψ fun _ => True
  simp only [and_true, ite_true, ← sum_normSq_remove] at count
  refine (Equiv.sum_comp (.addLeft ℓ) fun ℓ => ∑ y, normSq (Four.remove (ℓ, v) y *ᵥ ψ)).trans_le ?_
  rw [count, normSq, mul_sum]
  refine sum_le_sum fun I _ => ?_
  by_cases zero : ψ I = 0
  · simp [zero]
  · have : rowSize v I ≤ size I := card_le_card_of_injOn (·, v) (by simp [Set.MapsTo]) (by simp [Set.InjOn])
    exact mul_le_mul_of_nonneg_right (mod_cast this.trans (h I zero)) (sq_nonneg _)

/-! ## Step 1: B₁ and B₂ bound the shift-invariant component -/

/-- B₁, with the label (v, y): removes an entry `y` from row `v`. -/
def removeOne (l : G × G × Option G) : Op (Table G) := ∑ ℓ, remove (ℓ, l.1) l.2

/-- Removes from row `v` the entry `y` at `ℓ` and the entry `y'` at `ℓ + Δ`, where `p = (y, Δ, y')`. -/
def removePair (v : G) (p : (G × Option G) × G × G × Option G) (ℓ : G) : Op (Table G) :=
  remove (ℓ + p.2.1, v) p.2.2 * remove (ℓ, v) p.1

/-- B₂, with the label (v, y, Δ, y'). -/
def removeTwo (l : G × (G × Option G) × G × G × Option G) : Op (Table G) := ∑ ℓ, removePair l.1 l.2 ℓ

variable [Module (ZMod 2) G]

theorem normSq_shiftAverage_le (v : G) (ψ : Ket (Table G)) : normSq (shiftAverage v *ᵥ ψ) ≤
    (∑ y, normSq (removeOne (v, y) *ᵥ ψ) + (∑ p, normSq (removeTwo (v, p) *ᵥ ψ)) / 2) / Fintype.card G := by
  -- A sum over the shifts can be moved past the removal of an entry, and an empty row is not shifted at all.
  have move (ℓ y) (φ : G → Ket (Table G)) : (remove (ℓ, v) y *ᵥ fun I => ∑ w, φ w (shift v w I)) =
      fun J => ∑ w, (remove (ℓ + w, v) y *ᵥ φ w) (shift v w J) := by
    ext J
    have cell (w : G) : shift v w J (ℓ + w, v) = J (ℓ, v) := by simp [relabel]
    simp only [remove_mulVec, cell]
    simp [relabel_update]
  have still (φ : G → Ket (Table G)) :
      outcomeProb (fun J => ∑ w, φ w (shift v w J)) (rowSize v · = 0) ≤ normSq (∑ w, φ w) := by
    rw [outcomeProb_eq]
    refine sum_le_sum fun J _ => ?_
    split_ifs with empty
    · have blank : ∀ ℓ, J (ℓ, v) = none := by simpa [rowSize] using empty
      have fixed (w : G) : shift v w J = J := funext fun (ℓ, r) => by by_cases same : r = v <;> simp [relabel, same, blank]
      simp only [fixed, Finset.sum_apply, le_refl]
    · positivity
  set orbit : Ket (Table G) := fun I => ∑ w, ψ (shift v w I) with orbit_eq
  have one : (1 : ℝ) * outcomeProb orbit (rowSize v · = 1) ≤ ∑ _ℓ : G, ∑ y, normSq (removeOne (v, y) *ᵥ ψ) := by
    refine le_of_eq_of_le (by simp) ((count_entries v 0 orbit).trans_le (sum_le_sum fun ℓ _ => sum_le_sum fun y _ => ?_))
    rw [orbit_eq, move ℓ y fun _ => ψ, removeOne, sum_mulVec, ← Equiv.sum_comp (.addLeft ℓ) fun ℓ => remove (ℓ, v) y *ᵥ ψ]
    exact still fun w => remove (ℓ + w, v) y *ᵥ ψ
  have two : (2 : ℝ) * outcomeProb orbit (rowSize v · = 2) ≤ ∑ _ℓ : G, ∑ p, normSq (removeTwo (v, p) *ᵥ ψ) := by
    refine le_of_eq_of_le (by norm_num) ((count_entries v 1 orbit).trans_le (sum_le_sum fun ℓ _ => ?_))
    rw [Fintype.sum_prod_type fun p => normSq (removeTwo (v, p) *ᵥ ψ)]
    refine sum_le_sum fun y _ => le_of_eq_of_le (by simp) ((count_entries v 0 (remove (ℓ, v) y *ᵥ orbit)).trans_le ?_)
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (.addLeft ℓ)]
    refine sum_le_sum fun Δ _ => sum_le_sum fun y' _ => ?_
    rw [orbit_eq, move ℓ y fun _ => ψ, move _ y' fun w => remove (ℓ + w, v) y *ᵥ ψ, removeTwo, sum_mulVec]
    refine (still fun w => remove (ℓ + Δ + w, v) y' *ᵥ remove (ℓ + w, v) y *ᵥ ψ).trans_eq (congrArg normSq ?_)
    exact Fintype.sum_equiv (Equiv.addLeft ℓ) _ _ fun w => by rw [mulVec_mulVec, add_right_comm]; rfl
  have split : normSq (shiftAverage v *ᵥ ψ) =
      (outcomeProb orbit (rowSize v · = 1) + outcomeProb orbit (rowSize v · = 2)) / Fintype.card G / Fintype.card G := by
    simp only [outcomeProb_eq, ← sum_add_distrib, sum_div, normSq, shiftAverage_mulVec, Short, orbit_eq]
    refine sum_congr rfl fun I _ => ?_
    rcases rowSize v I with _ | _ | _ | k <;> simp <;> ring
  simp only [sum_const, card_univ, nsmul_eq_mul] at one two
  rw [split]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).2 (by linarith)) (Nat.cast_nonneg _)

/-! ## Step 2: they grow slowly -/

variable {ζ : IdealState G W}

omit [Module (ZMod 2) G] in
theorem removeOne_small (h : Reachable id t ζ) :
    ∑ w, ∑ l, normSq (removeOne l *ᵥ embedTable *ᵥ fun ω => ζ (w, ω)) ≤ 4 * t ^ 2 := by
  refine (growth (fun x l => if l.1 = x.2 then remove x l.2 else 0) (fun _ => zero_le_one) (fun l => ?_) ?_ ?_ h).trans_eq ?_
  · simp only [removeOne, sum_mulVec, remove_empty, sum_const_zero]
  · rintro ⟨ℓ, r⟩ ⟨v, y⟩
    rcases eq_or_ne v r with rfl | ne
    · rw [ite_eq_left rfl, removeOne, ← sum_erase_add _ _ (mem_univ ℓ), add_sub_cancel_right]
      exact ignores_sum fun ℓ' h => ignores_remove (by simpa using h) _
    · rw [ite_eq_right ne, sub_zero]
      exact ignores_sum fun ℓ' _ => ignores_remove (by simp [ne]) _
  · intro x t ψ _
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.2 fun v ne => by simp [ne]]
    simpa using sum_normSq_remove_le x ψ
  · simp only [totalError, sum_const, card_range, nsmul_eq_mul]
    ring

theorem removeTwo_small (h : Reachable id t ζ) :
    ∑ w, ∑ l, normSq (removeTwo l *ᵥ embedTable *ᵥ fun ω => ζ (w, ω)) ≤ 64 / 9 * t ^ 3 := by
  refine (growth (fun x l => if l.1 = x.2 then removePair x.2 l.2 x.1 + removePair x.2 l.2 (x.1 + l.2.2.1) else 0)
    (η := fun t => 2 * √t) (fun _ => by positivity) (fun l => ?_) ?_ ?_ h).trans ?_
  · simp only [removeTwo, removePair, sum_mulVec, ← mulVec_mulVec, remove_empty, mulVec_zero, sum_const_zero]
  · rintro ⟨ℓ, r⟩ ⟨v, y, Δ, y'⟩
    have other {ℓ' : G} (h : (ℓ' + Δ, v) ≠ (ℓ, r)) (h' : (ℓ', v) ≠ (ℓ, r)) : Ignores (ℓ, r) (removePair v (y, Δ, y') ℓ') :=
      fun U => (ignores_remove h _ U).mul_left (ignores_remove h' _ U)
    rcases ne_or_eq v r with ne | rfl
    · rw [ite_eq_right ne, sub_zero]
      exact ignores_sum fun ℓ' _ => other (by simp [ne]) (by simp [ne])
    rcases eq_or_ne Δ 0 with rfl | ne
    · -- The same entry cannot be removed twice.
      have zero (ℓ' : G) : removePair v (y, 0, y') ℓ' = 0 := ext_iff_mulVec.2 fun ψ => funext fun J => by
        rw [removePair, ← mulVec_mulVec, remove_mulVec, remove_mulVec]
        simp
      simp [removeTwo, zero, Ignores]
    · rw [ite_eq_left rfl, removeTwo, ← sum_compl_add_sum {ℓ, ℓ + Δ}, sum_pair (by simpa using ne), add_sub_cancel_right]
      refine ignores_sum fun ℓ' h => other ?_ ?_ <;> rintro ⟨⟩ <;> simp at h
  · rintro ⟨ℓ, r⟩ t ψ small
    have first : ∑ p, normSq (removePair r p ℓ *ᵥ ψ) ≤ t * normSq ψ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_normSq_remove_le (ℓ, r) ψ) t.cast_nonneg)
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [Fintype.sum_prod_type]
      simpa only [removePair, ← mulVec_mulVec] using (small.remove (ℓ, r) y).sum_normSq_row_le ℓ r
    have second : ∑ p, normSq (removePair r p (ℓ + p.2.1) *ᵥ ψ) ≤ t * normSq ψ := by
      refine le_trans ?_ (small.sum_normSq_row_le ℓ r)
      rw [sum_comm, Fintype.sum_prod_type]
      refine sum_le_sum fun y _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [removePair, ← mulVec_mulVec]
      exact sum_le_sum fun Δ _ => sum_normSq_remove_le _ _
    have add (φ χ : Ket (Table G)) : normSq (φ + χ) ≤ 2 * normSq φ + 2 * normSq χ := by
      simpa only [norm₂_sq, mul_add] using l2Norm_add_sq_le φ χ
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun v ne => by simp [ne]]
    simp only [ite_true, add_mulVec]
    refine (sum_le_sum fun p _ => add _ _).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_pow, Real.sq_sqrt t.cast_nonneg]
    linarith
  · exact totalError_two_sqrt_sq_le t

/-- **Lemma 12.2.** An attacker with few forward queries cannot make the shift-invariant component large. -/
theorem shiftInvariant_small (h : Reachable id t ζ) :
    ∑ w, ∑ v, normSq (shiftAverage v *ᵥ embedTable *ᵥ fun ω => ζ (w, ω)) ≤
      (4 * t ^ 2 + 32 / 9 * t ^ 3) / Fintype.card G := by
  refine (sum_le_sum fun w _ => sum_le_sum fun v _ => normSq_shiftAverage_le v _).trans ?_
  simp only [← sum_div, sum_add_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have one := (sum_congr rfl fun _ _ => Fintype.sum_prod_type _).symm.trans_le (removeOne_small h)
  have two := (sum_congr rfl fun _ _ => Fintype.sum_prod_type _).symm.trans_le (removeTwo_small h)
  linarith

end QuantumLubyRackoff.Four
