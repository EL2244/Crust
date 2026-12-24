import Vrf.Qrom.Statement.Plant
/-! # Joined plantings, and the planting for lucky answers -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
open scoped ENNReal

theorem tsum_both {ι κ : Type} (f : ι ⊕ κ → ℝ≥0∞) : ∑' i, f i = ∑' i, f (.inl i) + ∑' i, f (.inr i) :=
  Summable.tsum_sum ENNReal.summable ENNReal.summable
theorem joins : Joins := by
  intro Ω Z α V τ tab P P' win win'
  have load (w z) : (P.join P').load tab w z = P.load tab w z + P'.load tab w z := tsum_both _
  refine ⟨fun c c' w y u => ?_, fun w => ⟨load w, fun y => tsum_both _, fun u => le_antisymm (iSup_le fun z => ?_) ?_⟩⟩
  · rcases u with u | u
    · exact le_trans (by exact c w y u) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun c : Ω × P.ι => ((c.1, .inl c.2) : Ω × (P.join P').ι))
        (fun _ _ e => Prod.ext (congrArg (·.1) e) (Sum.inl_injective (congrArg (·.2) e))) _)
    · exact le_trans (by exact c' w y u) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun c : Ω × P'.ι => ((c.1, .inr c.2) : Ω × (P.join P').ι))
        (fun _ _ e => Prod.ext (congrArg (·.1) e) (Sum.inr_injective (congrArg (·.2) e))) _)
  · rw [load]
    rcases u z with e | e <;> rw [e]
    · exact (zero_add _).le.trans (le_max_of_le_right (le_iSup (P'.load tab w) z))
    · exact (add_zero _).le.trans (le_max_of_le_left (le_iSup (P.load tab w) z))
  · simp only [load]
    exact max_le (iSup_mono fun z => le_self_add) (iSup_mono fun z => le_add_self)

theorem luckyPlants : LuckyPlants := by
  intro Ω Z α V τ tab put ν o lucky mentions ε F marked marked' rare P
  have other (w z z' v) (hz : z' ≠ z ∨ ¬ o z) :
      ν z' v * ind (lucky (put w z' v) z') * ind (tab (put w z' v) z ≠ tab w z) = 0 := by
    by_cases l : lucky (put w z' v) z'
    · have hz' : z ≠ z' := by rintro rfl; exact hz.elim (· rfl) (· (marked _ _ _ l))
      rw [F.writes w z' v (marked _ _ _ l), update_of_ne hz', ind_neg (not_not.2 rfl), mul_zero]
    · rw [ind_neg l, mul_zero, zero_mul]
  refine ⟨fun w y ⟨z, hz, l⟩ => ?_, fun w z => ?_, fun w z hz => ?_, fun w y => ?_⟩
  · have oz := marked' w z l
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun v : V z => ((put w z v, ⟨z, tab w z⟩) : Ω × P.ι)) (fun v v' e => ?_) _)
    · rw [F.law w z oz, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      show _ = τ (put w z v) * (ν z (tab w z) * ind (lucky (put (put w z v) z (tab w z)) z)) *
        ind (put (put w z v) z (tab w z) = w ∧ z ∈ mentions y)
      rw [F.back w z v oz, ind_pos l, ind_pos ⟨rfl, hz⟩, mul_one, mul_one, mul_comm]
    · have := congrArg (fun c : Ω × P.ι => tab c.1 z) e
      simpa only [F.writes w z _ oz, update_self] using this
  · refine (ENNReal.tsum_sigma' _).trans_le (le_trans (le_of_eq (tsum_eq_single z fun z' hz => ?_)) (le_trans ?_ (rare w z)))
    · exact ENNReal.tsum_eq_zero.2 fun v => other w z z' v (.inl hz)
    · exact ENNReal.tsum_le_tsum fun v => mul_le_of_le_one_right' (ind_le_one _)
  · exact ENNReal.tsum_eq_zero.2 fun c => other w z c.1 c.2 (.inr hz)
  · refine (ENNReal.tsum_sigma' _).trans_le (le_trans (le_of_eq (tsum_eq_sum (s := mentions y) fun z hz => ?_)) ?_)
    · exact ENNReal.tsum_eq_zero.2 fun v => (congrArg _ (ind_neg hz)).trans (mul_zero _)
    · rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun z _ =>
        le_trans (ENNReal.tsum_le_tsum fun v => mul_le_of_le_one_right' (ind_le_one _)) (rare w z)
end Vrf.Qrom
