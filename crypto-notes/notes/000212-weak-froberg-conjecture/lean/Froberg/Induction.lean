import Froberg.Induction.Step
/-!
# The infimum over matrices is Fröberg's series (Section 9.2)

The obvious induction gives h_D ≥ h_D^(i) - h_{D-dᵢ}^(i). Because of the minus sign it needs an upper bound along with
the lower one. For generic forms that upper bound is Fröberg's conjecture itself, but for the infimum over admissible
modules it is Proposition 9.4.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable (F) [Infinite F] (n : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **Proposition 9.4**, by induction on the degree and then on the number of forms. -/
theorem induction_on_degree (D : ℕ) : ∀ (S : Finset Λ) (d : Λ → ℕ), InductionClaim F n D S d := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro S d
    refine Finset.strongInduction (p := fun S => InductionClaim F n D S d) (fun S ihS => ?_) S
    have ihS' : ∀ l ∈ S, InductionClaim F n D (S.erase l) d := fun l hl => ihS _ (Finset.erase_ssubset hl)
    by_cases hD : ∃ l ∈ S, D < d l
    · obtain ⟨l, hl, hD⟩ := hD
      exact remove_large_degree hl hD (ihS' l hl)
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact fun _ _ => ⟨by rw [hInf_empty, seriesCoeff_empty, Int.cast_natCast],
        fun i hi => (Finset.notMem_empty i hi).elim⟩
    · exact induction_step ih ihS' (fun l hl => not_lt.1 fun h => hD ⟨l, hl, h⟩) hi

/-- The infimum is at least Fröberg's series. Add the forms one at a time. Proposition 9.4 turns the lower bound for
the earlier forms into an equality, which is what the obvious induction needs. -/
theorem seriesCoeff_le_hInf (S : Finset Λ) (d : Λ → ℕ) (hd : ∀ l ∈ S, 1 ≤ d l) (D : ℕ)
    (h : ∀ e ≤ D, 0 < seriesCoeff n S d e) : (seriesCoeff n S d D : ℝ) ≤ hInf F n S d D := by
  induction S using Finset.induction_on generalizing D with
  | empty => rw [hInf_empty, seriesCoeff_empty, Int.cast_natCast]
  | insert a S ha ih =>
    have hd' : ∀ l ∈ S, 1 ≤ d l := fun l hl => hd l (Finset.mem_insert_of_mem hl)
    have pos := seriesCoeff_pos_of_insert ha (hd a (Finset.mem_insert_self a S)) h
    have agrees : ∀ e ≤ D, hInf F n S d e = seriesCoeff n S d e := fun e he =>
      (induction_on_degree F n e S d hd' (lt_of_lt_of_le (by exact_mod_cast pos e he)
        (ih hd' e fun s hs => pos s (hs.trans he)))).1
    rw [seriesCoeff_insert n d ha]
    by_cases hle : d a ≤ D
    · have obvious := one_more_power (F := F) (n := n) (insert a S) d a (D - d a)
      rw [Nat.sub_add_cancel hle, Finset.erase_insert ha, agrees D le_rfl, agrees _ (Nat.sub_le _ _)] at obvious
      rw [ite_eq_left hle, Int.cast_sub]
      linarith
    · rw [ite_eq_right hle, sub_zero, hInf_drop F n _ d a D (by omega), Finset.erase_insert ha, agrees D le_rfl]

/-- **The infimum over admissible modules is Fröberg's series.** -/
theorem hInf_eq_truncation {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (D : ℕ) :
    hInf F n Finset.univ d D = PowerSeries.coeff D (truncation (regularSeries n d)) := by
  have agrees {e : ℕ} (pos : 0 < hInf F n Finset.univ d e) :
      hInf F n Finset.univ d e = PowerSeries.coeff e (regularSeries n d) :=
    (induction_on_degree F n e _ d (fun l _ => hd l) pos).1.trans (coeff_regularSeries n d e).symm
  by_cases pos : ∀ e ≤ D, 0 < PowerSeries.coeff e (regularSeries n d)
  · rw [coeff_truncation_of_pos pos]
    simp only [coeff_regularSeries] at pos
    exact agrees ((pos D le_rfl).trans_le
      (seriesCoeff_le_hInf F n _ d (fun l _ => hd l) D fun e he => by exact_mod_cast pos e he))
  · -- If h_D were positive, so would all the earlier hₑ = Kₑ be.
    rw [truncation, PowerSeries.coeff_mk, ite_eq_right pos]
    exact le_antisymm (not_lt.1 fun h => pos fun e he => (hInf_pos_below h he).trans_eq (agrees (hInf_pos_below h he)))
      (hInf_nonneg F n _ d D)

end Froberg.Dual
