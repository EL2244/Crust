import MatchingSDP.Decoys
import MatchingSDP.Lifting
import MatchingSDP.Statements

/-!
# Pattern matrices (Proposition 7.1)

This is the lifting theorem for the simplest gadget, in which each variable is hidden in its own table of `L` bits.
-/

namespace MatchingSDP

/-- The *index gadget*. The key is the position of the real bit. -/
noncomputable def indexGadget (L : ℕ) : Gadget (Fin L) (Fin L → Bool) 1 where
  encode t s := planted t (s 0)
  reference := unif _

theorem indexGadget_hides (L : ℕ) [NeZero L] : (indexGadget L).Hides 2 (4 / L) where
  size F := Law.ex_le_const _ fun t => (Law.ex_sq_le ..).trans <| by
    have := (planted t true).ex_nonneg _ fun x => sq_nonneg (F x)
    change (planted t false).ex _ ≤ 2 * (unif _).ex _
    linarith [ex_unif_eq_planted t (F · ^ 2)]
  change s F := by
    cases h : s 0
    · simpa [indexGadget, h] using mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun x => sq_nonneg (F x))
    · rw [ex_unif, Fintype.card_fin, div_mul_eq_mul_div]
      gcongr
      simpa [indexGadget, h] using sum_planted_sub_sq_le F

/-- With `L ≥ 16 Λ⁴`, a round at most doubles the norm. -/
theorem roundCost_indexGadget {Λ L : ℝ} (hΛ : 0 < Λ) (hL : 16 * Λ ^ 4 ≤ L) : roundCost 1 2 (4 / L) Λ ≤ 2 := by
  have L₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have base : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  have decoys := sq_mul_sqrt_le_half (Λ := Λ) (γ := 4 / L) (by rw [← mul_div_assoc, div_le_one L₀]; linarith)
  rw [roundCost]
  linarith

/-- **Proposition 7.1.** -/
theorem patternMatrix_bound : PatternMatrixBound := by
  intro v k f range degree pE η pseudo _ negative Λ L hΛ hL
  have Λ₀ : 0 < Λ := one_pos.trans_le hΛ
  have : NeZero L := ⟨Nat.cast_ne_zero.1 (lt_of_lt_of_le (by positivity) hL).ne'⟩
  obtain ⟨pE', pseudo', bounded, same⟩ := pseudo.exists_bounded
  -- The rows that encode `z` all have the entry `f z`.
  have decodes (t z) : (encoding (fun _ => indexGadget L) (fun u _ => u) t z).ex (patternMatrix f L · t) = f z := by
    simp [encoding, indexGadget, planted, ← law_pi_eq_pi, ex_law, patternMatrix]
  have := lifting (k := k) (η := η) (fun _ => indexGadget L) (fun u _ => u) (patternMatrix f L)
    (fun _ => indexGadget_hides L) hΛ (roundCost_indexGadget Λ₀ hL) (by rwa [one_mul]) bounded one_pos
    (fun _ _ => (range _).2) fun t => by simp only [decodes]; exact ((same f degree).trans negative).le
  norm_num at this
  exact this

end MatchingSDP
