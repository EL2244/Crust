import QuantumEvenMansour.Basic.Chains

/-! # The quantity η

It is at least 1 / N, and at least the probability of any value of a round key. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset
open Fintype (card)
variable {X Key : Type} [Fintype X] [AddCommGroup X] [Fintype Key] [Nonempty Key] {w n M t : ℕ} {k : Key → ℕ → X}

theorem length_of_suitable (h : Suitable w k) : w = 3 ∨ w = 4 ∨ w = 6 := h.imp And.left And.left

theorem eta_nonneg (w n M t : ℕ) : 0 ≤ eta w n M t := by unfold eta; split_ifs <;> positivity

/-- Multiplying the number of queries by a constant changes η by a constant factor. -/
theorem sqrt_eta_le {q c : ℕ} (le : t ≤ c * q) (hc : 1 ≤ c) : √(eta w n M t) ≤ c * √(eta w n M q) := by
  have one : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hc)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (eta_nonneg _ _ _ _)]
  unfold eta
  split_ifs
  · exact le_mul_of_one_le_left (by positivity) one
  · exact le_mul_of_one_le_left (by positivity) one
  · have : (t : ℝ) ≤ c * q := by exact_mod_cast le
    calc _ ≤ ((c : ℝ) ^ 2 + n ^ 3 * (c * q) ^ 2 / 2 ^ n) / M := by gcongr
      _ = _ := by ring

theorem inv_le_eta (hw : w = 4 ∨ w = 6) (hn : w = 4 → 1 ≤ n) : 1 / M ≤ eta w n M t := by
  rw [eta, ite_eq_right (by omega)]
  split_ifs with four <;> refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exacts [one_le_pow₀ (Nat.one_le_cast.2 (hn four)), le_add_of_nonneg_right (by positivity)]

theorem inv_card_le_eta (h : Suitable w k) (size : card X = 2 ^ n) (hn : w = 4 → 1 ≤ n) :
    1 / card X ≤ eta w n (card Key) t := by
  rcases h with ⟨rfl, -⟩ | ⟨hw, injective⟩
  · simp [eta, size]
  · exact (one_div_le_one_div_of_le (Nat.cast_pos.2 Fintype.card_pos)
      (Nat.cast_le.2 (Fintype.card_le_of_injective _ (injective 1 one_pos (by omega))))).trans (inv_le_eta hw hn)

theorem pr_key_le_eta (h : Suitable w k) (size : card X = 2 ^ n) (hn : 1 ≤ n) {i : ℕ} (pos : 0 < i) (lt : i < w) (v : X) :
    (unif Key).pr (k · i = v) ≤ eta w n (card Key) t := by
  classical
  rcases h with ⟨rfl, uniform⟩ | ⟨hw, injective⟩
  · have value : (unif X).pr (· = v) = eta 3 n (card Key) t := by simp [pr_unif_eq, eta, size]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · exact ((pr_unif_comp uniform (·.1 = v)).trans ((pr_unif_fst (· = v)).trans value)).le
    · exact ((pr_unif_comp uniform (·.2 = v)).trans ((pr_unif_snd (· = v)).trans value)).le
  · refine le_trans ?_ (inv_le_eta hw fun _ => hn)
    rw [pr_unif]
    refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun K hK K' hK' => ?_)) (Nat.cast_nonneg _)
    exact injective i pos lt ((mem_filter.1 hK).2.trans (mem_filter.1 hK').2.symm)

end QuantumEvenMansour.Dependent
