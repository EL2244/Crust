import RandomLinearCodes.Definitions
import Shared.LinearAlgebra.Logb

/-!
# What the existence of a code provides

All the lower bounds start from the same data: many words, of which few lie in any one ball.
-/

open Finset Real

namespace RandomLinearCodes

variable {n q L : ℕ} {R δ : ℝ}

/-- Every Hamming ball with a radius of `r` positions contains at most `L` words of `C`. -/
def ShortLists {A : Type} [DecidableEq A] (C : Finset (Fin n → A)) (r L : ℕ) : Prop := ∀ y, #{c ∈ C | hammingDist y c ≤ r} ≤ L

/-- A code of positive rate has at least one position and at least two symbols. -/
theorem CodeExists.nontrivial (h : CodeExists n q R δ L) (hR : 0 < R) : 0 < n ∧ 2 ≤ q := by
  obtain ⟨A, _, _, C, hq, rate, -⟩ := h
  have pos := hR.trans_le rate
  rw [Code.rate, hq] at pos
  refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at pos, ?_⟩
  by_contra! small
  interval_cases q <;> simp at pos

/-- A list-decodable code of rate `R` has at least `q^(R n)` words, and at most `L` in any ball of radius `δ n`. -/
theorem CodeExists.exists_finset (h : CodeExists n q R δ L) (hR : 0 < R) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (C : Finset (Fin n → A)),
      Fintype.card A = q ∧ (q : ℝ) ^ (R * n) ≤ #C ∧ ∀ r : ℕ, r ≤ δ * n → ShortLists C r L := by
  obtain ⟨hn, two⟩ := h.nontrivial hR
  obtain ⟨A, _, _, C, hq, rate, decodable⟩ := h
  obtain ⟨C, rfl⟩ := (Set.toFinite C).exists_finset_coe
  refine ⟨A, ‹_›, ‹_›, C, hq, ?_, fun r hr y => decodable y _ fun c hc =>
    (mem_filter.1 hc).imp_right fun close => by simpa using (Nat.cast_le.2 close).trans hr⟩
  have q_gt : (1 : ℝ) < q := Nat.one_lt_cast.2 two
  rw [Code.rate, hq, Fintype.card_fin, show Nat.card (C : Set (Fin n → A)) = #C by simp] at rate
  have nonempty : 0 < #C := Nat.pos_of_ne_zero fun h => by simpa [h] using hR.trans_le rate
  rwa [← le_logb_iff_rpow_le q_gt (Nat.cast_pos.2 nonempty), ← le_div_iff₀ (Nat.cast_pos.2 hn), logb, div_div, mul_comm]

/-- The same bound on the size, with a whole number in the exponent. -/
theorem pow_le_of_rpow_le {x : ℝ} {m N : ℕ} (hq : 2 ≤ q) (size : (q : ℝ) ^ x ≤ N) (hm : m ≤ x) : q ^ m ≤ N :=
  mod_cast (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (one_le_two.trans hq)) hm).trans size

end RandomLinearCodes
