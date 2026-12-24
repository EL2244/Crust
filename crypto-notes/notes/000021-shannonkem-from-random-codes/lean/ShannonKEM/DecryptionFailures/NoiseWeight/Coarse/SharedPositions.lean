import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.OneMoreError
/-! This file counts the positions shared by two of the vectors `u i` whose noise bits `σ i` differ,
once for each ordered pair of such vectors, and bounds how one more error changes this count. Its
main result, `cut_free`, assumes that each vector has exactly `o` ones and that any two have at most
`c` ones in common. It gives a lower bound on the new count, summed over all the positions at which
an error can be added to a vector of weight `j`. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting Basic
variable {κ : Type} [Fintype κ] {l o c j : ℕ} (u : Table (Fin l) κ)
theorem ind_ne (s t : Bit) : ind (s ≠ t) = ind (s = 1) + ind (t = 1) - 2 * (ind (s = 1) * ind (t = 1)) := by
  rcases F01 s with rfl | rfl <;> rcases F01 t with rfl | rfl <;> norm_num [ind]
/-- `pw u R` counts each position once for every ordered pair `(i, k)` such that `R i k` holds and
the vectors `u i` and `u k` both have a one in that position. -/
def pw (R : Fin l → Fin l → Prop) : ℚ := ∑ q : κ × Fin l × Fin l, ind (u q.2.1 q.1 = 1) * ind (u q.2.2 q.1 = 1) * ind (R q.2.1 q.2.2)
theorem pw_nonneg (R) : 0 ≤ pw u R := Finset.sum_nonneg fun _ _ => Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
/-- The pairs whose noise bits differ, counted position by position. -/
theorem cut_eq (σ : Fin l → Bit) : (pw u fun i k => σ i ≠ σ k) = 2 * (∑ y, (both (fun i => u i y) σ : ℚ) * (mu u y - both (fun i => u i y) σ)) := by
  have e (a b c d : ℚ) : a * b * (c + d - 2 * (c * d)) = a * c * b + a * (b * d) - 2 * (a * c) * (b * d) := by keep; lin
  rw [pw, Fintype.sum_prod_type, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Fintype.sum_prod_type]
  simp only [ind_ne, e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, both, mu, cn_eq, ind_and]
  generalize (∑ i, ind (u i y = 1) * ind (σ i = 1)) = a; generalize (∑ i, ind (u i y = 1)) = b; keep; lin
/-- All pairs of different vectors, counted position by position. -/
theorem all_eq : (pw u fun i k => i ≠ k) = ∑ y, (mu u y : ℚ) * (mu u y - 1) := by
  have e (a b c : ℚ) : a * b * (1 - c) = a * (b - b * c) := by keep; lin
  rw [pw, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Fintype.sum_prod_type, mu, cn_eq, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun i => ?_
  have s : (∑ k, ind (u k y = 1) * ind (i = k)) = ind (u i y = 1) := (Fintype.sum_eq_single i fun k q => by rw [ind_neg (p := i = k) (Ne.symm q), Rat.mul_zero]).trans
    (by show ind (u i y = 1) * ind (i = i) = _; rw [ind_pos (p := i = i) rfl, Rat.mul_one])
  simp only [ne_eq, ind_not, e, ← Finset.mul_sum, Finset.sum_sub_distrib, s]
  by_cases q : u i y = 1
  · rw [ind_pos q]
  · rw [ind_neg q, Rat.zero_mul, Rat.zero_mul]
variable {u}
/-- Summed over the places for one more error, many pairs that share a position have different noise
bits afterwards. The reason is that two vectors differ in at least `2 o - 2 c` and at most `2 o`
positions. -/
theorem cut_free (ho : ∀ i, (cn fun x => u i x = 1) = o) (hc : ∀ i k, i ≠ k → (cn fun x => u i x = 1 ∧ u k x = 1) ≤ c) (σ : Fin l → Bit) {f : κ → Bit} (q : wt f = j) :
    (2 * o - 2 * c - j) * (pw u fun i k => i ≠ k) + (Nat.card κ - 4 * o + 2 * c) * (pw u fun i k => σ i ≠ σ k) ≤ ∑ x, ind (f x = 0) * pw u fun i k => σ i + u i x ≠ σ k + u k x := by
  have two (i k) : (2 * o - 2 * c - j) * ind (i ≠ k) + (Nat.card κ - 4 * o + 2 * c) * ind (σ i ≠ σ k) ≤ ∑ x, ind (f x = 0) * ind (σ i + u i x ≠ σ k + u k x) := by
    by_cases e : i = k
    · rw [ind_neg fun z => z e, ind_neg fun z => z (congrArg σ e), Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
      exact Finset.sum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)
    · have n1 := Rat.natCast_le_natCast.2 (hc i k e)
      have n0 := Rat.natCast_nonneg (a := cn fun x => u i x = 1 ∧ u k x = 1)
      have z : (∑ x, ind (u i x ≠ u k x)) = o + o - 2 * (cn fun x => u i x = 1 ∧ u k x = 1 : ℕ) := by simp only [ind_ne, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← ind_and]; simp only [← cn_eq, ho]
      refine Rat.le_trans ?_ (Finset.sum_le_sum (f := fun x => ind (σ i + u i x ≠ σ k + u k x) - ind (f x = 1)) fun x _ => by
        have := mul_le_mul_of_nonneg_left (ind_le_one (σ i + u i x ≠ σ k + u k x)) (ind_nonneg (f x = 1))
        rw [ind01]; generalize ind (f x = 1) = a at *; generalize ind _ = b at this ⊢; keep this; lin)
      rw [Finset.sum_sub_distrib, ← cn_eq fun x => f x = 1, show (cn fun x => f x = 1) = j from q, ind_pos (p := i ≠ k) e]
      generalize ((cn fun x => u i x = 1 ∧ u k x = 1 : ℕ) : ℚ) = n at *
      by_cases s : σ i = σ k
      · rw [ind_neg (p := σ i ≠ σ k) fun z => z s, Fintype.sum_congr _ _ fun x => ind_congr ((by decide : ∀ a b c d : Bit, a = b → (a + c ≠ b + d ↔ c ≠ d)) _ _ (u i x) (u k x) s), z]; keep n1; lin
      · rw [ind_pos (p := σ i ≠ σ k) s, Fintype.sum_congr _ _ fun x => (ind_congr ((by decide : ∀ a b c d : Bit, ¬ a = b → (a + c ≠ b + d ↔ ¬ c ≠ d)) _ _ (u i x) (u k x) s)).trans (ind_not _),
          Finset.sum_sub_distrib, z, ← cast_card_eq_sum]; keep n0; lin
  simp only [pw, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  have := mul_le_mul_of_nonneg_left (two p.2.1 p.2.2) (Rat.mul_nonneg (ind_nonneg (u p.2.1 p.1 = 1)) (ind_nonneg (u p.2.2 p.1 = 1)))
  rw [Finset.mul_sum] at this
  generalize ind (u p.2.1 p.1 = 1) * ind (u p.2.2 p.1 = 1) = n at *
  refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans this (le_of_eq (Fintype.sum_congr _ _ fun x => ?_)))
  · generalize ind (p.2.1 ≠ p.2.2) = a; generalize ind _ = b; keep; lin
  · rw [← Rat.mul_assoc, Rat.mul_comm n, Rat.mul_assoc]
end ShannonKEM.NoiseLaw
