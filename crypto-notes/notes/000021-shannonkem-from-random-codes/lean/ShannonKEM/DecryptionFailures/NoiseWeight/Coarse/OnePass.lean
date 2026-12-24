import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Recursion
/-! This file proves `split`, which bounds the sum of a function `φ` of the noise weight over all
sender's vectors of weight `t`, given the numerical conditions `Chain`. The positions are divided
into a part `α`, where the overlaps of the key's secret vectors are bounded, and a part `β`, where
no two of them share a position. The proof, in `pass`, makes one pass over the number of ones that
the sender's vector has in `β`. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting Basic Sum
variable {α β : Type} [Fintype α] [Fintype β] {l a e o c Q t : ℕ} {φ : ℕ → ℚ} {z : ℚ}
/-- The sum of `Φ g h` over the vectors `(g, h)` of weight `t` that have fewer than `T` ones in `h`,
the part outside the positions `α`. -/
def part (Φ : (α → Bit) → (β → Bit) → ℚ) (t T : ℕ) : ℚ := ∑ g, ∑ h, ind (wt g + wt h = t ∧ wt h < T) * Φ g h
/-- The next partial sum adds the vectors with exactly `T` errors outside the zone and `j` inside. -/
theorem part_succ (Φ : (α → Bit) → (β → Bit) → ℚ) {T j : ℕ} (q : T + j = t) : part Φ t (T + 1) = part Φ t T + S j fun g => S T (Φ g) := by
  simp only [part, S, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun g => Fintype.sum_congr _ _ fun h => ?_
  rw [← Rat.mul_assoc, ← ind_and, ← Rat.add_mul]
  by_cases c : wt h = T
  · rw [ind_neg (p := _ ∧ wt h < T) (by omega), Rat.zero_add, ind_congr (q := wt g = j ∧ wt h = T) (by omega)]
  · rw [ind_neg (p := _ ∧ wt h = T) fun r => c r.2, Rat.add_zero, ind_congr (q := wt g + wt h = t ∧ wt h < T) (by omega)]
/-- The pass over the number `T` of errors outside the zone. The invariant `Inv` bounds the sum
outside, and the vectors seen so far are charged to `worth`. The conditions `Chain` carry both to
the end. -/
theorem pass {u : Table (Fin l) α} {u' : Table (Fin l) β} (hD : Nat.card α = l * o) (hN : Nat.card β = l * a + e) (ho : ∀ i, (cn fun x => u i x = 1) = o) (ha : ∀ i, (cn fun x => u' i x = 1) = a)
    (hm : ∀ x, mu u' x ≤ 1) (hQ : (∑ x, (2 : ℚ) ^ mu u x) ≤ 2 * (l * o) + Q) (hc : ∀ i k, i ≠ k → (cn fun x => u i x = 1 ∧ u k x = 1) ≤ c)
    (ht : l * a + e + 3 * t ≤ 2 * e) : ∀ (j T : ℕ) (P X W : ℕ → ℚ) (s : ℚ), T + j = t → Inv u' φ T P X →
    ((l * a + e + 1 - T) * part (fun g => val u' φ fun i => u i ⬝ᵥ g) t T ≤ T * Nat.choose (Nat.card β) T * S (j + 1) (worth u W s)) → Chain l a e o c Q z j T P X W s →
    part (fun g => val u' φ fun i => u i ⬝ᵥ g) t (t + 1) ≤ z * Nat.choose (Nat.card β) t
  | 0, T, P, X, W, s, q, h, hR, ⟨W', s', k, r⟩ => by
    obtain rfl : T = t := q
    have := zoneStep hD ho hQ hc (by omega) k Rat.natCast_nonneg (fun g => (h fun i => u i ⬝ᵥ g).1) hR
    rw [← part_succ _ (Nat.add_zero T), S_zero, worth, show noiseWeight u (fun _ => 0) = 0 from Rat.natCast_inj.1 (by rw [noiseWeight, cn_eq]; exact Fintype.sum_eq_zero _ fun i => ind_neg (by rw [dot_zero fun _ => rfl]; decide))] at this
    obtain ⟨-, -, -, -, -, -, ⟨-, s0, -⟩, -⟩ := k
    have x := Rat.mul_nonneg s0 (pw_nonneg u fun i k => (u i ⬝ᵥ (fun _ => 0)) ≠ (u k ⬝ᵥ (fun _ => 0)))
    exact Rat.le_trans this (by rw [Rat.mul_comm z]; exact mul_le_mul_of_nonneg_left (by generalize pw u _ = y at x ⊢; keep x r; lin) Rat.natCast_nonneg)
  | j + 1, T, P, X, W, s, q, h, hR, ⟨W', s', X', k, k', r⟩ => by
    have := zoneStep hD ho hQ hc (by omega) k Rat.natCast_nonneg (fun g => (h fun i => u i ⬝ᵥ g).1) hR
    rw [← part_succ _ q] at this
    refine pass hD hN ho ha hm hQ hc ht j (T + 1) X X' W' s' (by omega) (outStep hN ha hm (by omega) k' h) ?_ r
    have n1 : (Nat.card β : ℚ) = l * a + e := by rw [hN, Rat.natCast_add, Rat.natCast_mul]
    have n3 : (T : ℚ) ≤ Nat.card β := Rat.natCast_le_natCast.2 (by omega)
    have := mul_le_mul_of_nonneg_left this (show (0 : ℚ) ≤ Nat.card β - T by keep n3; lin)
    rw [Nat.cast_succ, Rat.mul_comm (T + 1), cast_choose_succ, ← n1]
    linarith only [this]
/-- The conditions `Chain` bound the sum over all vectors of weight `t`, for a key whose zone is
given. -/
theorem split : Split := fun l a e o c Q t z s P φ W α β _ _ u hD hN h hm hQ hc ht ok => by
  have := pass (u := fun i x => u i (inl x)) (u' := fun i x => u i (inr x)) (φ := φ) hD hN (fun i => (h i).1) (fun i => (h i).2) hm hQ hc ht t 0 P φ W s (Nat.zero_add t) (inv0 _) (by
    rw [part, Fintype.sum_eq_zero _ fun g => Fintype.sum_eq_zero _ fun h => by rw [ind_neg fun q => Nat.not_lt_zero _ q.2, Rat.zero_mul], Rat.natCast_ofNat, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul]) ok
  rw [hN] at this
  refine Rat.le_trans (le_of_eq ?_) this
  rw [sum_word fun f => φ (noiseWeight u f), part, ← Fintype.sum_prod_type']
  refine (Finset.sum_equiv (Equiv.sumArrowEquivProdArrow α β Bit).symm (by simp) fun ⟨g, h⟩ _ => Eq.symm ?_).symm
  have w : (cn fun x => Sum.elim g h x = 1) = wt g + wt h := Rat.natCast_inj.1 (by rw [Rat.natCast_add, wt, wt, cn_eq, cn_eq, cn_eq, Fintype.sum_sum_type]; rfl)
  exact congr (congrArg _ (ind_congr (by show (cn fun x => Sum.elim g h x = 1) = t ↔ _; dsimp only; omega))) (congrArg φ (cn_congr fun i => by rw [dot_sum]; rfl))
end ShannonKEM.NoiseLaw
