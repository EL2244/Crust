import ShannonKEM.DecryptionFailures.OneBlock.SumsOverDistances
/-! This file uses Stein's method to bound the probability that many events occur in a family with
few dependencies. Its main result, `stein`, bounds the probability that a condition `C` holds and at
least `ρ` of the events occur. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon ShannonKEM.Tables
variable {ι Ξ : Type} [Fintype ι] [Fintype Ξ] {Q γ m ρ : ℕ}
/-- The test function of Stein's method for the mean `m / Q`. Its values are numerators over the
denominator `Q`. -/
def ph (Q γ m : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => min (ph Q γ m x + Q) ((γ + x * ph Q γ m x) * Q / m)
/-- The test function does not decrease. -/
theorem ph_up : ∀ x, ph Q γ m x ≤ ph Q γ m (x + 1)
  | 0 => Nat.zero_le _
  | x + 1 => by
    have a := ph_up x
    have := Nat.div_le_div_right (c := m) (Nat.mul_le_mul_right Q (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_succ x) a) γ))
    have e : ph Q γ m (x + 1) ≤ (γ + x * ph Q γ m x) * Q / m := Nat.min_le_right ..
    exact Nat.le_min.2 ⟨Nat.le_add_right .., Nat.le_trans e this⟩
/-- In `k` steps it grows by at most `k`, in units of `Q`. -/
theorem ph_le (x : ℕ) : ∀ k, ph Q γ m x ≤ ph Q γ m (x + k) ∧ ph Q γ m (x + k) ≤ ph Q γ m x + k * Q
  | 0 => ⟨Nat.le_refl _, Nat.le_add_right ..⟩
  | k + 1 => ⟨Nat.le_trans (ph_le x k).1 (ph_up _), Nat.le_trans (Nat.min_le_left ..) (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right (ph_le x k).2 _)⟩
/-- The same holds when it is continued as a constant from `ρ` on. -/
theorem ph_lip {x y k : ℕ} (q : x ≤ y + k) : ph Q γ m (min x ρ) ≤ ph Q γ m (min y ρ) + k * Q := by
  obtain ⟨j, e⟩ := Nat.le.dest (show min x ρ ≤ min y ρ + k by omega)
  exact Nat.le_trans (e ▸ (ph_le _ j).1) (ph_le _ k).2
attribute [local irreducible] avg cn
/-- An event `r` that is not free (`¬ Fr r`) is linked by `Lk` to all the others. A free event `r`
is independent of `C` and of the events that are not linked to it, in the sense of `ap`: given `C`
and the number of those events that occur, it has probability at most `p r`. -/
theorem stein (C : Ξ → Prop) (A : Ξ → ι → Prop) (Fr : ι → Prop) (Lk : ι → ι → Prop) (p : ι → ℚ) (p0 : ∀ r, 0 ≤ p r) (hm : (∑ i, p i) * Q ≤ m) (hr : m ≤ ρ * Q) (al : ∀ r s, ¬ Fr r → Lk r s)
    (ap : ∀ r, Fr r → ∀ ψ : ℕ → ℕ, (avg fun ξ => ind (A ξ r) * (ind (C ξ) * ψ (cn fun s => ¬ Lk r s ∧ A ξ s))) ≤ p r * avg fun ξ => ind (C ξ) * ψ (cn fun s => ¬ Lk r s ∧ A ξ s)) :
    (γ * Q + (ρ * Q - m) * ph Q γ m ρ : ℕ) * (Pr fun ξ => C ξ ∧ ρ ≤ cn (A ξ)) ≤ Q * (γ * Pr C + (ph Q γ m 1 * (avg fun ξ => ind (C ξ) * (cn fun r => ¬ Fr r ∧ A ξ r : ℕ)) +
      Q * avg fun ξ => ind (C ξ) * (cn fun i : ι × ι => (i.1 ≠ i.2 ∧ Lk i.1 i.2) ∧ A ξ i.1 ∧ A ξ i.2 : ℕ))) := by
  have nn (q : Prop) (x : ℕ) := Rat.mul_nonneg (ind_nonneg q) (Rat.natCast_nonneg (a := x))
  have big {x} (q : ρ ≤ x) : γ * Q + (ρ * Q - m) * ph Q γ m ρ + m * ph Q γ m (min (x + 1) ρ) ≤ (γ + x * ph Q γ m (min x ρ)) * Q := by
    rw [Nat.min_eq_right q, Nat.min_eq_right (by omega), Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr, Nat.add_mul, Nat.mul_right_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)) _
  have all (x) : m * ph Q γ m (min (x + 1) ρ) ≤ (γ + x * ph Q γ m (min x ρ)) * Q := if q : ρ ≤ x then Nat.le_trans (Nat.le_add_left ..) (big q) else by
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) (Nat.mul_div_le ..)
  refine Rat.le_trans (markov (f := fun ξ => ind (C ξ) * ((γ + cn (A ξ) * ph Q γ m (min (cn (A ξ)) ρ)) * Q - m * ph Q γ m (min (cn (A ξ) + 1) ρ) : ℕ)) (fun _ => nn ..) fun ξ q => by
    rw [ind_pos q.1, Rat.one_mul]; exact Rat.natCast_le_natCast.2 (Nat.le_sub_of_add_le (big q.2))) ?_
  have k : (avg fun ξ => ind (C ξ) * ((cn (A ξ) : ℕ) * (ph Q γ m (min (cn (A ξ)) ρ) : ℕ))) ≤ (∑ i, p i) * (avg fun ξ => ind (C ξ) * (ph Q γ m (min (cn (A ξ) + 1) ρ) : ℕ)) +
      (ph Q γ m 1 * (avg fun ξ => ind (C ξ) * (cn fun r => ¬ Fr r ∧ A ξ r : ℕ)) + Q * avg fun ξ => ind (C ξ) * (cn fun i : ι × ι => (i.1 ≠ i.2 ∧ Lk i.1 i.2) ∧ A ξ i.1 ∧ A ξ i.2 : ℕ)) := by
    rw [avg_congr fun ξ => by rw [cn_eq (A ξ), Finset.sum_mul, Finset.mul_sum], avg_sum, avg_congr (f := fun ξ => ind (C ξ) * (cn fun r => ¬ Fr r ∧ A ξ r : ℕ)) fun ξ => by rw [cn_eq, Finset.mul_sum], avg_sum,
      avg_congr (f := fun ξ => ind (C ξ) * (cn fun i : ι × ι => _ : ℕ)) fun ξ => by rw [cn_eq, Fintype.sum_prod_type, Finset.mul_sum], avg_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Rat.add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => Rat.le_trans (avg_le (g := fun ξ => ind (A ξ r) * (ind (C ξ) * (ph Q γ m (min ((cn fun s => ¬ Lk r s ∧ A ξ s) + 1) ρ) : ℕ)) +
      Q * (ind (C ξ) * (∑ s, ind ((r ≠ s ∧ Lk r s) ∧ A ξ r ∧ A ξ s)))) fun ξ => ?_) ?_
    · rw [← cn_eq]
      by_cases q : A ξ r
      · have a := cn_split (A ξ) (Lk r)
        have b := cn_split (fun s => Lk r s ∧ A ξ s) (r = ·)
        have c : (cn fun s => r = s ∧ Lk r s ∧ A ξ s) ≤ 1 := Nat.le_of_not_lt fun w => let ⟨_, x, y⟩ := other_of w r; x y.1.symm
        have d : (cn fun s => ¬ r = s ∧ Lk r s ∧ A ξ s) = cn fun s => (r ≠ s ∧ Lk r s) ∧ A ξ r ∧ A ξ s := cn_congr fun s => by simp only [q, true_and, and_assoc]
        have := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (ph_lip (Q := Q) (γ := γ) (m := m) (ρ := ρ) (show cn (A ξ) ≤ (cn fun s => ¬ Lk r s ∧ A ξ s) + 1 + cn fun s => (r ≠ s ∧ Lk r s) ∧ A ξ r ∧ A ξ s by omega))) (ind_nonneg (C ξ))
        rw [Rat.natCast_add, Rat.natCast_mul] at this
        rw [ind_pos q]; keep this; lin
      · rw [ind_neg q, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero, Rat.zero_add]; exact Rat.mul_nonneg Rat.natCast_nonneg (nn ..)
    rw [avg_add, avg_mul]
    refine add_le_add ?_ Rat.le_refl
    by_cases q : Fr r
    · refine Rat.le_trans (ap r q fun x => ph Q γ m (min (x + 1) ρ)) (Rat.le_trans (le_of_eq (Rat.add_zero _).symm) (add_le_add (mul_le_mul_of_nonneg_left (avg_le fun ξ => mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 ?_) (ind_nonneg _)) (p0 r))
        (Rat.mul_nonneg Rat.natCast_nonneg (avg_nonneg fun _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)))))
      simpa using ph_lip (Q := Q) (γ := γ) (m := m) (ρ := ρ) (k := 0) (Nat.succ_le_succ (cn_inj id (fun _ _ => id) fun s (w : ¬ Lk r s ∧ A ξ s) => w.2))
    · rw [← avg_mul (ph Q γ m 1)]
      refine Rat.le_trans (avg_le fun ξ => ?_) (Rat.le_trans (le_of_eq (Rat.zero_add _).symm) (add_le_add (Rat.mul_nonneg (p0 r) (avg_nonneg fun _ => nn ..)) Rat.le_refl))
      have z : (cn fun s => ¬ Lk r s ∧ A ξ s) = 0 := Nat.eq_zero_of_not_pos fun w => let ⟨s, x⟩ := some_of w; x.1 (al r s q)
      obtain ⟨j, e⟩ := Nat.le.dest (Nat.min_le_left 1 ρ)
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (e ▸ (ph_le (Q := Q) (γ := γ) (m := m) (min 1 ρ) j).1 :)) (ind_nonneg (C ξ))) (ind_nonneg (A ξ r))
      rw [z, ind_and, ind_pos q]
      exact Rat.le_trans this (le_of_eq (by keep; lin))
  have k := mul_le_mul_of_nonneg_left k (Rat.natCast_nonneg (a := Q))
  have j := Rat.mul_le_mul_of_nonneg_right hm (avg_nonneg fun ξ => nn (C ξ) (ph Q γ m (min (cn (A ξ) + 1) ρ)))
  rw [avg_congr (g := fun ξ => Q * γ * ind (C ξ) + Q * (ind (C ξ) * ((cn (A ξ) : ℕ) * (ph Q γ m (min (cn (A ξ)) ρ) : ℕ))) - m * (ind (C ξ) * (ph Q γ m (min (cn (A ξ) + 1) ρ) : ℕ))) fun ξ => by
    simp only [Nat.cast_sub (all _), Rat.natCast_mul, Rat.natCast_add]; keep; lin, avg_sub, avg_add, avg_mul, avg_mul, avg_mul, ← Pr]
  keep k j; lin
end ShannonKEM.Slots
