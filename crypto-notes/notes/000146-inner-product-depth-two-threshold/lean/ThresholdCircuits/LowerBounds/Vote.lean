import ThresholdCircuits.LowerBounds.Search
import ThresholdCircuits.LowerBounds.StrongRigidity

/-!
# No vote of the signs of a few matrices of low rank gives the Walsh–Hadamard matrix

This file chooses the parameters of the binary search. There are `m ≤ 2 ^ μ` matrices of rank below `2 ^ r`, with
entries between `1` and `2 ^ 2 ^ c` in absolute value, and `ν` is about `n ^ (1/4)`. The search has `c m` questions, an
order of magnitude has `ν c` bits, and the logarithm of every rank is `O(ν m³ μ c² r)`. Stronger rigidity says that this
is at least of order `ν²`.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

theorem divisionCost_le {k e e' t : ℕ} (he : e + 1 ≤ e') (ht : 2 ^ k ≤ t) : divisionCost k e + 2 ≤ 3 * (e' * t) := by
  have one : 1 ≤ t := Nat.one_le_two_pow.trans ht
  rw [divisionCost]
  linarith [Nat.mul_le_mul he ht, Nat.mul_le_mul_left e' one, e.zero_le]

/-- The total cost of the questions and of Newman's approximation. -/
theorem search_cost_le {A ν m μ c r k : ℕ} (hA : 0 < A) (hν : 0 < ν) (hm : 0 < m) (hμ : 0 < μ) (hc : 0 < c) (hr : 0 < r)
    (hk : 2 ^ k ≤ 2 * (A * (c * m))) :
    divisionCost k (m + r * 2 * (ν * c * (A * m) + 1) * (μ + 50) * m) +
      (divisionCost k (r * 2 * (70000 * ν * m) + 1) + 2) * (c * m) ≤
      1000000 * (A ^ 2 * (m ^ 3 * μ * c ^ 2 * r)) * ν := by
  have leaves : m + r * 2 * (ν * c * (A * m) + 1) * (μ + 50) * m + 1 ≤ 206 * (r * (ν * c * (A * m)) * μ * m) := by
    have h₁ : 0 < ν * c * (A * m) := by positivity
    generalize ν * c * (A * m) = w at h₁
    have h₂ : r * 2 * (w + 1) * (μ + 50) * m ≤ r * 2 * (2 * w) * (51 * μ) * m := by gcongr r * 2 * ?_ * ?_ * m <;> omega
    linarith [Nat.le_mul_of_pos_left m (by positivity : 0 < r * w * μ)]
  have question : r * 2 * (70000 * ν * m) + 1 + 1 ≤ 140002 * (A * μ * (r * ν * m)) := by
    have : 1 ≤ r * ν * m := Nat.succ_le_of_lt (by positivity)
    linarith [Nat.le_mul_of_pos_left (r * ν * m) (by positivity : 0 < A * μ)]
  linarith only [divisionCost_le leaves hk, Nat.mul_le_mul_right (c * m) (divisionCost_le question hk),
    Nat.zero_le (A ^ 2 * (m ^ 3 * μ * c ^ 2 * r) * ν)]

/-- At most `2 ^ μ` matrices of rank below `2 ^ r`, whose entries range over `2 ^ c` binary orders of magnitude. -/
structure Voters {n m : ℕ} (P : Fin m → Bits n → Bits n → ℝ) (μ c r : ℕ) : Prop where
  pos : 0 < m ∧ 0 < μ ∧ 0 < c ∧ 0 < r
  few : m ≤ 2 ^ μ
  rank : ∃ R, R + 1 ≤ 2 ^ r ∧ ∀ i, LowRank ℝ (P i) R
  size : ∀ i x y, 1 ≤ |P i x y| ∧ |P i x y| < 2 ^ 2 ^ c

/-- The parameters are within the budget if `U`, which is of order `m³ μ c² r`, is much smaller than `ν`. -/
theorem budget_of_large {A n ν k ℓ U : ℕ} {Z : Bits n → Bits n → Prop} (hA : 4 ≤ sparsity * A) (posA : 0 < A)
    (pos : 0 < ℓ) (upper : ν ^ 4 ≤ 16 * n) (large : 12000000 * U < ν) (room : A * ℓ ≤ 2 ^ k) (hk : 2 ^ k ≤ 2 * U)
    (most : fraction (fun x y => ¬Z x y) ≤ sparsity / 4 + 1 / A) :
    Budget Z k (1542 * (2 * ν ^ 2)) ℓ (1000000 * U * ν) where
  pos := pos
  sparse := by
    have quarter : 1 / (A : ℝ) ≤ sparsity / 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [hA]
    have thin : ((ℓ + 1 : ℕ) : ℝ) / 2 ^ k ≤ 2 * (1 / A) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by linarith only [room, Nat.mul_le_mul_left A pos] : (ℓ + 1) * A ≤ 2 * 2 ^ k)
    linarith only [most, thin, quarter]
  low := by
    have upper : (ν : ℝ) ^ 4 ≤ 16 * n := by exact_mod_cast upper
    have : (ν : ℝ) ^ 2 / 4 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith only [upper])
    have large : (12000000 * U * ν : ℝ) ≤ ν * ν := by exact_mod_cast Nat.mul_le_mul_right ν large.le
    push_cast
    linarith only [this, large]
  size := by
    have := Nat.le_mul_of_pos_left ℓ posA
    have : k + ℓ + 9 ≤ ν := by have := Nat.lt_two_pow_self (n := k); omega
    linarith only [this, Nat.mul_le_mul_right ν large.le, Nat.le_mul_self ν, ν.zero_le]

/-- With a gap of `ν c` bits, degree `O(ν m)` makes the answers accurate enough. -/
private theorem question_accuracy {ν c m : ℕ} (hν : 0 < ν) (depth : 1 ≤ c * m) :
    ((2 : ℝ) ^ (ν * c))⁻¹ ^ (70000 * ν * m) ≤
      (1 / 2) ^ (20 * (1542 * (2 * ν ^ 2)) * (c * m) + 1542 * (2 * ν ^ 2) + 2) := by
  rw [← inv_pow, ← pow_mul, one_div]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  linarith only [Nat.mul_le_mul_left (ν ^ 2) depth, Nat.one_le_pow 2 ν hν]

private theorem leaf_accuracy {m μ : ℕ} (few : m ≤ 2 ^ μ) : 2 * (m : ℝ) * (1 / 2) ^ (μ + 50) ≤ (1 / 2) ^ 49 := by
  have : (m : ℝ) * (1 / 2) ^ μ ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact_mod_cast few
  rw [pow_add]
  linarith only [this]

/-- The bound on a vote, for even `n` and in whole numbers. -/
theorem vote_bound_even (h : PolynomialExists) {A n ν m μ c r : ℕ} (hA : 4 ≤ sparsity * A) (even : Even n)
    (lower : n ≤ ν ^ 4) (upper : ν ^ 4 ≤ 16 * n) {P : Fin m → Bits n → Bits n → ℝ} (hP : Voters P μ c r)
    (vote : (Fin m → Bool) → Bool)
    (right : fraction (fun x y => innerProduct x y ≠ vote fun i => 0 < P i x y) ≤ sparsity / 4) :
    ν ≤ 12000000 * (A ^ 2 * (m ^ 3 * μ * c ^ 2 * r)) := by
  by_contra! large
  obtain ⟨⟨hm, hμ, hc, hr⟩, few, ⟨R, hR, rank⟩, size⟩ := hP
  have posA : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hA)
  have hν : 0 < ν := by omega
  have depth : 1 ≤ c * m := Nat.mul_pos hc hm
  -- The size of the blocks is a large multiple of the number of questions.
  obtain ⟨k, room, hk⟩ : ∃ k, A * (c * m) ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * (A * (c * m)) :=
    ⟨_, Nat.le_pow_clog one_lt_two _, (Nat.pow_clog_lt_mul one_lt_two (by positivity)).le⟩
  have cost := search_cost_le posA hν hm hμ hc hr hk
  have blocks : A * (c * m) ≤ A ^ 2 * (m ^ 3 * μ * c ^ 2 * r) :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < A * m ^ 2 * μ * c * r)).trans_eq (by ring)
  generalize A ^ 2 * (m ^ 3 * μ * c ^ 2 * r) = U at large cost blocks
  have certificates : ∀ᶠ N in Filter.atTop, ∃ G, IsCertificate n k (1542 * (2 * ν ^ 2)) N G := by
    have := Nat.le_mul_of_pos_left (c * m) posA
    have sixteen : 16 ≤ ν ^ 3 := le_trans (by omega) (Nat.le_self_pow three_ne_zero ν)
    have below : ν ≤ n := by linarith only [upper, Nat.mul_le_mul_left ν sixteen]
    filter_upwards [h n (by omega) k (by omega)] with N ⟨F, hF⟩
    exact ⟨_, isCertificate_composite hF (by omega) even (by linarith only [lower, n.zero_le])⟩
  -- An entry is good if the vote is right there, and no voter is near the border of two ranges.
  obtain ⟨scale, number, small, shift⟩ := exists_shift (W := 2 ^ (ν * c)) (K := A * m)
    (le_self_pow₀ one_le_two (by positivity)) (by positivity) size
  let good (x y : Bits n) := (innerProduct x y = vote fun i => 0 < P i x y) ∧
    ∀ i, InRange (2 ^ (ν * c)) (A * m) (number i x y) (scale * P i x y)
  have most : fraction (fun x y => ¬good x y) ≤ sparsity / 4 + 1 / A := by
    rw [show (m : ℝ) / (A * m : ℕ) = 1 / A by push_cast; field_simp] at shift
    exact le_trans (Law.pr_le_add _ fun p bad => (not_and_or.1 bad).imp id not_forall.1) (add_le_add right shift)
  -- Find the ranges by binary search, and apply Newman's approximation at the leaves.
  have search : IsSearch good (known c number) (c * m) _ _ :=
    ⟨⟨0, fun x y => funext fun i => known_before small (Nat.zero_le _) x y⟩, fun j hj =>
      (isQuestion_known (fun i => (rank i).const_mul scale) hR (one_le_pow₀ one_le_two) small (fun _ _ => And.right)
        _ hj).mono (question_accuracy hν depth)⟩
  refine search.not_nearRatio certificates (budget_of_large hA posA depth upper large room (by omega) most) cost
    fun v => IsNearRatio.mono ?_ (leaf_accuracy few)
  exact isNearRatio_known (vote := fun σ => if vote σ then -1 else 1) rank hR (fun σ => by split_ifs <;> simp)
    (fun x y (h : good x y) => ⟨by rw [hadamard_apply, h.1], h.2⟩) _ v

/-- **A vote that is right on nearly all entries has `m³ μ c² r = Ω(n ^ (1/4))`.** -/
theorem vote_bound (h : PolynomialExists) : ∃ C > (0 : ℝ), ∀ (n m μ c r : ℕ) (P : Fin m → Bits n → Bits n → ℝ)
    (vote : (Fin m → Bool) → Bool), Voters P μ c r →
    fraction (fun x y => innerProduct x y ≠ vote fun i => 0 < P i x y) ≤ sparsity / 16 →
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ C * (m ^ 3 * μ * c ^ 2 * r) := by
  classical
  obtain ⟨A, hA⟩ := exists_nat_ge (4 / sparsity)
  refine ⟨12000000 * A ^ 2 + 1, by positivity, fun n m μ c r P vote hP right => ?_⟩
  obtain ⟨n', e, even, le, same, restrict⟩ := exists_even_restriction n
  obtain ⟨ν, lower, upper⟩ : ∃ ν, n' ≤ ν ^ 4 ∧ ν ^ 4 ≤ 16 * n' := by
    obtain rfl | pos := n'.eq_zero_or_pos
    · exact ⟨0, le_rfl, le_rfl⟩
    refine ⟨2 ^ Nat.clog 16 n', ?_⟩
    rw [pow_right_comm]
    exact ⟨Nat.le_pow_clog (by decide) n', (Nat.pow_clog_lt_mul (by decide) pos).le⟩
  have bound := vote_bound_even h ((div_le_iff₀' sparsity_pos).1 hA) even lower upper
    (P := fun i x y => P i (e x) (e y))
    ⟨hP.pos, hP.few, hP.rank.imp fun _ => And.imp_right fun h i => (h i).comp e e, fun _ _ _ => hP.size _ _ _⟩ vote (by
      have := restrict fun x y => innerProduct x y ≠ vote fun i => 0 < P i x y
      simp only [same] at this
      linarith)
  obtain ⟨hm, hμ, hc, hr⟩ := hP.pos
  have lt : ν < (12000000 * A ^ 2 + 1) * (m ^ 3 * μ * c ^ 2 * r) := by
    linarith only [bound, (by positivity : 0 < m ^ 3 * μ * c ^ 2 * r)]
  have : n ≤ ((12000000 * A ^ 2 + 1) * (m ^ 3 * μ * c ^ 2 * r)) ^ 4 :=
    le.trans (lower.trans_lt (Nat.pow_lt_pow_left lt four_ne_zero))
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (le_of_eq_of_le (b := (n : ℝ)) ?_ (by exact_mod_cast this))
  rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
  norm_num

end ThresholdCircuits.LowerBounds
