import GowersFour.Marton.Array
/-!
# Distributions that are stuck have multidistance zero

Weight the entries of the array by `i`, by `j` and by `i + j`. Since the characteristic is `p`, the third moment is the
sum of the other two, and yet any two of them are nearly independent. The Balog–Szemerédi–Gowers lemma turns such a
triple into distributions of very small multidistance.
-/

noncomputable section

open Law

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G Ω : Type} [AddCommGroup G] {μ : ZMod p → Law G} {ρ : Law G} {K η : ℝ}

theorem growth_sum_le_prime {ν : ZMod p → Law G} (h : ∀ i, growth ρ (ν i) ≤ K) : growth ρ (∑ i, ν i) ≤ p * K := by
  simpa only [Finset.card_univ, ZMod.card] using growth_sum_le ρ .univ h

theorem multiDist_nonneg (μ : ZMod p → Law G) : 0 ≤ multiDist μ :=
  sub_nonneg.2 (Finset.expect_le Finset.univ_nonempty fun _ => entropy_le_sum μ)

theorem multiDist_const_le (ν ν' : Law G) : multiDist (fun _ : ZMod p => ν) ≤ 3 * p * d[ν ; ν'] := by
  have one : growth (-ν') ν ≤ 2 * d[ν ; ν'] := by
    have := ruzsaDist_neg ν (-ν')
    rw [neg_neg, entropy_neg_law] at this
    linarith [entropy_sub_le_ruzsaDist ν ν']
  rw [multiDist, Fintype.expect_const]
  linarith [growth_sum_le_prime fun _ : ZMod p => one, entropy_le_growth (-ν') (∑ _ : ZMod p, ν), entropy_neg_law ν',
    entropy_sub_le_ruzsaDist ν' ν, ruzsaDist_comm ν ν',
    mul_le_mul_of_nonneg_right (two_le_prime (p := p)) (ruzsaDist_nonneg ν ν')]

/-- The attempt to pass to the fibres `(X | X + Y)`, which succeeds if `X`, `Y` and `X + Y` are nearly independent in
pairs. -/
theorem Stuck.triple (h : Stuck μ ρ K η) (slow : η ≤ 1) (P : Law Ω) (X Y : Ω → G) :
    multiDist μ ≤ 4 * p * (P.mutualInfo X Y + P.mutualInfo X (fun w => X w + Y w) + P.mutualInfo Y fun w => X w + Y w) +
      η * (K + d[P.map X ; -ρ]) := by
  let Z (w : Ω) := X w + Y w
  have bsg : ((P.map Z).ex fun z => d[fibre P X Z z ; fibre P Y Z z]) ≤
      P.mutualInfo X Y + P.mutualInfo X Z + P.mutualInfo Y Z := by
    refine (balog_szemeredi_gowers P X Y).trans_eq ?_
    simp only [mutualInfo_eq, P.entropy_map_congr (fun w => (X w, Z w)) fun w => (X w, Y w),
      P.entropy_map_congr (fun w => (Y w, Z w)) fun w => (X w, Y w)]
    ring
  have tried := (P.map Z).const_le_ex fun z => (h.minimal fun _ => fibre P X Z z).trans
    (add_le_add (multiDist_const_le _ (fibre P Y Z z)) le_rfl)
  simp only [ex_add, ex_const_mul, ex_const, Fintype.expect_const] at tried
  have p0 := (prime_pos (p := p)).le
  show _ ≤ 4 * p * (P.mutualInfo X Y + P.mutualInfo X Z + P.mutualInfo Y Z) + _
  linarith [mul_le_mul_of_nonneg_left bsg p0, mul_le_mul_of_nonneg_left (ex_ruzsaDist_fibre_le P X Z (-ρ)) h.rate_nonneg,
    mul_le_mul_of_nonneg_right (slow.trans (one_lt_prime (p := p)).le) (P.mutualInfo_nonneg X Z),
    mul_nonneg p0 (P.mutualInfo_nonneg X Y), mul_nonneg p0 (P.mutualInfo_nonneg X Z),
    mul_nonneg p0 (P.mutualInfo_nonneg Y Z)]

variable [Module (ZMod p) G]

/-- The array can be read along its diagonals instead of its columns. -/
theorem moments_shear (ν : ZMod p → ZMod p → Law G) :
    ((moments ν).map fun t => (t.1, t.1 + t.2.1, t.2.2)) = moments fun s i => ν (s - i) i := by
  simp only [moments, map_sum_law (fun t : G × G × G => (t.1, t.1 + t.2.1, t.2.2))
    fun _ _ => Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _) rfl)]
  refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm)
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => by simp [add_smul]

theorem moments_transpose (ν : ZMod p → ZMod p → Law G) :
    ((moments ν).map fun t => (t.2.1, t.1, t.2.2)) = moments fun i j => ν j i := by
  simp only [moments, map_sum_law (fun t : G × G × G => (t.2.1, t.1, t.2.2)) fun _ _ => rfl]
  exact Finset.sum_comm

/-- Given the total, the first moment is still near the centre. -/
theorem Stuck.moment_near (h : Stuck μ ρ K η) :
    d[(moments fun _ => μ).map (·.1) ; -ρ] + (moments fun _ => μ).mutualInfo (·.1) (·.2.2) / 2 ≤
      (2 * p ^ 3 + p ^ 2 / 2 + 1) * K := by
  have first : growth ρ ((moments fun _ => μ).map (·.1)) ≤ p * (p * (p * (K + K))) := by
    simp only [moments, map_sum_law (fun t : G × G × G => t.1) fun _ _ => rfl, Law.map_map, smul_eq_val_smul]
    refine growth_sum_le_prime fun j => growth_sum_le_prime fun i => (growth_dilate_le ρ (μ i) i.val).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (h.growth_le i) h.centre) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 i.val_lt.le) (add_nonneg h.nonneg h.nonneg))
  have total : growth ρ ((moments fun _ => μ).map (·.2.2)) ≤ p * (p * K) := by
    simp only [moments, map_sum_law (fun t : G × G × G => t.2.2) fun _ _ => rfl]
    exact growth_sum_le_prime fun j => growth_sum_le_prime h.growth_le
  -- Two entries of the array already contribute this much entropy.
  have joint : (μ 0).entropy + (μ 1).entropy ≤ ((moments fun _ => μ).map fun t => (t.1, t.2.2)).entropy := by
    simp only [moments, map_sum_law (fun t : G × G × G => (t.1, t.2.2)) fun _ _ => rfl, Law.map_map]
    refine le_trans ?_ (entropy_le_sum _ (Finset.mem_univ (0 : ZMod p)))
    refine le_of_eq_of_le ?_ (entropy_add_le_sum _ (zero_ne_one (α := ZMod p)))
    rw [← entropy_prod]
    exact (((μ 0).prod (μ 1)).entropy_map_congr (fun w => w) fun w => (w.2, w.1 + w.2)).trans
      (congrArg entropy (ext' fun φ => by simp [ex_prod]))
  rw [ruzsaDist_neg, mutualInfo_eq]
  linarith [entropy_le_growth ρ ((moments fun _ => μ).map (·.2.2)), h.le_entropy 0, h.le_entropy 1]

/-- The multidistance is much smaller than `K`, if `η` is small. -/
theorem Stuck.multiDist_le (h : Stuck μ ρ K η) (slow : η ≤ 1) :
    multiDist μ ≤ 27 * p ^ 3 * η * K := by
  let Θ := moments fun _ : ZMod p => μ
  have rows_columns : Θ.condMutualInfo (·.1) (·.2.1) (·.2.2) ≤ 2 * p ^ 2 * η * K := h.nearly_independent fun _ => 1
  have rows_diagonals : Θ.condMutualInfo (·.1) (fun t => t.1 + t.2.1) (·.2.2) ≤ 2 * p ^ 2 * η * K := by
    rwa [show Θ = _ from (moments_shear fun _ => μ).symm, condMutualInfo_map] at rows_columns
  have columns_diagonals : Θ.condMutualInfo (·.2.1) (fun t => t.1 + t.2.1) (·.2.2) ≤ 2 * p ^ 2 * η * K := by
    have := h.nearly_independent fun s => Equiv.subLeft s
    simp only [Equiv.subLeft_apply] at this
    rw [← moments_shear fun i _ => μ i, ← moments_transpose fun _ => μ] at this
    rw [condMutualInfo_map, condMutualInfo_map] at this
    rwa [funext fun t : G × G × G => add_comm t.1 t.2.1]
  have tried := (Θ.map (·.2.2)).const_le_ex fun w => h.triple slow (Θ.cond (·.2.2 = w)) (·.1) (·.2.1)
  simp only [ex_add, ex_const_mul, ex_const, ← condMutualInfo_eq_ex] at tried
  have near := (ex_ruzsaDist_fibre_le Θ (·.1) (·.2.2) (-ρ)).trans h.moment_near
  simp only [fibre] at near
  have crude : (p : ℝ) ^ 2 / 2 + 2 ≤ p ^ 3 := by
    have two := two_le_prime (p := p)
    linarith [mul_le_mul_of_nonneg_right two (sq_nonneg (p : ℝ)), pow_le_pow_left₀ zero_le_two two 2]
  linarith [mul_le_mul_of_nonneg_right crude (mul_nonneg h.rate_nonneg h.nonneg),
    mul_le_mul_of_nonneg_left near h.rate_nonneg, mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add rows_columns rows_diagonals) columns_diagonals) (prime_pos (p := p)).le]

end GowersFour
