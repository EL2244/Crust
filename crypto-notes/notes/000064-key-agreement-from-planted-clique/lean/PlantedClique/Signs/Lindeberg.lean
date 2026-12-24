import PlantedClique.Signs.LikelihoodRatio

/-!
# Only two moments matter (Lemma 13.2)

A noisy copy of a sum of many small independent vectors reveals little but their means and covariances. To see this,
replace the summands one at a time by others with the same first two moments. Each replacement changes the likelihood
ratio only through the higher moments of a short vector.

The paper divides its sums by the root of the number of summands. Here that factor is part of each summand.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I R : Type} [Fintype I] [Fintype R] {K : ℕ} {ε η : ℝ}

/-! ## The higher moments of a short vector -/

/-- The products of three or more entries of a short vector are small. -/
private theorem sum_high_products_le (pos : 0 < ε) (hε : ε ≤ 1) {e : I → ℝ} (short : l2Norm e ≤ ε) :
    ∑ S : Finset I with 3 ≤ #S, (4 / 3) ^ #S * (∏ i ∈ S, e i) ^ 2 ≤ 9 * ε ^ 6 := by
  classical
  -- Divide the vector by ε, which gains a factor of at least ε⁶ in each term.
  let x (i : I) : ℝ := 4 / 3 * e i ^ 2 / ε ^ 2
  have total : ∑ i, x i ≤ 1 + 1 := by
    rw [← sum_div, ← mul_sum, ← l2Norm_sq_real, div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (l2Norm_nonneg e) short 2, sq_nonneg ε]
  have each (S : Finset I) (high : 3 ≤ #S) : (4 / 3) ^ #S * (∏ i ∈ S, e i) ^ 2 ≤ (∏ i ∈ S, x i) * ε ^ 6 := by
    rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le hε (by omega)) (by positivity)
  calc _ ≤ ∑ S : Finset I with 3 ≤ #S, (∏ i ∈ S, x i) * ε ^ 6 := sum_le_sum fun S mem => each S (mem_filter.1 mem).2
    _ ≤ ∑ S : Finset I, (∏ i ∈ S, x i) * ε ^ 6 := sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = (∏ i, (1 + x i)) * ε ^ 6 := by rw [← sum_mul, prod_one_add, powerset_univ]
    _ ≤ Real.exp (1 + 1) * ε ^ 6 := by grw [Real.prod_one_add_le_exp_sum _ fun _ => by positivity, total]
    _ ≤ 9 * ε ^ 6 := by grw [Real.exp_add, ← sq, Real.exp_one_lt_three]; norm_num

/-- So are the moments of degree three and more of a short random vector. -/
private theorem sum_high_moments_le {μ : Law (I → ℝ)} (pos : 0 < ε) (hε : ε ≤ 1)
    (short : ∀ e ∈ μ.support, l2Norm e ≤ ε) :
    ∑ S : Finset I with 3 ≤ #S, (4 / 3) ^ #S * mixedMoment μ S ^ 2 ≤ 9 * ε ^ 6 :=
  calc _ ≤ ∑ S : Finset I with 3 ≤ #S, (4 / 3) ^ #S * μ.ex fun e => (∏ i ∈ S, e i) ^ 2 := by gcongr; exact μ.ex_sq_le _
    _ ≤ 9 * ε ^ 6 := by
        simp only [← Law.ex_const_mul, ← Law.ex_sum]
        exact μ.ex_le_const_support fun e mem => sum_high_products_le pos hε (short e mem)

/-! ## Replacing one summand -/

/-- Two random vectors of length at most `ε` have the same means, and second moments that differ by at most `η`. -/
structure Alike (ε η : ℝ) (μ ν : Law (I → ℝ)) : Prop where
  short : ∀ e ∈ μ.support, l2Norm e ≤ ε
  short' : ∀ e ∈ ν.support, l2Norm e ≤ ε
  nonneg : 0 ≤ η
  mean : ∀ i, (μ.ex fun e => e i) = ν.ex fun e => e i
  second : ∀ i j, |(μ.ex fun e => e i * e j) - ν.ex fun e => e i * e j| ≤ η

namespace Alike

variable {μ ν : Law (I → ℝ)} {a : I → ℝ}

/-- Then all their moments are nearly the same. -/
theorem sum_sq_moments_le (h : Alike ε η μ ν) (pos : 0 < ε) (hε : ε ≤ 1) :
    ∑ S, (4 / 3) ^ #S * (mixedMoment μ S - mixedMoment ν S) ^ 2 ≤ 2 * (Fintype.card I * η) ^ 2 + 36 * ε ^ 6 := by
  classical
  let term (μ : Law (I → ℝ)) (S : Finset I) : ℝ := (4 / 3) ^ #S * mixedMoment μ S ^ 2
  have each (S : Finset I) : (4 / 3) ^ #S * (mixedMoment μ S - mixedMoment ν S) ^ 2
      ≤ (if #S = 2 then 2 * η ^ 2 else 0) + if 3 ≤ #S then 2 * (term μ S + term ν S) else 0 := by
    obtain zero | one | two | more : #S = 0 ∨ #S = 1 ∨ #S = 2 ∨ 3 ≤ #S := by omega
    · simp [card_eq_zero.1 zero, mixedMoment]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 one
      simp [h.mean, mixedMoment]
    · obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 two
      have square := pow_le_pow_left₀ (abs_nonneg _) (h.second i j) 2
      norm_num [mixedMoment, two, prod_pair ne] at square ⊢
      linarith [sq_nonneg η]
    · simp only [term, ite_eq_left more, ite_eq_right (show #S ≠ 2 by omega), zero_add, ← mul_add, mul_left_comm (2 : ℝ)]
      gcongr
      linarith [sq_nonneg (mixedMoment μ S + mixedMoment ν S)]
  have pairs : (#{S : Finset I | #S = 2} : ℝ) ≤ (Fintype.card I : ℝ) ^ 2 := by
    grw [← Fintype.card_subtype, Fintype.card_finset_len, Nat.choose_le_pow, Nat.cast_pow]
  refine (sum_le_sum fun S _ => each S).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_right pairs (sq_nonneg η), sum_high_moments_le pos hε h.short,
    sum_high_moments_le pos hε h.short']

/-- So adding one or the other to the means of signs makes little difference. -/
theorem close_signs (h : Alike ε η μ ν) (pos : 0 < ε) (ha : ∀ i, |a i| ≤ 1 / 2) :
    Close (8 * ε ^ 3 + 2 * (Fintype.card I * η)) (μ.bind fun e => signs (a + e)) (ν.bind fun e => signs (a + e)) := by
  have mismatch : 0 ≤ Fintype.card I * η := mul_nonneg (Nat.cast_nonneg _) h.nonneg
  obtain large | small := le_total (1 / 2) ε
  · exact (close_one _ _).mono (by linarith [pow_le_pow_left₀ one_half_pos.le large 3])
  have entries {e : I → ℝ} (short : l2Norm e ≤ ε) (i : I) : |e i| ≤ 1 / 2 := by linarith [abs_apply_le_l2Norm e i]
  refine close_of_moments ha (fun e mem => entries (h.short e mem)) (fun e mem => entries (h.short' e mem))
    (by positivity) ((h.sum_sq_moments_le pos (by linarith)).trans ?_)
  linarith [mul_nonneg (pow_pos pos 3).le mismatch, pow_pos pos 6, sq_nonneg (Fintype.card I * η)]

/-- Spreading each entry over `K` signs keeps the lengths, and divides the second moments by `K`. -/
theorem spread_out (h : Alike ε η μ ν) (hK : 0 < K) :
    Alike ε (η / K) (μ.map fun e (q : I × Fin K) => e q.1 / √K) (ν.map fun e q => e q.1 / √K) where
  short := by simpa [Law.mem_support_map, l2Norm_spread hK] using h.short
  short' := by simpa [Law.mem_support_map, l2Norm_spread hK] using h.short'
  nonneg := div_nonneg h.nonneg K.cast_nonneg
  mean q := by simp [Law.ex_div_const, h.mean]
  second q q' := by
    simpa [div_mul_div_comm, Law.ex_div_const, ← sub_div, abs_div] using
      div_le_div_of_nonneg_right (h.second q.1 q'.1) K.cast_nonneg

/-- So the same bound holds for the signs Sg_K. -/
theorem close_spread (h : Alike ε η μ ν) (pos : 0 < ε) (hK : 0 < K) (ha : ∀ i, |a i| ≤ √K / 2) :
    Close (8 * ε ^ 3 + 2 * (Fintype.card I * η))
      (μ.bind fun e => spread K (a + e)) (ν.bind fun e => spread K (a + e)) := by
  have root : 0 < √K := by positivity
  have means (q : I × Fin K) : |a q.1 / √K| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos root, div_le_iff₀ root]
    linarith [ha q.1]
  have error : Fintype.card (I × Fin K) * (η / K) = Fintype.card I * η := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp
  simp only [spread, Pi.add_apply, add_div, ← error]
  exact (h.spread_out hK).close_signs pos means

end Alike

/-! ## Replacing all the summands -/

/-- **Lemma 13.2,** with the constant 8 in place of 4. Following Lindeberg, we replace one summand at a time. -/
theorem lindeberg {μ ν : R → Law (I → ℝ)} {η : R → ℝ} (alike : ∀ r, Alike ε (η r) (μ r) (ν r)) (pos : 0 < ε)
    (hK : 0 < K) (room : Fintype.card R * ε ≤ √K / 2) :
    Close (∑ r, (8 * ε ^ 3 + 2 * (Fintype.card I * η r)))
      ((Law.pi μ).bind fun ξ => spread K (∑ r, ξ r)) ((Law.pi ν).bind fun ξ => spread K (∑ r, ξ r)) := by
  classical
  -- In every hybrid, the summands that stay give means of at most 1/2.
  have others {S ξ} (mem : ξ ∈ (hybrid μ ν S).support) (T : Finset R) (i : I) : |(∑ r ∈ T, ξ r) i| ≤ √K / 2 := by
    have short (r : R) : l2Norm (ξ r) ≤ ε := by
      have mem := Law.mem_support_pi.1 mem r
      split_ifs at mem
      exacts [(alike r).short' _ mem, (alike r).short _ mem]
    calc _ ≤ ∑ r ∈ T, l2Norm (ξ r) := (abs_apply_le_l2Norm _ i).trans (l2Norm_sum_le _ _)
      _ ≤ #T * ε := by grw [short, sum_const, nsmul_eq_mul]
      _ ≤ √K / 2 := by grw [card_le_univ, room]
  rw [← hybrid_univ μ ν]
  suffices ∀ S : Finset R, Close (∑ r ∈ S, (8 * ε ^ 3 + 2 * (Fintype.card I * η r)))
      ((Law.pi μ).bind fun ξ => spread K (∑ r, ξ r)) ((hybrid μ ν S).bind fun ξ => spread K (∑ r, ξ r)) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Close.refl _
  | insert r S fresh ih =>
    obtain ⟨before, after⟩ := hybrid_step μ ν fresh
    rw [sum_insert fresh, add_comm, after]
    refine ih.trans ?_
    nth_rewrite 1 [before]
    simp only [Law.bind_bind, Law.map_bind, sum_update_of_mem (mem_univ r), add_comm _ (∑ _ ∈ _ \ _, _)]
    exact Close.bind_support _ fun ξ mem => (alike r).close_spread pos hK (others mem _)

end PlantedClique
