import RingLPN.Exact.Gap

/-!
# On a real instance the gap is noticeable

With probability `1 / poly(w)`, the monomials of the unknown error and those that the distinguisher adds come to exactly the
numbers at which `D` has its advantage. The paper takes the most likely number of unknown monomials. Markov's inequality
finds a likely enough one at the cost of a factor `√w` for each sample.
-/

noncomputable section
namespace RingLPN.Exact
open Complexity Finset

variable {n ℓ : ℕ} [NeZero n] {μ : ℝ}

/-- A Poisson variable with mean at most `0.9 N` takes some value below `N` with probability at least `0.1 / N`. -/
theorem exists_likely_count {N : ℕ} (h0 : 0 ≤ μ) (pos : 0 < N) (le : μ ≤ 9 / 10 * N) :
    ∃ m < N, 1 / (10 * N : ℝ) ≤ poissonMass μ m := by
  have markov := sum_le_hasSum (range N) (fun m hm => sub_nonneg.2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (not_lt.1 (mt mem_range.2 hm))) (poissonMass_nonneg h0 m)))
    ((hasSum_poissonMass_mul_self μ).sub ((hasSum_poissonMass μ).mul_right (N : ℝ)))
  obtain ⟨m, hm, likely⟩ := exists_le_of_sum_le (g := fun _ => (-(1 / 10) : ℝ)) (nonempty_range_iff.2 pos.ne')
    (markov.trans (by rw [sum_const, card_range, nsmul_eq_mul]; linarith))
  refine ⟨m, mem_range.1 hm, (div_le_iff₀ (by positivity)).2 ?_⟩
  linarith [mul_nonneg (poissonMass_nonneg h0 m) m.cast_nonneg]

/-- Conditioning on every error having exactly `m` monomials. -/
theorem poissonMass_pow_mul_le (h0 : 0 ≤ μ) (m : ℕ) {G : (Fin ℓ → R n) → ℝ} (nonneg : ∀ e, 0 ≤ G e) :
    poissonMass μ m ^ ℓ * (monomialErrors n fun _ => m).ex G ≤ ((poisson n μ).iid (Fin ℓ)).ex G := by
  have term (t : ℕ) (x : R n) : 0 ≤ poissonMass μ t * (monomials n t).mass x :=
    mul_nonneg (poissonMass_nonneg h0 t) (Law.mass_nonneg ..)
  have one (x : R n) : poissonMass μ m * (monomials n m).mass x ≤ (poisson n μ).mass x := by
    have mixture : HasSum (fun t => poissonMass μ t * (monomials n t).mass x) ((poisson n μ).mass x) := hasSum_poisson h0 _
    simpa using sum_le_hasSum {m} (fun t _ => term t x) mixture
  simp only [monomialErrors, Law.ex_eq_sum_mass _ G, Law.mass_pi, mul_sum, ← mul_assoc]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (nonneg e)
  simpa [prod_mul_distrib] using prod_le_prod₀ (s := univ) (fun i _ => term m (e i)) fun i _ => one (e i)

/-- The first half of Proposition 8.4. If the mean gap is noticeable at numbers of monomials that are close to `w`, then the
mean square of the gap is noticeable for errors with about `w / 2` monomials. -/
theorem le_meanSquare_real (D : Distinguisher n ℓ) {w : ℕ} {t : Fin ℓ → ℕ} (h0 : 0 ≤ μ) (le : μ ≤ 9 / 16 * w)
    (close : ∀ i, t i ≤ w ∧ w ≤ t i + w / 8) :
    ((monomialErrors n t).ex fun e => (unif (Fin ℓ → R n)).ex fun a => gap D a e) ^ 2 / (10 * (w + 1) ^ 2) ^ ℓ ≤
      (unif (Fin ℓ → R n)).ex fun a => ((poisson n μ).iid (Fin ℓ)).ex (meanSquare D w a) := by
  obtain ⟨m, hm, likely⟩ := exists_likely_count (N := 5 * w / 8 + 1) h0 (Nat.succ_pos _) (by
    have : (5 * w : ℝ) ≤ 8 * (5 * w / 8 + 1 : ℕ) := by exact_mod_cast (by omega : 5 * w ≤ 8 * (5 * w / 8 + 1))
    linarith)
  replace likely : 1 / (10 * (w + 1) : ℝ) ≤ poissonMass μ m := le_trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (by omega : 10 * (5 * w / 8 + 1) ≤ 10 * (w + 1)))) likely
  -- the distinguisher may choose to add exactly the missing monomials
  let u (i : Fin ℓ) : Fin (w + 1) := ⟨t i - m - w / 4, by have := close i; omega⟩
  have total : monomialErrors n t = (monomialErrors n fun _ => m) ⋆ monomialErrors n fun i => w / 4 + u i := by
    simp only [monomialErrors, ← pi_conv, ← monomials_add]
    exact congrArg Law.pi (funext fun i => congrArg _ (by have := close i; simp only [u]; omega))
  have chosen (a e : Fin ℓ → R n) : smoothGap D (fun i => w / 4 + u i) a e ^ 2 / (w + 1) ^ ℓ ≤ meanSquare D w a e :=
    le_trans (by simp [mass_unif, div_eq_inv_mul]) (Law.mass_mul_le_ex _ (fun _ => sq_nonneg _) u)
  rw [Law.ex_comm]
  refine (div_le_div_of_nonneg_right (Law.ex_sq_le ..) (by positivity)).trans ?_
  rw [← Law.ex_div_const]
  refine Law.ex_mono _ fun a => ?_
  calc _ = (1 / (10 * (w + 1) : ℝ)) ^ ℓ *
          ((monomialErrors n fun _ => m).ex (smoothGap D (fun i => w / 4 + u i) a) ^ 2 / (w + 1) ^ ℓ) := by
        rw [total, div_pow, div_mul_div_comm, ← mul_pow, one_pow, one_mul, mul_assoc, ← sq]
        rfl
    _ ≤ poissonMass μ m ^ ℓ * (monomialErrors n fun _ => m).ex (meanSquare D w a) := by
        refine mul_le_mul (by gcongr) ?_ (by positivity) (pow_nonneg (poissonMass_nonneg h0 m) ℓ)
        refine (div_le_div_of_nonneg_right (Law.ex_sq_le ..) (by positivity)).trans ?_
        rw [← Law.ex_div_const]
        exact Law.ex_mono _ (chosen a)
    _ ≤ _ := poissonMass_pow_mul_le h0 m fun _ => Law.const_le_ex _ fun _ => sq_nonneg _

end RingLPN.Exact
