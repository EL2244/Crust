import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Hoeffding

/-! # How many independent events happen: bounds without exponentials -/

noncomputable section

open Finset

variable {ι : Type*}

/-- An elementary symmetric sum is at most a power of the sum, over a factorial. -/
theorem Finset.factorial_mul_sum_powersetCard_prod_le (S : Finset ι) {p : ι → ℝ} (h : ∀ i, 0 ≤ p i) (k : ℕ) :
    k.factorial * ∑ T ∈ powersetCard k S, ∏ i ∈ T, p i ≤ (∑ i ∈ S, p i) ^ k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert j S hj ih =>
    cases k with
    | zero => simp
    | succ k =>
      have fresh {T : Finset ι} (hT : T ∈ powersetCard k S) : j ∉ T := fun h => hj ((mem_powersetCard.1 hT).1 h)
      have tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) : y ^ (k + 1) + (k + 1) * x * y ^ k ≤ (x + y) ^ (k + 1) := by
        induction k with
        | zero => simp [add_comm]
        | succ k ih =>
          have step := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
          have extra : 0 ≤ (k + 1) * x * x * y ^ k := by positivity
          simp only [pow_succ, Nat.cast_succ] at step ⊢
          linarith
      rw [powersetCard_succ_insert hj, sum_union (disjoint_left.2 fun T hT h => by
          obtain ⟨U, -, rfl⟩ := mem_image.1 h
          exact hj ((mem_powersetCard.1 hT).1 (mem_insert_self j U))),
        sum_image fun T hT U hU e => by rw [← erase_insert (fresh hT), e, erase_insert (fresh hU)],
        sum_congr rfl fun T hT => prod_insert (f := p) (fresh hT), ← mul_sum, sum_insert hj]
      refine le_trans ?_ (tangent (h j) (sum_nonneg fun i _ => h i) k)
      have first := ih (k + 1)
      have second := mul_le_mul_of_nonneg_left (ih k) (mul_nonneg (by positivity : (0 : ℝ) ≤ k + 1) (h j))
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.succ_eq_add_one] at first ⊢
      linarith

/-- At least `k` independent events happen with probability at most `mᵏ / k!`, where `m` is the expected number. -/
theorem Law.pr_le_card_le_pow_div_factorial [Finite ι] {A : ι → Type*} (μ : ∀ i, Law (A i)) (S : Finset ι)
    (E : ∀ i, A i → Prop) [∀ i a, Decidable (E i a)] (k : ℕ) :
    ((Law.pi μ).pr fun x => k ≤ #{i ∈ S | E i (x i)}) ≤ (∑ i ∈ S, (μ i).pr (E i)) ^ k / k.factorial := by
  refine le_trans ?_ ((le_div_iff₀' (Nat.cast_pos.2 k.factorial_pos)).2
    (S.factorial_mul_sum_powersetCard_prod_le (fun i => (μ i).pr_nonneg (E i)) k))
  simp only [← Law.pr_pi_forall_mem]
  refine (Law.pr_mono _ fun x many => ?_).trans (Law.pr_exists_mem_le _ _ _)
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq many
  exact ⟨T, mem_powersetCard.2 ⟨sub.trans (filter_subset _ _), size⟩, fun i hi => (mem_filter.1 (sub hi)).2⟩

/-! ## Uniform coins -/

section Pair
variable {Ξ Ω : Type*} [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω]

theorem pr_unif_and (E : Ξ → Prop) (E' : Ω → Prop) :
    ((unif (Ξ × Ω)).pr fun p => E p.1 ∧ E' p.2) = (unif Ξ).pr E * (unif Ω).pr E' := by
  rw [← unif_prod_unif, Law.pr_prod_and]
theorem mul_le_pr_unif_and {E : Ξ → Prop} {E' : Ω → Prop} {p p' : ℝ} (h : p ≤ (unif Ξ).pr E) (h' : p' ≤ (unif Ω).pr E')
    (h0 : 0 ≤ p') : p * p' ≤ (unif (Ξ × Ω)).pr fun ω => E ω.1 ∧ E' ω.2 :=
  (mul_le_mul h h' h0 (Law.pr_nonneg ..)).trans_eq (pr_unif_and E E').symm

/-- The mean of `M²` samples is within `1 / M` of the expectation, on average. -/
theorem ex_abs_mean_sub_le [Fintype ι] {u : Ω → ℝ} (hu : ∀ a, |u a| ≤ 1) {M : ℕ} (hM : 0 < M) (hι : Fintype.card ι = M ^ 2) :
    ((unif (ι → Ω)).ex fun ω => |(∑ i, u (ω i)) / M ^ 2 - (unif Ω).ex u|) ≤ 1 / M := by
  have pos : (0 : ℝ) < M ^ 2 := pow_pos (Nat.cast_pos.2 hM) 2
  have mean : ((unif (ι → Ω)).ex fun ω => (∑ i, u (ω i)) / M ^ 2) = (unif Ω).ex u := by
    rw [Law.ex_div_const, unif_fun, Law.ex_pi_sum _ univ fun _ => u, sum_const, card_univ, hι, nsmul_eq_mul, Nat.cast_pow,
      mul_div_cancel_left₀ _ pos.ne']
  have var : ((unif (ι → Ω)).variance fun ω => (∑ i, u (ω i)) / M ^ 2) ≤ (1 / M) ^ 2 := by
    rw [Law.variance_div_const, unif_fun, Law.variance_pi_sum _ univ fun _ => u, sum_const, card_univ, hι, nsmul_eq_mul,
      Nat.cast_pow, sq ((M : ℝ) ^ 2), mul_div_mul_left _ _ pos.ne', div_pow, one_pow]
    exact div_le_div_of_nonneg_right (Law.ex_sub_ex_sq_le _ hu) pos.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans ?_)
  simpa only [Law.variance, mean, sq_abs] using var

end Pair

variable [Finite ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem pr_unif_forall_mem (E : ∀ i, Ω i → Prop) (S : Finset ι) :
    ((unif (∀ i, Ω i)).pr fun ω => ∀ i ∈ S, E i (ω i)) = ∏ i ∈ S, (unif (Ω i)).pr (E i) := by
  rw [unif_pi, Law.pr_pi_forall_mem]
theorem pow_le_pr_forall_mem {E : ∀ i, Ω i → Prop} {W : Finset ι} {k : ℕ} {δ : ℝ} (hW : #W ≤ k) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (h : ∀ i ∈ W, δ ≤ (unif (Ω i)).pr (E i)) : δ ^ k ≤ (unif (∀ i, Ω i)).pr fun ω => ∀ i ∈ W, E i (ω i) :=
  ((pow_le_pow_of_le_one h0 h1 hW).trans_eq (prod_const δ).symm).trans
    ((prod_le_prod₀ (fun _ _ => h0) h).trans_eq (pr_unif_forall_mem E W).symm)
theorem pr_lt_card_le (E : ∀ i, Ω i → Prop) (S : Finset ι) (J : ℕ) [∀ i, DecidablePred (E i)] :
    ((unif (∀ i, Ω i)).pr fun ω => J < #{i ∈ S | E i (ω i)}) ≤ (∑ i ∈ S, (unif (Ω i)).pr (E i)) ^ (J + 1) := by
  rw [unif_pi]
  exact (Law.pr_le_card_le_pow_div_factorial _ S E (J + 1)).trans
    (div_le_self (pow_nonneg (sum_nonneg fun _ _ => Law.pr_nonneg _ _) _) (Nat.one_le_cast.2 (Nat.factorial_pos _)))
