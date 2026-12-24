import Shared.Probability.Concentration.Hoeffding

/-! # Tail bounds in the form "except with probability `2⁻ᵀ`" -/

noncomputable section

open Real Finset

private theorem two_pow_le_exp_natCast (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) n

section Rules

/-- Under the uniform law, the probability of the event `P` is at most `2 ^ (-T)`. -/
def Rare {Ω : Type} [Finite Ω] [Nonempty Ω] (T : ℕ) (P : Ω → Prop) : Prop := (unif Ω).pr P ≤ 1 / 2 ^ T

variable {Ω X : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {T T' : ℕ} {P P' : Ω → Prop}

theorem rare_iff_card_filter {Ω : Type} [Fintype Ω] [Nonempty Ω] {P : Ω → Prop} [DecidablePred P] :
    Rare T P ↔ (Finset.univ.filter P).card * 2 ^ T ≤ Fintype.card Ω := by
  rw [Rare, pr_unif, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
  norm_cast

theorem Rare.mono (h : Rare T P) (hP : ∀ ω, P' ω → P ω) : Rare T P' := (Law.pr_mono _ hP).trans h

theorem Rare.of_le (h : Rare T P) (hT : T' ≤ T) : Rare T' P :=
  h.trans (one_div_pow_le_one_div_pow_of_le one_le_two hT)

theorem rare_of_forall_not (T : ℕ) (h : ∀ ω, ¬P ω) : Rare T P := by simp [Rare, Law.pr, h]

theorem Rare.or (h : Rare (T + 1) P) (h' : Rare (T + 1) P') : Rare T fun ω => P ω ∨ P' ω :=
  (Law.pr_or_le _ _ _).trans ((add_le_add h h').trans_eq (by field_simp; ring))

/-- Union bound for a family of at most `2 ^ k` events. -/
theorem Rare.exists_mem {σ : Type} {k : ℕ} (s : Finset σ) (hs : s.card ≤ 2 ^ k) {Q : σ → Ω → Prop}
    (h : ∀ j ∈ s, Rare (T + k) (Q j)) : Rare T fun ω => ∃ j ∈ s, Q j ω :=
  calc ((unif Ω).pr fun ω => ∃ j ∈ s, Q j ω) ≤ (unif Ω).pr fun ω => ∃ j : s, Q j ω :=
        Law.pr_mono _ fun _ ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩
    _ ≤ Fintype.card s * (1 / 2 ^ (T + k)) := Law.pr_exists_le_card_mul_const _ fun j => h j j.2
    _ ≤ 2 ^ k * (1 / 2 ^ (T + k)) := by
        gcongr
        exact_mod_cast (Fintype.card_coe s).trans_le hs
    _ = 1 / 2 ^ T := by field_simp; ring

/-- Rarity is preserved when the sample space is changed by a bijection. -/
theorem Rare.comp_equiv (e : X ≃ Ω) (h : Rare T P) : Rare T fun ω => P (e ω) := by
  rwa [Rare, ← pr_law, law_bijective e.bijective]

/-- If an event on a product is rare in each fiber over the first factor, then it is rare. -/
theorem Rare.prod {Q : X → Ω → Prop} (h : ∀ x, Rare T (Q x)) : Rare T fun p : X × Ω => Q p.1 p.2 :=
  (pr_unif_prod _).trans_le ((unif X).ex_le_const h)

/-- A rare event, read on the first coordinate of a tuple alone, stays rare. -/
theorem Rare.head {d : ℕ} (h : Rare T P) : Rare T fun ω : Fin (d + 1) → Ω => P (ω 0) :=
  (Rare.prod (X := Fin d → Ω) fun _ => h).comp_equiv
    ((Fin.consEquiv fun _ => Ω).symm.trans (Equiv.prodComm _ _))

/-- If an event is rare for each fixed value of the first coordinate, then it is rare. -/
theorem Rare.tail {d : ℕ} {Q : Ω → (Fin d → Ω) → Prop} (h : ∀ ω₀, Rare T (Q ω₀)) :
    Rare T fun ω : Fin (d + 1) → Ω => Q (ω 0) (Fin.tail ω) :=
  (Rare.prod h).comp_equiv (Fin.consEquiv fun _ => Ω).symm

/-- Averaging argument: when the event is rare at each point, there is a coin string for which few points
are bad. -/
theorem exists_rare_of_forall_rare {Q : X → Ω → Prop} (h : ∀ x, Rare T (Q x)) : ∃ ω, Rare T fun x => Q x ω :=
  ((unif Ω).exists_le_ex fun ω => (unif X).pr fun x => Q x ω).imp fun _ hω =>
    hω.trans ((pr_unif_prod _).ge.trans ((Rare.prod h).comp_equiv (Equiv.prodComm _ _)))

/-- If an event has probability at most one half, there is an outcome at which it does not hold. -/
theorem exists_not_of_rare (h : Rare 1 P) : ∃ ω, ¬P ω := by
  by_contra! all
  norm_num [Rare, Law.pr, all] at h

end Rules

/-- Chernoff bound: given at least `2 Q (T + t)` independent events, each of probability at least `1 / Q`,
it is rare that no more than `t` of them occur. -/
theorem rare_card_le {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] {E : Ω → Prop} [DecidablePred E] {Q T t : ℕ}
    (hQ : 0 < Q) (hE : 1 / (Q : ℝ) ≤ (unif Ω).pr E) (hι : 2 * Q * (T + t) ≤ Fintype.card ι) :
    Rare T fun ω : ι → Ω => #{i | E (ω i)} ≤ t := by
  let φ (ω : Ω) : ℝ := if E ω then 1 / 2 else 1
  have nonneg (ω) : 0 ≤ φ ω := by simp only [φ]; split_ifs <;> positivity
  have factor : (unif Ω).ex φ ≤ Real.exp (-(1 / (2 * Q))) := by
    have affine : φ = fun ω => 1 - 1 / 2 * if E ω then 1 else 0 := by
      funext ω
      simp only [φ]
      split_ifs <;> norm_num
    have half : (1 : ℝ) / (2 * Q) = 1 / 2 * (1 / Q) := by field_simp
    rw [affine, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    linarith [Real.add_one_le_exp (-(1 / (2 * Q)))]
  have moment : ((unif (ι → Ω)).ex fun ω => ∏ i, φ (ω i)) ≤ 1 / 2 ^ (T + t) :=
    calc ((unif (ι → Ω)).ex fun ω => ∏ i, φ (ω i)) = (unif Ω).ex φ ^ Fintype.card ι := by
          rw [ex_unif_prod (Ω := fun _ : ι => Ω) fun _ => φ, prod_const, card_univ]
      _ ≤ Real.exp (-(1 / (2 * Q))) ^ Fintype.card ι := pow_le_pow_left₀ (Law.ex_nonneg _ _ nonneg) factor _
      _ ≤ Real.exp (-(T + t : ℕ)) := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_one_div,
            le_div_iff₀ (by positivity), mul_comm]
          exact_mod_cast hι
      _ ≤ 1 / 2 ^ (T + t) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (two_pow_le_exp_natCast _)
  calc _ ≤ (unif (ι → Ω)).pr fun ω => (1 / 2) ^ t ≤ ∏ i, φ (ω i) := by
        refine Law.pr_mono _ fun ω hω => ?_
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω
    _ ≤ 1 / 2 ^ (T + t) / (1 / 2) ^ t :=
        (Law.pr_ge_le _ (fun ω => prod_nonneg fun i _ => nonneg (ω i)) (by positivity)).trans (by gcongr)
    _ = 1 / 2 ^ T := by
        rw [pow_add, one_div_pow]
        field_simp

/-- Chernoff bound: if the exponential moment is sub-Gaussian with variance proxy `a`, the tail is bounded by
`exp (-t ^ 2 / (2 a))`. -/
theorem rare_lt_of_ex_exp_le {Ω : Type} [Finite Ω] [Nonempty Ω] {S : Ω → ℝ} {a t : ℝ} {T : ℕ} (ha : 0 < a)
    (ht : 0 ≤ t) (h : 2 * a * T ≤ t ^ 2) (hS : ∀ l : ℝ, ((unif Ω).ex fun ω => exp (l * S ω)) ≤ exp (l ^ 2 * a / 2)) :
    Rare T fun ω => t < S ω := by
  have hT : (T : ℝ) + (t / a) ^ 2 * a / 2 ≤ t / a * t := by
    have : (T : ℝ) ≤ t ^ 2 / (2 * a) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine (add_le_add_left this _).trans_eq ?_
    field_simp
    ring
  have hpow : (2 : ℝ) ^ T ≤ exp T := two_pow_le_exp_natCast T
  calc ((unif Ω).pr fun ω => t < S ω) ≤ (unif Ω).pr fun ω => exp (t / a * t) ≤ exp (t / a * S ω) :=
        Law.pr_mono _ fun ω hω => exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.le (div_nonneg ht ha.le))
    _ ≤ exp ((t / a) ^ 2 * a / 2) / exp (t / a * t) :=
        (Law.pr_ge_le _ (fun _ => (exp_pos _).le) (exp_pos _)).trans (by gcongr; exact hS _)
    _ ≤ 1 / exp T := by
        rw [div_le_div_iff₀ (exp_pos _) (exp_pos _), one_mul, ← exp_add, add_comm]
        exact exp_le_exp.2 hT
    _ ≤ 1 / 2 ^ T := by gcongr

variable {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] {y : α → ℝ} {w : ι → ℝ}

/-- The bound on the exponential moment of the weighted sum. -/
theorem ex_exp_sum_le (h1 : ∀ a, |y a| ≤ 1) (h0 : ∑ a, y a = 0) (w : ι → ℝ) (l : ℝ) :
    ((unif (ι → α)).ex fun X => exp (l * ∑ i, w i * y (X i))) ≤ exp (l ^ 2 * (∑ i, w i ^ 2) / 2) := by
  have factor (c : ℝ) : ((unif α).ex fun a => exp (c * y a)) ≤ exp (c ^ 2 / 2) := by
    simpa [show (unif α).ex y = 0 by rw [ex_unif, h0, zero_div]] using
      Law.subGaussian_of_abs_le (μ := unif α) (fun a _ => h1 a) c
  simp only [Finset.mul_sum, Finset.sum_div, exp_sum, ← mul_assoc, ← mul_pow]
  rw [ex_unif_prod fun i a => exp (l * w i * y a)]
  exact Finset.prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) fun _ _ => factor _

/-- The two-sided form of Hoeffding's inequality. -/
theorem rare_lt_abs_sum (h1 : ∀ a, |y a| ≤ 1) (h0 : ∑ a, y a = 0) {a t : ℝ} {T : ℕ} (ha : 0 < a) (ht : 0 ≤ t)
    (h : 2 * a * (T + 1 : ℕ) ≤ t ^ 2) (hw : ∑ i, w i ^ 2 ≤ a) :
    Rare T fun X : ι → α => t < |∑ i, w i * y (X i)| := by
  have upper {y : α → ℝ} (h1 : ∀ a, |y a| ≤ 1) (h0 : ∑ a, y a = 0) :
      Rare (T + 1) fun X : ι → α => t < ∑ i, w i * y (X i) :=
    rare_lt_of_ex_exp_le ha ht h fun l => (ex_exp_sum_le h1 h0 w l).trans (by gcongr)
  exact ((upper h1 h0).or (upper (y := fun a => -y a) (by simpa using h1) (by simpa using h0))).mono
    fun X hX => by simpa using lt_abs.1 hX

omit [Fintype α] in
/-- The empirical frequency of an event in a sample is rarely far from its probability. -/
theorem rare_lt_abs_pr_sub {K : Type} [Fintype K] [Nonempty K] [Finite α] (E : α → Prop) {S T : ℕ} (hS : 0 < S)
    (h : 2 * S ^ 2 * (T + 1) ≤ Fintype.card K) :
    Rare T fun X : K → α => 1 / (S : ℝ) < |((unif K).pr fun k => E (X k)) - (unif α).pr E| := by
  classical
  have := Fintype.ofFinite α
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have tail := rare_lt_abs_sum (w := fun _ : K => 1) (y := fun a => (if E a then 1 else 0) - (unif α).pr E)
    (t := Fintype.card K / S) (T := T)
    (fun a => by
      have := (unif α).pr_nonneg E
      have := (unif α).pr_le_one E
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
    (by simp [pr_unif, mul_div_cancel₀ _ hα.ne']) hK (by positivity)
    (by
      have h' : (2 : ℝ) * S ^ 2 * (T + 1 : ℕ) ≤ Fintype.card K := by exact_mod_cast h
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith)
    (by simp)
  refine tail.mono fun X hX => ?_
  have sum : ∑ k, 1 * ((if E (X k) then 1 else 0) - (unif α).pr E) =
      Fintype.card K * (((unif K).pr fun k => E (X k)) - (unif α).pr E) := by
    simp [pr_unif K, mul_sub, mul_div_cancel₀ _ hK.ne']
  rw [sum, abs_mul, abs_of_pos hK, div_eq_mul_one_div]
  gcongr

omit [Fintype α] in
/-- Lower tail bound for a sum of independent samples of a variable that takes values in `[0, L]` and has mean
at least `k`. -/
theorem rare_sum_add_lt [Nonempty ι] [Finite α] {N : α → ℝ} {L k a : ℝ} {T : ℕ} (hL : 0 < L) (h0 : ∀ x, 0 ≤ N x)
    (h1 : ∀ x, N x ≤ L) (hk : k ≤ (unif α).ex N) (ha : 0 ≤ a) (h : 2 * Fintype.card ι * L ^ 2 * (T + 1) ≤ a ^ 2) :
    Rare T fun X : ι → α => ∑ i, N (X i) + a < Fintype.card ι * k := by
  have := Fintype.ofFinite α
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have tail := rare_lt_abs_sum (w := fun _ : ι => L) (y := fun x => (N x - (unif α).ex N) / L)
    (a := Fintype.card ι * L ^ 2) (T := T)
    (fun x => by
      have := (unif α).ex_nonneg N h0
      have := ((unif α).ex_mono h1).trans_eq (Law.ex_const ..)
      rw [abs_div, abs_of_pos hL, div_le_one hL, abs_le]
      constructor <;> linarith [h0 x, h1 x])
    (by simp [← Finset.sum_div, ex_unif, mul_div_cancel₀ _ hα.ne'])
    (by positivity) ha (by push_cast; linarith) (by simp)
  refine tail.mono fun X hX => lt_abs.2 (.inr ?_)
  simp only [mul_div_cancel₀ _ hL.ne', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hk hι.le]
