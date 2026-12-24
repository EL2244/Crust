import SmallMemory.Polynomials.Markov
import SmallMemory.Paths.Touching
import Shared.Quantum.Queries.Degree
import Shared.Probability.Concentration.CountingEvents

/-!
# Varying the rate (Steps 2 and 3 of Section 7.2)

A direct product theorem for search that uses only the degree. A bounded polynomial of low degree that is small when fewer than `r`
of its bits are set is also small on average when each bit is set with a small probability. For if we multiply these probabilities by
a *rate*, the average is a polynomial in the rate that is bounded on a long range, and its first `r` coefficients are small.
-/

noncomputable section
namespace SmallMemory
open Finset Polynomial Real Shared.Quantum
variable {ι K : Type} {D r : ℕ} {P F : (ι → Bool) → ℝ} {p : ι → ℝ} {M η δ : ℝ}

/-- `P` is a polynomial of degree at most `D` in the bits `β`: a sum of functions that read at most `D` bits each. -/
abbrev HasDegree {V : Type} [AddCommMonoid V] (D : ℕ) (P : (ι → Bool) → V) : Prop := DegreeIn (fun β : ι → Bool => β) D P

/-- `F` is everywhere within `δ` of a bounded polynomial of degree `D`, as in (7.2). -/
def NearDegree (D : ℕ) (δ : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∃ P : (ι → Bool) → ℝ, HasDegree D P ∧ ∀ β, |P β| ≤ 1 ∧ |P β - F β| ≤ δ

theorem NearDegree.mono {δ' : ℝ} (h : NearDegree D δ F) (le : δ ≤ δ') : NearDegree D δ' F :=
  h.imp fun _ h => ⟨h.1, fun β => ⟨(h.2 β).1, (h.2 β).2.trans le⟩⟩

theorem NearDegree.ex (μ : Law K) {δ : K → ℝ} {F : K → (ι → Bool) → ℝ} (h : ∀ k, NearDegree D (δ k) (F k)) :
    NearDegree D (μ.ex δ) fun β => μ.ex fun k => F k β := by
  choose P degree near using h
  exact ⟨_, DegreeIn.ex μ fun k _ => degree k, fun β =>
    ⟨μ.abs_ex_le_const fun k => (near k β).1, μ.abs_ex_sub_le fun k => (near k β).2⟩⟩

variable [DecidableEq ι]

/-- The coefficient of the product of the bits in `Γ`. It is an alternating sum of the values at the points supported in `Γ`. -/
def coefficient (P : (ι → Bool) → ℝ) (Γ : Finset ι) : ℝ := touching (fun B => P fun i => i ∈ B) Γ

theorem coefficient_eq_zero (degree : HasDegree D P) {Γ : Finset ι} (large : D < #Γ) : coefficient P Γ = 0 := by
  induction degree with
  | reads S small reads =>
    obtain ⟨i, hi, unread⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt large)
    exact touching_eq_zero hi fun B => reads _ _ fun j hj => by simp [show j ≠ i from fun e => unread (e ▸ hj)]
  | add _ _ h₁ h₂ => exact touching_add.trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))

variable [Fintype ι]

theorem ex_eq_sum_coefficient (P : (ι → Bool) → ℝ) (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1) :
    (Law.pi fun i => coin (p i)).ex P = ∑ Γ, coefficient P Γ * ∏ i ∈ Γ, p i := by
  have expand (β : ι → Bool) : P β = ∑ Γ, coefficient P Γ * if ∀ i ∈ Γ, β i = true then 1 else 0 := by
    have := sum_touching (fun B => P fun i => i ∈ B) (univ.filter fun i => β i)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    exact (this.trans (by simp)).symm.trans (sum_congr (Finset.ext fun Γ => by simp [subset_iff]) fun _ _ => rfl)
  rw [Law.ex_congr _ expand, Law.ex_sum]
  refine sum_congr rfl fun Γ _ => ?_
  rw [Law.ex_const_mul, ← Law.pr_eq, Law.pr_pi_forall_mem _ Γ fun _ b => b = true]
  simp only [pr_coin (p0 _) (p1 _)]

/-- The mean of `P` as a polynomial in the rate. -/
def inRate (P : (ι → Bool) → ℝ) (p : ι → ℝ) : ℝ[X] := ∑ Γ, monomial #Γ (coefficient P Γ * ∏ i ∈ Γ, p i)

theorem eval_inRate {x : ℝ} (p0 : ∀ i, 0 ≤ x * p i) (p1 : ∀ i, x * p i ≤ 1) :
    (inRate P p).eval x = (Law.pi fun i => coin (x * p i)).ex P := by
  rw [ex_eq_sum_coefficient P p0 p1, inRate, eval_finsetSum]
  exact sum_congr rfl fun Γ _ => by rw [eval_monomial, prod_mul_distrib, prod_const]; ring

theorem coeff_inRate (k : ℕ) : (inRate P p).coeff k = ∑ Γ ∈ powersetCard k univ, coefficient P Γ * ∏ i ∈ Γ, p i := by
  simp only [inRate, finsetSum_coeff, coeff_monomial, ← sum_filter]
  exact sum_congr (Finset.ext fun Γ => by simp [mem_powersetCard]) fun _ _ => rfl

/-- **Step 2: the coefficients of low degree.** -/
theorem abs_coeff_inRate_le (p0 : ∀ i, 0 ≤ p i) (η0 : 0 ≤ η) (small : ∀ β : ι → Bool, #{i | β i} < r → |P β| ≤ η) {k : ℕ}
    (hk : k < r) : |(inRate P p).coeff k| ≤ (2 * ∑ i, p i) ^ k / k.factorial * η :=
  calc |(inRate P p).coeff k| ≤ ∑ Γ ∈ powersetCard k univ, 2 ^ k * η * ∏ i ∈ Γ, p i := by
        rw [coeff_inRate]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ hΓ => ?_)
        obtain ⟨-, rfl⟩ := mem_powersetCard.1 hΓ
        have nonneg := prod_nonneg fun i (_ : i ∈ Γ) => p0 i
        rw [abs_mul, abs_of_nonneg nonneg]
        exact mul_le_mul_of_nonneg_right
          (touching_le (normAddGroupSeminorm ℝ) fun B hB => small _ (by simpa using (card_le_card hB).trans_lt hk)) nonneg
    _ ≤ 2 ^ k * η * ((∑ i, p i) ^ k / k.factorial) := by
        rw [← mul_sum]
        gcongr
        exact (le_div_iff₀' (by positivity)).2 (factorial_mul_sum_powersetCard_prod_le univ p0 k)
    _ = _ := by ring

/-- **Step 3: varying the rate** between `0` and `M`. -/
theorem ex_le_of_hasDegree (degree : HasDegree D P) (bounded : ∀ β, |P β| ≤ 1) (hr : 1 ≤ r)
    (small : ∀ β : ι → Bool, #{i | β i} < r → |P β| ≤ η) (hM : 1 ≤ M) (p0 : ∀ i, 0 ≤ p i) (rare : ∀ i, M * p i ≤ 1) :
    (Law.pi fun i => coin (p i)).ex P ≤ exp (2 * ∑ i, p i) * η + (exp 1 ^ 2 * D ^ 2 / (M * r ^ 2)) ^ r := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans (small (fun _ => false) (by simp; omega))
  have eval (x : ℝ) (x0 : 0 ≤ x) (xM : x ≤ M) := eval_inRate (P := P) (fun i => mul_nonneg x0 (p0 i))
    fun i => (mul_le_mul_of_nonneg_right xM (p0 i)).trans (rare i)
  have low : (inRate P p).natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [coeff_inRate]
    exact sum_eq_zero fun Γ hΓ => by rw [coefficient_eq_zero degree ((mem_powersetCard.1 hΓ).2 ▸ hk), zero_mul]
  have markov := eval_one_le low hM (fun x x0 xM => eval x x0 xM ▸ Law.abs_ex_le_const _ bounded) hr
  simp only [eval 1 zero_le_one hM, one_mul] at markov
  refine markov.trans (add_le_add ?_ le_rfl)
  refine (sum_le_sum fun k hk => abs_coeff_inRate_le p0 η0 small (mem_range.1 hk)).trans ?_
  rw [← sum_mul]
  gcongr
  exact sum_le_exp_of_nonneg (mul_nonneg two_pos.le (sum_nonneg fun i _ => p0 i)) r

/-- The same for a function that is only near a polynomial. -/
theorem NearDegree.ex_le (near : NearDegree D δ F) (hr : 1 ≤ r) (small : ∀ β : ι → Bool, #{i | β i} < r → |F β| ≤ η)
    (hM : 1 ≤ M) (p0 : ∀ i, 0 ≤ p i) (rare : ∀ i, M * p i ≤ 1) :
    (Law.pi fun i => coin (p i)).ex F ≤ (exp 1 ^ 2 * D ^ 2 / (M * r ^ 2)) ^ r + exp (2 * ∑ i, p i) * (η + 2 * δ) := by
  obtain ⟨P, degree, hP⟩ := near
  have main := ex_le_of_hasDegree (η := η + δ) degree (fun β => (hP β).1) hr
    (fun β hβ => by linarith [small β hβ, (hP β).2, abs_sub_abs_le_abs_sub (P β) (F β)]) hM p0 rare
  have close := (Law.pi fun i => coin (p i)).abs_ex_sub_le_const fun β => (hP β).2
  have := le_mul_of_one_le_left ((abs_nonneg _).trans close)
    (one_le_exp (mul_nonneg two_pos.le (sum_nonneg fun i (_ : i ∈ univ) => p0 i)))
  linarith [neg_le_of_abs_le close]

/-- **Guessing** (the heart of Lemma 7.3). `P` is a function of one set of tokens for each `i`, and vanishes when one of the sets is
empty. Then it is tiny when each set consists of one random token. -/
theorem ex_singletons_le {Token : Type} [Fintype Token] [DecidableEq Token] [Nontrivial Token] [Nonempty ι]
    {P : (ι × Token → Bool) → ℝ} (degree : HasDegree D P) (P0 : ∀ Z, 0 ≤ P Z) (P1 : ∀ Z, P Z ≤ 1)
    (vanishes : ∀ Z i, (∀ y, Z (i, y) = false) → P Z = 0) :
    ((unif (ι → Token)).ex fun y => P fun z => z.2 = y z.1) ≤ (exp 1 ^ 4 * D ^ 2 / Fintype.card Token) ^ Fintype.card ι := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card Token := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by rw [hc]; exact_mod_cast Fintype.one_lt_card
  have c0 : 0 < c := by linarith
  have half : 1 / c ≤ 1 / 2 := by gcongr
  let μ := Law.pi fun _ : ι × Token => coin (1 / c)
  let sets (y : ι → Token) (z : ι × Token) : Bool := z.2 = y z.1
  -- Put each token into each set independently. Fewer tokens than sets leave a set empty.
  have rare : μ.ex P ≤ (exp 1 ^ 2 * D ^ 2 / c) ^ Fintype.card ι := by
    refine (ex_le_of_hasDegree (η := 0) (M := c) (r := Fintype.card ι) degree (fun Z => (abs_of_nonneg (P0 Z)).trans_le (P1 Z))
      Fintype.card_pos (fun Z few => ?_) (by linarith) (fun _ => by positivity) fun _ => (mul_one_div_cancel c0.ne').le).trans ?_
    · obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card ((card_image_le (f := Prod.fst)).trans_lt few)
      rw [vanishes Z i (by simpa using hi), abs_zero]
    · rw [mul_zero, zero_add]
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      generalize (Fintype.card ι : ℝ) = k at this ⊢
      gcongr
      exact le_mul_of_one_le_right c0.le (one_le_pow₀ this)
  -- The sets are given singletons with nearly the probability that they should have.
  have likely (y) : (exp (-2) / c) ^ Fintype.card ι ≤ μ.mass (sets y) := by
    rw [Law.mass_pi, Fintype.prod_prod_type, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have empty := Real.exp_neg_two_mul_le_one_sub_pow (x := 1 / c) (by positivity) half (Fintype.card Token)
    rw [← hc, mul_assoc, mul_one_div_cancel c0.ne', mul_one] at empty
    calc exp (-2) / c ≤ (1 - 1 / c) ^ Fintype.card Token / c := by gcongr
      _ = ∏ x : Token, (1 - 1 / c) * if x = y i then 1 / c else 1 := by rw [prod_mul_distrib]; simp [div_eq_mul_inv]
      _ ≤ _ := prod_le_prod₀ (fun x _ => mul_nonneg (by linarith) (by split_ifs <;> positivity)) fun x _ => by
        rw [mass_coin (by positivity) (by linarith)]
        by_cases hx : x = y i <;> simp [sets, hx, c0, c0.le]
  have injective : Function.Injective sets := fun y y' h => funext fun i => by simpa [sets] using congrFun h (i, y i)
  have total : (exp (-2) / c) ^ Fintype.card ι * ∑ y, P (sets y) ≤ μ.ex P :=
    calc _ ≤ ∑ y, μ.mass (sets y) * P (sets y) := by
          rw [mul_sum]; exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (likely y) (P0 _)
      _ = ∑ Z ∈ univ.image sets, μ.mass Z * P Z := by rw [sum_image fun _ _ _ _ h => injective h]
      _ ≤ _ := μ.ex_eq_sum_mass P ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Z _ _ => mul_nonneg (μ.mass_nonneg Z) (P0 Z)
  rw [ex_unif, Fintype.card_fun, Nat.cast_pow, ← hc, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ((total.trans rare).trans_eq ?_) (by positivity)
  rw [← mul_pow _ c, ← mul_pow (exp (-2) / c), exp_neg, show exp 2 = exp 1 ^ 2 by rw [← exp_nat_mul]; norm_num]
  congr 1
  field_simp

end SmallMemory
