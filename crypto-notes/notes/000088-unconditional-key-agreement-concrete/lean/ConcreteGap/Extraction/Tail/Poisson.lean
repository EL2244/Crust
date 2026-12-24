import ConcreteGap.Extraction.Tail.Charlier
import Shared.Probability.Basic
import Shared.Probability.Independence

/-!
# A sum of bounded terms is less spread out than a Poisson variable

Replace each term `x ∈ [0, 1]` of a sum by a random natural number with the mean `x`. This spreads the sum out, and it can be
done so that, over the randomness of `x` too, the first `θ` moments of that number are those of a Poisson law. If the terms
are `θ`-wise independent, the first `θ` moments of the new sum are those of a Poisson law as well.

A law on `ℕ` is given by its generating polynomial `G`. Adding independent variables multiplies these, and the first `θ`
moments depend only on `G` modulo `(X - 1) ^ (θ + 1)`.
-/

noncomputable section
namespace ConcreteGap
open Finset Polynomial
open scoped Nat

/-! ## Generating polynomials -/

/-- The mean of `F` under the law with the generating polynomial `G`. -/
def meanUnder (G : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun F := G.sum fun n a => a * F.eval (n : ℝ)
  map_add' F F' := by simp [Polynomial.sum, mul_add, sum_add_distrib]
  map_smul' c F := by simp [Polynomial.sum, Finset.mul_sum, mul_left_comm]

section
variable (G H F : ℝ[X])

theorem meanUnder_add : meanUnder (G + H) F = meanUnder G F + meanUnder H F :=
  sum_add_index G H (fun n a => a * F.eval (n : ℝ)) (by simp) (by simp [add_mul])

theorem meanUnder_monomial (n : ℕ) (a : ℝ) : meanUnder (monomial n a) F = a * F.eval (n : ℝ) :=
  sum_monomial_index a (fun n a => a * F.eval (n : ℝ)) (by simp)

theorem meanUnder_sub : meanUnder (G - H) F = meanUnder G F - meanUnder H F := by
  rw [eq_sub_iff_add_eq, ← meanUnder_add, sub_add_cancel]

theorem meanUnder_sum {ι : Type} (s : Finset ι) (G : ι → ℝ[X]) : meanUnder (∑ i ∈ s, G i) F = ∑ i ∈ s, meanUnder (G i) F :=
  map_sum (AddMonoidHom.mk' (meanUnder · F) (meanUnder_add · · F)) G s

theorem meanUnder_C_mul (c : ℝ) : meanUnder (C c * G) F = c * meanUnder G F := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, meanUnder_add, hp, hq]
  | monomial n a => simp [C_mul_monomial, meanUnder_monomial, mul_assoc]

theorem meanUnder_one : meanUnder G 1 = G.eval 1 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, meanUnder_add, hp, hq]
  | monomial n a => simp [meanUnder_monomial]

theorem meanUnder_X_mul : meanUnder (X * G) F = meanUnder G (taylor 1 F) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, meanUnder_add, hp, hq]
  | monomial n a => simp [X_mul_monomial, meanUnder_monomial, taylor_eval]

theorem meanUnder_apply_X_mul : meanUnder G (X * F) = meanUnder (derivative G) (taylor 1 F) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [derivative_add, meanUnder_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial, meanUnder_monomial, meanUnder_monomial]
    cases n <;> simp [taylor_eval, mul_assoc]

/-- Each factor `X - 1` takes a difference, which lowers the degree. -/
theorem meanUnder_eq_zero {G F : ℝ[X]} {n : ℕ} (divides : (X - 1) ^ n ∣ G) (small : F.natDegree < n) : meanUnder G F = 0 := by
  obtain ⟨H, rfl⟩ := divides
  replace small : ∀ k ≥ n, F.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt (by omega)
  induction n generalizing F with
  | zero => rw [show F = 0 from Polynomial.ext fun k => small k k.zero_le, map_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, meanUnder_sub, meanUnder_X_mul, ← map_sub]
    refine ih fun k hk => ?_
    have degree : F.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun i hi => small i (by omega)
    rw [coeff_sub, sub_eq_zero]
    rcases degree.lt_or_eq with lt | rfl
    · rw [coeff_eq_zero_of_natDegree_lt lt, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
    · simpa only [leadingCoeff, natDegree_taylor] using leadingCoeff_taylor (r := (1 : ℝ)) (f := F)

end

/-- `G` generates a law on `ℕ` with the mean `m`. -/
structure GeneratesMean (G : ℝ[X]) (m : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ G.coeff n
  total : G.eval 1 = 1
  mean : (derivative G).eval 1 = m

/-- `G` agrees with `exp (ν (X - 1))` up to the order `θ`. -/
structure LikePoisson (θ : ℕ) (G : ℝ[X]) (ν : ℝ) : Prop where
  total : G.eval 1 = 1
  divides : (X - 1) ^ θ ∣ derivative G - C ν * G

variable {ι : Type} {G H F : ℝ[X]} {θ : ℕ} {m m' p x : ℝ}

theorem GeneratesMean.mul (g : GeneratesMean G m) (h : GeneratesMean H m') : GeneratesMean (G * H) (m + m') where
  nonneg n := coeff_mul G H n ▸ sum_nonneg fun _ _ => mul_nonneg (g.nonneg _) (h.nonneg _)
  total := by simp [g.total, h.total]
  mean := by simp [g.total, h.total, g.mean, h.mean]

theorem GeneratesMean.prod (s : Finset ι) {G : ι → ℝ[X]} {m : ι → ℝ} (h : ∀ i, GeneratesMean (G i) (m i)) :
    GeneratesMean (∏ i ∈ s, G i) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun n => by rw [prod_empty, coeff_one]; split_ifs <;> norm_num, by simp, by simp⟩
  | cons i s _ ih => rw [prod_cons, sum_cons]; exact (h i).mul ih

theorem LikePoisson.mul (g : LikePoisson θ G m) (h : LikePoisson θ H m') : LikePoisson θ (G * H) (m + m') where
  total := by simp [g.total, h.total]
  divides := by
    convert dvd_add (g.divides.mul_right H) (h.divides.mul_right G) using 1
    rw [derivative_mul, C_add]
    ring

theorem LikePoisson.prod (s : Finset ι) {G : ι → ℝ[X]} {m : ι → ℝ} (h : ∀ i, LikePoisson θ (G i) (m i)) :
    LikePoisson θ (∏ i ∈ s, G i) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons i s _ ih => rw [prod_cons, sum_cons]; exact (h i).mul ih

/-- Jensen's inequality. -/
theorem GeneratesMean.line_le (g : GeneratesMean G m) {a b : ℝ} (below : ∀ y, a + b * y ≤ F.eval y) :
    a + b * m ≤ meanUnder G F :=
  calc a + b * m = meanUnder G (a • 1 + b • (X * 1)) := by
        rw [map_add, map_smul, map_smul, meanUnder_apply_X_mul]
        simp [taylor_apply, meanUnder_one, g.total, g.mean]
    _ ≤ meanUnder G F := sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (by simpa using below n) (g.nonneg n)

theorem LikePoisson.isPoissonMean (g : LikePoisson θ G m) : IsPoissonMean θ m (meanUnder G) where
  one := (meanUnder_one G).trans g.total
  stein F small := by
    rw [meanUnder_apply_X_mul, ← meanUnder_C_mul, ← sub_eq_zero, ← meanUnder_sub]
    exact meanUnder_eq_zero g.divides (by rwa [natDegree_taylor])

/-! ## One term -/

/-- The series `(exp (p (X - 1)) - 1) / p`, up to the order `θ`. A term with the mean `p` and the value `x` is replaced
by a number with the generating polynomial `1 + x * jumps θ p`. -/
def jumps (θ : ℕ) (p : ℝ) : ℝ[X] := ∑ j ∈ range θ, C (p ^ j / (j + 1)!) * (X - 1) ^ (j + 1)

theorem dvd_jumps : X - 1 ∣ jumps θ p := dvd_sum fun j _ => (dvd_pow_self _ j.succ_ne_zero).mul_left _

theorem eval_one_jumps : (jumps θ p).eval 1 = 0 := by simp [jumps, eval_finsetSum]

theorem derivative_jumps : derivative (jumps (θ + 1) p) = 1 + C p * jumps θ p := by
  have term (j : ℕ) : derivative (C (p ^ j / (j + 1)!) * (X - 1) ^ (j + 1)) = C (p ^ j / j !) * (X - 1) ^ j := by
    have : p ^ j / j ! = p ^ j / (j + 1)! * (j + 1 : ℕ) := by rw [Nat.factorial_succ]; push_cast; field_simp
    rw [derivative_C_mul, derivative_pow, this, C_mul]
    simp [mul_assoc]
  rw [jumps, derivative_sum, sum_congr rfl fun j _ => term j, sum_range_succ', add_comm, jumps, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp) ?_
  exact sum_congr rfl fun j _ => by rw [← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem alternating_sum_bounds (n : ℕ) {a : ℕ → ℝ} (nonneg : ∀ j, 0 ≤ a j) (falls : ∀ j, a (j + 1) ≤ a j) :
    0 ≤ ∑ j ∈ range n, a j * (-1) ^ j ∧ ∑ j ∈ range n, a j * (-1) ^ j ≤ a 0 := by
  induction n generalizing a with
  | zero => simp [nonneg]
  | succ n ih =>
    obtain ⟨lower, upper⟩ := ih (a := fun j => a (j + 1)) (fun _ => nonneg _) fun _ => falls _
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, pow_zero]
    constructor <;> linarith [falls 0]

theorem coeff_jumps_nonneg (p0 : 0 ≤ p) (p1 : p ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) (n : ℕ) :
    0 ≤ (1 + C x * jumps θ p).coeff n := by
  induction n generalizing θ x with
  | zero =>
    have bound := (alternating_sum_bounds θ (a := fun j => p ^ j / (j + 1)!) (fun j => by positivity) fun j =>
      div_le_div₀ (by positivity) (pow_le_pow_of_le_one p0 p1 j.le_succ) (by positivity)
        (by exact_mod_cast Nat.factorial_le (by omega))).2
    have value : (jumps θ p).eval 0 = -∑ j ∈ range θ, p ^ j / (j + 1)! * (-1) ^ j := by
      simp [jumps, eval_finsetSum, pow_succ]
    rw [coeff_zero_eq_eval_zero, eval_add, eval_one, eval_mul, eval_C, value]
    simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one] at bound
    nlinarith
  | succ n ih =>
    rw [coeff_add, coeff_one, ite_eq_right (by omega), zero_add, coeff_C_mul]
    refine mul_nonneg x0 ?_
    cases θ with
    | zero => simp [jumps]
    | succ θ =>
      have := ih (θ := θ) p0 p1
      rw [← derivative_jumps, coeff_derivative] at this
      exact nonneg_of_mul_nonneg_left this (by positivity)

theorem generatesMean_jumps (p0 : 0 ≤ p) (p1 : p ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    GeneratesMean (1 + C x * jumps (θ + 1) p) x :=
  ⟨coeff_jumps_nonneg p0 p1 x0 x1, by simp [eval_one_jumps], by simp [derivative_jumps, eval_one_jumps]⟩

theorem likePoisson_jumps (θ : ℕ) (p : ℝ) : LikePoisson (θ + 1) (1 + C p * jumps (θ + 1) p) p := by
  refine ⟨by simp [eval_one_jumps], -C p ^ 2 * C (p ^ θ / (θ + 1)!), ?_⟩
  rw [derivative_add, derivative_one, derivative_C_mul, derivative_jumps, jumps, jumps, sum_range_succ]
  ring

/-! ## The sum -/

variable {M : Type} [Finite M] [Nonempty M] {μ : Law (ι → M)}

theorem ex_prod_of_kWiseUniform (indep : μ.KWiseUniform θ) {s : Finset ι} (few : #s ≤ θ) (f : ι → M → ℝ) :
    μ.ex (fun y => ∏ i ∈ s, f i (y i)) = ∏ i ∈ s, (unif M).ex (f i) := by
  have := congrArg (·.ex fun y => ∏ i : s, f i (y i)) (indep s few)
  simp only [Law.ex_map] at this
  rw [ex_unif_prod fun i : s => f i] at this
  simpa only [← prod_coe_sort s] using this

/-- Up to the order `θ`, the terms behave as if they were independent. -/
theorem ex_meanUnder_prod (indep : μ.KWiseUniform θ) (s : Finset ι) (f : ι → M → ℝ) {J : ι → ℝ[X]}
    (divides : ∀ i, X - 1 ∣ J i) (H : ℝ[X]) (small : F.natDegree ≤ θ) :
    μ.ex (fun y => meanUnder ((∏ i ∈ s, (1 + C (f i (y i)) * J i)) * H) F) =
      meanUnder ((∏ i ∈ s, (1 + C ((unif M).ex (f i)) * J i)) * H) F := by
  classical
  simp only [prod_one_add, Finset.sum_mul, meanUnder_sum, Law.ex_sum, prod_mul_distrib, ← map_prod, mul_assoc,
    meanUnder_C_mul, Law.ex_mul_const]
  refine sum_congr rfl fun t _ => ?_
  rcases le_or_gt #t θ with few | many
  · rw [ex_prod_of_kWiseUniform indep few]
  · have : (X - 1) ^ #t ∣ ∏ i ∈ t, J i := prod_const (X - 1 : ℝ[X]) (s := t) ▸ prod_dvd_prod_of_dvd _ _ fun i _ => divides i
    rw [meanUnder_eq_zero (this.mul_right H) (by omega), mul_zero, mul_zero]

/-- **Comparison with a Poisson law.** Take a sum of `θ`-wise independent terms in `[0, 1]`, plus a constant. If `ψ` is
always below the value at this sum of some line under `F`, then the mean of `ψ` is at most the Poisson mean of `F`. -/
theorem ex_le_poisson (indep : μ.KWiseUniform θ) (s : Finset ι) {f : ι → M → ℝ} (range : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1)
    {c : ℝ} (c0 : 0 ≤ c) (small : F.natDegree ≤ θ) {ψ : (ι → M) → ℝ}
    (below : ∀ y, ∃ a b, (∀ u, a + b * u ≤ F.eval u) ∧ ψ y ≤ a + b * (∑ i ∈ s, f i (y i) + c)) :
    ∃ L, IsPoissonMean (θ + 1) (∑ i ∈ s, (unif M).ex (f i) + c) L ∧ μ.ex ψ ≤ L F := by
  -- The constant counts as `n` further terms.
  obtain ⟨H, generates, poisson⟩ : ∃ H, GeneratesMean H c ∧ LikePoisson (θ + 1) H c := by
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have n0 : (0 : ℝ) < n := by linarith
    have lower : 0 ≤ c / n := by positivity
    have upper : c / n ≤ 1 := (div_le_one n0).2 hn.le
    rw [show c = ∑ _i ∈ Finset.range n, c / n by simp [mul_div_cancel₀ _ n0.ne']]
    exact ⟨_, .prod _ fun _ => generatesMean_jumps lower upper lower upper, .prod _ fun _ => likePoisson_jumps θ _⟩
  refine ⟨_, ((LikePoisson.prod s fun i => likePoisson_jumps θ ((unif M).ex (f i))).mul poisson).isPoissonMean, ?_⟩
  rw [← ex_meanUnder_prod indep s f (fun _ => dvd_jumps) H small]
  refine μ.ex_mono fun y => ?_
  obtain ⟨a, b, line, le⟩ := below y
  exact le.trans (((GeneratesMean.prod s fun i => generatesMean_jumps (Law.ex_nonneg _ _ fun a => (range i a).1)
    (Law.ex_le_const _ fun a => (range i a).2) (range i (y i)).1 (range i (y i)).2).mul generates).line_le line)

end ConcreteGap
