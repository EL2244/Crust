import Shared.Probability.Bernoulli
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Chernoff
import Shared.Probability.Concentration.Hoeffding
import Shared.Algebra.Hamming

/-! # Random subsets, the binomial law and the weight of Bernoulli noise -/

noncomputable section

open Real Finset

variable {α ι : Type*} {p q ε : ℝ} {n : ℕ}

/-! ## Random subsets -/

section Subsets
variable [Fintype ι]

theorem mass_randomSubset (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) :
    (randomSubset ι p).mass S = p ^ #S * (1 - p) ^ (Fintype.card ι - #S) := by
  classical
  have e : (randomSubset ι p).mass S = ((coin p).iid ι).mass fun i => decide (i ∈ S) :=
    ((coin p).iid ι).pr_congr fun b => by
      simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, funext_iff]
      exact forall_congr' fun i => by cases b i <;> simp
  rw [e, Law.mass_pi, ← prod_mul_prod_compl S, ← card_compl, ← prod_const, ← prod_const]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [mass_coin h0 h1, hi])
    (prod_congr rfl fun i hi => by simp [mass_coin h0 h1, mem_compl.1 hi])
theorem ex_randomSubset_prod (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ι → ℝ) :
    ((randomSubset ι p).ex fun T => ∏ i ∈ T, w i) = ∏ i, (p * w i + (1 - p)) := by
  simp only [randomSubset, Law.ex_map, prod_filter]
  rw [Law.ex_pi_prod (fun _ => coin p) fun i b => if b = true then w i else 1]
  simp [ex_coin h0 h1]
theorem pr_randomSubset_superset (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) : (randomSubset ι p).pr (S ⊆ ·) = p ^ #S := by
  have := Law.pr_pi_forall_mem (fun _ : ι => coin p) S fun _ b => b = true
  rw [prod_const, pr_coin h0 h1] at this
  exact (((coin p).iid ι).pr_congr fun b => by simp [subset_iff]).trans this
theorem pr_randomSubset_disjoint (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) :
    (randomSubset ι p).pr (Disjoint S ·) = (1 - p) ^ #S := by
  have := Law.pr_pi_forall_mem (fun _ : ι => coin p) S fun _ b => ¬b = true
  rw [prod_const, Law.pr_not, pr_coin h0 h1] at this
  exact (((coin p).iid ι).pr_congr fun b => by simp [disjoint_left]).trans this
theorem pr_randomSubset_mem (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : ι) : (randomSubset ι p).pr (i ∈ ·) = p := by
  simpa using pr_randomSubset_superset h0 h1 {i}
/-- The samples that satisfy `E` form a random subset. -/
theorem Law.iid_map_filter (μ : Law α) (E : α → Prop) [DecidablePred E] :
    ((μ.iid ι).map fun x => univ.filter fun i => E (x i)) = randomSubset ι (μ.pr E) := by
  have h := μ.map_eq_coin fun a => decide (E a)
  simp only [decide_eq_true_eq] at h
  simp only [randomSubset, ← h, Law.iid, Law.pi_map, Law.map_map, decide_eq_true_eq]

end Subsets

/-! ## What is binomial -/

/-- The number of samples that satisfy `E`. -/
theorem Law.iid_map_count [Finite ι] (μ : Law α) (S : Finset ι) (E : α → Prop) [DecidablePred E] :
    ((μ.iid ι).map fun x => #{i ∈ S | E (x i)}) = binomial #S (μ.pr E) := by
  have h := Law.pi_map_comp (fun _ : ι => μ) (Subtype.val_injective.comp S.equivFin.symm.injective)
  rw [binomial, ← μ.iid_map_filter E, Law.iid, Law.iid, ← h, Law.map_map, Law.map_map]
  refine Law.map_congr _ fun x => ?_
  simp only [card_filter]
  exact (sum_coe_sort S _).symm.trans (Equiv.sum_comp S.equivFin.symm fun i => if E (x i) then 1 else 0).symm
theorem randomSubset_map_card_inter [Fintype ι] [DecidableEq ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) :
    ((randomSubset ι p).map fun T => #(S ∩ T)) = binomial #S p := by
  have := (coin p).iid_map_count S (· = true)
  rw [pr_coin h0 h1] at this
  rw [← this, randomSubset, Law.map_map]
  exact Law.map_congr _ fun b => congrArg card (by ext; simp)
theorem randomSubset_map_card [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (randomSubset ι p).map card = binomial (Fintype.card ι) p := by
  classical
  simpa only [univ_inter, card_univ] using randomSubset_map_card_inter h0 h1 (univ : Finset ι)
theorem pr_bernoulliBit_ne_zero (h0 : 0 ≤ p) (h1 : p ≤ 1) : (bernoulliBit p).pr (· ≠ 0) = p :=
  (Law.pr_congr _ (by decide)).trans ((mass_bernoulliBit h0 h1 1).trans (ite_eq_left rfl))
theorem bernoulli_map_hammingNorm [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliBits ι p).map hammingNorm = binomial (Fintype.card ι) p := by
  have := (bernoulliBit p).iid_map_count (univ : Finset ι) (· ≠ 0)
  rwa [pr_bernoulliBit_ne_zero h0 h1] at this
theorem law_hammingNorm [Fintype ι] : law (hammingNorm : (ι → ZMod 2) → ℕ) = binomial (Fintype.card ι) (1 / 2) := by
  rw [← bernoulli_map_hammingNorm (by norm_num) (by norm_num), bernoulli_half, law]
theorem pr_bernoulli_hammingNorm [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : ℕ → Prop) :
    ((bernoulliBits ι p).pr fun e => E (hammingNorm e)) = (binomial (Fintype.card ι) p).pr E :=
  congrArg (·.pr E) (bernoulli_map_hammingNorm h0 h1)
theorem mass_bernoulli_eq_pow [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : ι → ZMod 2) :
    (bernoulliBits ι p).mass e = p ^ hammingNorm e * (1 - p) ^ (Fintype.card ι - hammingNorm e) := by
  classical
  have bit : ∀ b : ZMod 2, b = 1 ↔ b ≠ 0 := by decide
  rw [mass_bernoulli h0 h1, prod_congr rfl fun i _ => if_congr (bit (e i)) rfl rfl, prod_ite, prod_const, prod_const,
    ← compl_filter (fun i => e i ≠ 0), card_compl]
  rfl

/-! ## Masses and moments -/

theorem le_of_mem_support_binomial {k : ℕ} (h : k ∈ (binomial n p).support) : k ≤ n := by
  obtain ⟨S, -, rfl⟩ := Law.mem_support_map.1 h
  simpa using S.card_le_univ
theorem mass_binomial (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : ℕ) : (binomial n p).mass k = n.choose k * (p ^ k * (1 - p) ^ (n - k)) := by
  rw [binomial, Law.mass_map, Law.pr_congr _ (F := (· ∈ powersetCard k univ)) fun S => by simp [mem_powersetCard], Law.pr_mem,
    sum_congr rfl fun S hS => by rw [mass_randomSubset h0 h1, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem ex_binomial (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (φ : ℕ → ℝ) :
    (binomial n p).ex φ = ∑ k ∈ range (n + 1), n.choose k * (p ^ k * (1 - p) ^ (n - k)) * φ k := by
  simpa only [mass_binomial h0 h1] using (binomial n p).ex_eq_sum_of_subset
    (fun k hk => mem_range.2 (Nat.lt_succ_of_le (le_of_mem_support_binomial hk))) φ
/-- A binomial variable is a sum of coins. -/
theorem binomial_map_cast (n : ℕ) (p : ℝ) :
    ((binomial n p).map fun k : ℕ => (k : ℝ)) = ((coin p).iid (Fin n)).map fun b => ∑ i, if b i = true then 1 else 0 := by
  simp only [binomial, randomSubset, Law.map_map, sum_boole]
theorem ex_binomial_pow (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (z : ℝ) : ((binomial n p).ex fun k => z ^ k) = (p * z + (1 - p)) ^ n := by
  simpa only [prod_const, card_univ, Fintype.card_fin, binomial, Law.ex_map] using ex_randomSubset_prod h0 h1 fun _ : Fin n => z
theorem ex_binomial_cast (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : ((binomial n p).ex fun k : ℕ => (k : ℝ)) = n * p := by
  rw [binomial, randomSubset, Law.ex_map, Law.ex_map, Law.ex_card_filter,
    sum_congr rfl fun i _ => (Law.pr_pi_apply (fun _ => coin p) i (· = true)).trans (pr_coin h0 h1)]
  simp
theorem variance_binomial (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    ((binomial n p).variance fun k : ℕ => (k : ℝ)) = n * (p * (1 - p)) := by
  have := congrArg (·.variance fun x => x) (binomial_map_cast n p)
  simp only [Law.variance_map] at this
  rw [this, Law.variance_pi_sum (fun _ => coin p) univ fun _ b => if b = true then 1 else 0, Law.variance_indicator,
    pr_coin h0 h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
@[simp] theorem binomial_zero (p : ℝ) : binomial 0 p = Law.pure 0 := Law.ext' fun φ =>
  (Law.ex_congr_support _ fun _ hk => congrArg φ (Nat.le_zero.1 (le_of_mem_support_binomial hk))).trans (Law.ex_const _ _)
theorem binomial_succ (n : ℕ) (p : ℝ) :
    binomial (n + 1) p = (coin p).bind fun b => (binomial n p).map fun k => (if b then 1 else 0) + k := by
  simp only [binomial, randomSubset, Law.iid, Law.pi_finCons, Law.bind_map, Law.map_map, card_filter, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

/-! ## Tails -/

/-- This gives the multiplicative Chernoff bounds. -/
theorem subPoisson_binomial (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : (binomial n p).SubPoisson (fun k : ℕ => (k : ℝ)) (n * p) := by
  have := (coin p).subPoisson_count_iid (univ : Finset (Fin n)) (· = true)
  rwa [pr_coin h0 h1, card_univ, Fintype.card_fin] at this
theorem subPoisson_hammingNorm (ι : Type*) [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliBits ι p).SubPoisson (fun e => hammingNorm e) (Fintype.card ι * p) := by
  have := subPoisson_binomial h0 h1 (Fintype.card ι)
  rwa [← bernoulli_map_hammingNorm h0 h1] at this
theorem hoeffding_binomial_upper (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (hε : 0 ≤ ε) :
    ((binomial n p).pr fun k : ℕ => n * (p + ε) ≤ k) ≤ exp (-(2 * n * ε ^ 2)) := by
  have := Law.hoeffding_count_upper (fun _ : Fin n => coin p) univ (fun _ b => b = true) (fun _ _ => (pr_coin h0 h1).le) hε
  rwa [card_univ, Fintype.card_fin] at this
theorem hoeffding_binomial_lower (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (hε : 0 ≤ ε) :
    ((binomial n p).pr fun k : ℕ => k ≤ n * (p - ε)) ≤ exp (-(2 * n * ε ^ 2)) := by
  have := Law.hoeffding_count_lower (fun _ : Fin n => coin p) univ (fun _ b => b = true) (fun _ _ => (pr_coin h0 h1).ge) hε
  rwa [card_univ, Fintype.card_fin] at this
theorem hoeffding_binomial_abs (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (hε : 0 ≤ ε) :
    ((binomial n p).pr fun k : ℕ => n * ε ≤ |k - n * p|) ≤ 2 * exp (-(2 * n * ε ^ 2)) :=
  (Law.pr_le_add _ fun a ha => (le_abs.1 ha).imp (fun h => by linarith) fun h => by linarith).trans
    ((add_le_add (hoeffding_binomial_upper h0 h1 n hε) (hoeffding_binomial_lower h0 h1 n hε)).trans_eq (two_mul _).symm)
theorem chernoff_binomial_upper (p0 : 0 < p) (pq : p ≤ q) (q1 : q < 1) (n : ℕ) :
    ((binomial n p).pr fun k : ℕ => n * q ≤ k) ≤ exp (-(n * binaryKL q p)) := by
  have := Law.chernoff_kl_upper (fun _ : Fin n => coin p) univ (fun _ b => if b = true then 1 else 0)
    (fun _ _ _ _ => by split_ifs <;> norm_num) (by simp [ex_coin p0.le (pq.trans q1.le)]) p0 pq q1
  simp only [sum_boole, card_univ, Fintype.card_fin] at this
  exact this
theorem chernoff_binomial_lower (q0 : 0 < q) (qp : q ≤ p) (p1 : p < 1) (n : ℕ) :
    ((binomial n p).pr fun k : ℕ => k ≤ n * q) ≤ exp (-(n * binaryKL q p)) := by
  have := Law.chernoff_kl_lower (fun _ : Fin n => coin p) univ (fun _ b => if b = true then 1 else 0)
    (fun _ _ _ _ => by split_ifs <;> norm_num) (by simp [ex_coin (q0.le.trans qp) p1.le]) q0 qp p1
  simp only [sum_boole, card_univ, Fintype.card_fin] at this
  exact this
