import RingLPN.Exact.Lift
import RingLPN.Exact.Weight
import RingLPN.Hardness
import RingLPN.Ring.Distance
import RingLPN.Ring.Parity
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.Binomial

/-!
# Tests of the definitions

Nothing else depends on this file. It shows that the ring and the errors are what their names say, that an oracle program
is an ordinary algorithm once its oracle is one, that some distinguisher meets the hypothesis of each reduction, that
decision and search can be hard, and that every problem is easy without errors.
-/

noncomputable section
namespace RingLPN.Sanity
open Complexity Cryptography Filter Finset

variable {n : ℕ} [NeZero n]

/-! ## The ring and the errors -/

open Polynomial in
/-- `R n` is `F₂[X] / (Xⁿ - 1)`: evaluation at the monomial `X` maps onto it, and its kernel is the ideal `(Xⁿ - 1)`. -/
theorem ring_is_quotient : Function.Surjective (aeval (mono 1 : R n) : F2[X] → R n) ∧
    ∀ p : F2[X], aeval (mono 1 : R n) p = 0 ↔ X ^ n - 1 ∣ p := by
  have power (k : ℕ) : (mono 1 : R n) ^ k = mono (k : ZMod n) := by rw [R.mono_pow, mul_one]
  have root : aeval (mono 1 : R n) (X ^ n - 1 : F2[X]) = 0 := by simp [power]
  have monic : (X ^ n - 1 : F2[X]).Monic := monic_X_pow_sub_C 1 (NeZero.ne n)
  refine ⟨fun x => ⟨∑ j, x.coeff j • X ^ j.val, R.ext fun i => by simp [power, R.coeff_mono]⟩,
    fun p => ⟨fun zero => ?_, fun ⟨q, eq⟩ => by rw [eq, map_mul, root, zero_mul]⟩⟩
  have vanishes : aeval (mono 1 : R n) (p %ₘ (X ^ n - 1)) = 0 := by
    rwa [← modByMonic_add_div p (X ^ n - 1), map_add, map_mul, root, zero_mul, add_zero] at zero
  have short : (p %ₘ (X ^ n - 1)).degree < n :=
    (degree_modByMonic_lt p monic).trans_eq (degree_X_pow_sub_C (NeZero.pos n) 1)
  rw [← modByMonic_eq_zero_iff_dvd monic]
  generalize p %ₘ (X ^ n - 1) = r at vanishes short
  by_contra nonzero
  have lt : r.natDegree < n := (natDegree_lt_iff_degree_lt nonzero).2 short
  have top := congrArg (·.coeff (r.natDegree : ZMod n)) vanishes
  simp only [aeval_eq_sum_range, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, power, R.coeff_mono] at top
  rw [sum_eq_single_of_mem r.natDegree (by simp) fun k hk ne => ?_] at top
  · exact nonzero (leadingCoeff_eq_zero.1 (by simpa using top))
  · rw [ite_eq_right fun eq => ne ?_, mul_zero]
    rw [← ZMod.val_cast_of_lt lt, eq, ZMod.val_cast_of_lt (by have := mem_range.1 hk; omega)]

/-- Two elements have the same remainder exactly if they are congruent modulo `Φ`. -/
theorem modΦ_eq_iff (x y : R n) : x.modΦ = y.modΦ ↔ Φ ∣ x - y := by
  refine ⟨fun eq => ⟨y.coeff (-1) • 1 - x.coeff (-1) • 1, ?_⟩, fun ⟨z, eq⟩ => ?_⟩
  · rw [R.modΦ, R.modΦ] at eq
    rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
    linear_combination eq
  · rw [sub_eq_iff_eq_add'.1 eq, mul_comm, R.mul_Φ, R.modΦ_add_smul]

/-- An error of expected weight `w` has independent positions, each in error with probability `w / n`. -/
theorem mass_expectedWeight {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ n) (x : R n) :
    (expectedWeight n w).mass x = (w / n) ^ x.weight * (1 - w / n) ^ (n - x.weight) := by
  rw [expectedWeight, ← R.ofTable_coeff x, Law.mass_map_of_injective _ R.ofTable.injective,
    mass_bernoulli_eq_pow (div_nonneg h0 cast_pos.le) ((div_le_one cast_pos).2 h1), ZMod.card, R.ofTable_coeff]
  rfl

/-- An error of exact weight is uniform among the elements of that weight. -/
theorem mass_exactWeight {w : ℕ} (le : w ≤ n) (x : R n) :
    (exactWeight n w).mass x = if x.weight = w then 1 / (n.choose w : ℝ) else 0 := by
  simp [Exact.exactWeight_eq le, mass_unifOn, Exact.card_weight]

/-! ## Oracle programs -/

/-- With an oracle that runs in probabilistic polynomial time, an efficient oracle program is a probabilistic
polynomial-time Turing machine. So the model hides no work. -/
theorem run_ppt {P : Type} [Coded P] {X Q Y : P → Type} [∀ p, Coded (X p)] [∀ p, Coded (Q p)] [∀ p, Coded (Y p)]
    {W : ∀ p, OracleProgram (X p) (Q p) (Y p)} {D : ∀ p, Q p → Law F2} (hW : OracleProgram.IsEfficient W) (hD : PPT D) :
    PPT fun p => (W p).run (D p) := hW.ppt (p := fun p => p) PTime.self.polyTime hD

/-! ## The hypotheses of the theorems can be met -/

/-- The test, of exponential cost, that accepts if some secret leaves at most `n / 4` errors in every sample, modulo `Φ`. -/
def nearCode (n ℓ : ℕ) [NeZero n] : Distinguisher n ℓ := fun S => open Classical in
  .pure (if ∃ s, ∀ i, ∃ c : F2, (((S i).1 * s + c • Φ + (S i).2).weight : ℝ) ≤ n / 4 then 1 else 0)

theorem pr_nearCode {ℓ : ℕ} (μ : Law (Samples n ℓ)) : (μ.bind (nearCode n ℓ)).pr (· = 1) =
    μ.pr fun S => ∃ s, ∀ i, ∃ c : F2, (((S i).1 * s + c • Φ + (S i).2).weight : ℝ) ≤ n / 4 :=
  μ.ex_congr fun S => by simp only [nearCode, Law.ex_pure]; split_ifs <;> simp_all

theorem nearCode_reduce {ℓ : ℕ} (S : Samples n ℓ) : nearCode n ℓ (reduce S) = nearCode n ℓ S := by
  have shift (a b s : R n) (P : R n → Prop) :
      (∃ c : F2, P (a.modΦ * s + c • Φ + b.modΦ)) ↔ ∃ c : F2, P (a * s + c • Φ + b) :=
    (Equiv.addRight (a.coeff (-1) * s.parity + b.coeff (-1))).exists_congr fun {c} => iff_of_eq <| congrArg P <| by
      simp only [R.modΦ, add_mul, smul_mul_assoc, mul_comm Φ s, R.mul_Φ, Equiv.coe_addRight, add_smul, smul_smul]
      ring
  exact congrArg Law.pure (if_congr
    (exists_congr fun s => forall_congr' fun i => shift (S i).1 (S i).2 s fun x => (x.weight : ℝ) ≤ n / 4) rfl rfl)

/-- Uniform pairs are rarely near the code: each of the `2 ^ n` secrets has an exponentially smaller chance. -/
theorem nearCode_unif (ℓ : ℕ) :
    ((unif (Samples n ℓ)).bind (nearCode n ℓ)).pr (· = 1) ≤ 2 ^ n * (2 * Real.exp (-(n / 8))) ^ ℓ := by
  have light (y : R n) : ((unif (R n)).pr fun b => ((y + b).weight : ℝ) ≤ n / 4) ≤ Real.exp (-(n / 8)) := by
    have tail := hoeffding_binomial_lower (p := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num) (Fintype.card (ZMod n))
      (by norm_num)
    rw [← law_hammingNorm, ← law_comp R.law_coeff, ← law_comp (law_add_left y), ZMod.card,
      show (n : ℝ) * (1 / 2 - 1 / 4) = n / 4 by ring, show 2 * (n : ℝ) * (1 / 4) ^ 2 = n / 8 by ring] at tail
    exact tail
  rw [pr_nearCode]
  refine (Law.pr_exists_le_card_mul_const _ (p := (2 * Real.exp (-(n / 8))) ^ ℓ) fun s => ?_).trans_eq (by simp [R.card_eq])
  refine (pr_unif_forall (ι := Fin ℓ) fun p : R n × R n =>
    ∃ c : F2, ((p.1 * s + c • Φ + p.2 : R n).weight : ℝ) ≤ n / 4).trans_le ?_
  rw [Fintype.card_fin]
  refine pow_le_pow_left₀ (Law.pr_nonneg ..) ?_ ℓ
  rw [pr_unif_prod]
  exact Law.ex_le_const _ fun a =>
    (Law.pr_exists_le_card_mul_const _ fun c : F2 => light (a * s + c • Φ)).trans_eq (by simp)

/-- Samples with few errors are usually near the code, by Markov's inequality. -/
theorem nearCode_samples (ℓ : ℕ) (ψ : Law (R n)) (s : R n) :
    1 - ℓ * ((ψ.ex fun e => e.weight) / (n / 4)) ≤ ((samples ℓ ψ s).bind (nearCode n ℓ)).pr (· = 1) := by
  have heavy := (samples ℓ ψ s).pr_exists_le_card_mul_const
    (E := fun i S => (n : ℝ) / 4 < ((S i).1 * s + (S i).2).weight) (p := (ψ.ex fun e => e.weight) / (n / 4)) fun i => by
      refine (Law.pr_pi_apply (fun _ => sample ψ s) i fun p => (n : ℝ) / 4 < (p.1 * s + p.2).weight).trans_le ?_
      simp only [sample, Law.pr_bind, Law.pr_map, CharTwo.add_cancel_left, Law.ex_const]
      exact ψ.pr_gt_le (fun _ => Nat.cast_nonneg _) (div_pos cast_pos four_pos)
  rw [Fintype.card_fin] at heavy
  rw [pr_nearCode]
  refine (sub_le_sub_left heavy 1).trans ((Law.pr_not ..).ge.trans (Law.pr_mono _ fun S light => ⟨s, fun i => ⟨0, ?_⟩⟩))
  simpa using not_exists.1 light i

/-- Sixteen samples with at most `n / 256` errors on average are statistically far from uniform, even modulo `Φ`. -/
theorem nearCode_advantage : ∀ᶠ n : Nat.Primes in cofinite, ∀ secret ψ : Law (R n), (ψ.ex fun e => e.weight) ≤ n.val / 256 →
    1 / 2 ≤ advantage (nearCode n 16) (secret.bind (samples 16 ψ)) (unif _) := by
  have rare : ∀ᶠ n : ℕ in atTop, 2 ^ n * (2 * Real.exp (-(n / 8))) ^ 16 ≤ 1 / 4 := by
    filter_upwards [eventually_ge_atTop 18] with n large
    calc 2 ^ n * (2 * Real.exp (-(n / 8))) ^ 16 = 2 ^ 16 * (2 * Real.exp (-2)) ^ n := by
          simp only [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ 2 ^ 16 * (1 / 2) ^ n := by gcongr; numerical
      _ ≤ 2 ^ 16 * (1 / 2) ^ 18 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) large) (by positivity)
      _ = 1 / 4 := by norm_num
  filter_upwards [rare.primes] with n rare secret ψ few
  have markov : (ψ.ex fun e => e.weight) / (n / 4) ≤ 1 / 64 := (div_le_iff₀ (div_pos cast_pos four_pos)).2 (by linarith)
  have real : 3 / 4 ≤ ((secret.bind (samples 16 ψ)).bind (nearCode n 16)).pr (· = 1) :=
    secret.const_le_ex fun s => le_trans (by push_cast; linarith) (nearCode_samples 16 ψ s)
  exact le_abs.2 (.inl (by linarith [nearCode_unif (n := n) 16]))

/-- Some distinguisher meets the hypothesis of Theorems 1.1 and 7.1. -/
theorem exists_distinguisher (c : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∃ D : Distinguisher n 16,
    ∀ w : ℝ, 0 ≤ w → w ≤ c * √n → 1 / 2 ≤ decisionAdvantage D (expectedWeight n w) := by
  filter_upwards [nearCode_advantage, (by growth : ∀ᶠ n : ℕ in atTop, c * √n ≤ n / 256).primes] with n far small
  refine ⟨_, fun w low high => far _ _ ?_⟩
  rw [ex_weight low] <;> linarith

/-- Some distinguisher meets the hypothesis of Theorem 8.1. -/
theorem exists_distinguisher_modΦ (c : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∃ D : Distinguisher n 16,
    ∀ w : ℕ, w ≤ c * √n → 1 / 2 ≤ advantageModΦ D (exactWeight n w) := by
  filter_upwards [nearCode_advantage, (by growth : ∀ᶠ n : ℕ in atTop, c * √n ≤ n / 256).primes] with n far small
  refine ⟨nearCode n 16, fun w high => ?_⟩
  have le : w ≤ n := Nat.cast_le (α := ℝ).1 (by linarith [cast_pos (n := n)])
  simp only [advantageModΦ, nearCode_reduce]
  refine far _ _ (Law.ex_le_const_support _ fun e mem => ?_)
  rw [(Exact.mem_support_exactWeight le).1 mem]
  exact high.trans small

/-- The same distinguisher meets the hypothesis in normal form. -/
theorem exists_distinguisher_normal (c : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∃ D : Distinguisher n 16,
    ∀ w : ℝ, 0 ≤ w → w ≤ c * √n → 1 / 2 ≤ normalAdvantage D (expectedWeight n w) := by
  filter_upwards [nearCode_advantage, (by growth : ∀ᶠ n : ℕ in atTop, c * √n ≤ n / 256).primes] with n far small
  refine ⟨_, fun w low high => far _ _ ?_⟩
  rw [ex_weight low] <;> linarith

/-- The test, of exponential cost, that accepts if the first pair is `(a, a s + e)` for some `s` and `e` of weight `w`. -/
def sparsePair (n ℓ w : ℕ) [NeZero n] : Distinguisher n (ℓ + 1) := fun S => open Classical in
  .pure (if ∃ s e : R n, s.weight = w ∧ e.weight = w ∧ (S 0).2 = (S 0).1 * s + e then 1 else 0)

/-- It has advantage at least `1 - 2 C(n, w)² / 2ⁿ` on HQC's form. -/
theorem sparsePair_advantage {ℓ w : ℕ} (le : w ≤ n) (β : Fin (ℓ + 1) → F2) :
    1 - (n.choose w : ℝ) ^ 2 * (2 / 2 ^ n) ≤ advantage (sparsePair n ℓ w) (hqcSamples n w β) (hqcPairs n w β) := by
  classical
  let E (p : R n × R n) : Prop := ∃ s e : R n, s.weight = w ∧ e.weight = w ∧ p.2 = p.1 * s + e
  have accepts (μ : Law (Samples n (ℓ + 1))) : (μ.bind (sparsePair n ℓ w)).pr (· = 1) = μ.pr fun S => E (S 0) :=
    μ.ex_congr fun S => by simp only [sparsePair, Law.ex_pure, E]; split_ifs <;> simp_all
  have real : 1 ≤ (hqcSamples n w β).pr fun S => E (S 0) := by
    refine (Law.pr_eq_one_iff.2 fun S hS => ?_).ge
    obtain ⟨s, hs, hS⟩ := Law.mem_support_bind.1 hS
    obtain ⟨a, -, hp⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 hS 0)
    obtain ⟨e, he, eq⟩ := Law.mem_support_map.1 hp
    exact ⟨s, e, (Exact.mem_support_exactWeight le).1 hs, (Exact.mem_support_exactWeight le).1 he, by rw [← eq]⟩
  have random : ((hqcPairs n w β).pr fun S => E (S 0)) ≤ (n.choose w : ℝ) ^ 2 * (2 / 2 ^ n) := by
    refine (Law.pr_pi_apply (fun i => (withParity n (β i)).prod (withParity n (β i * w + w))) 0 E).trans_le ?_
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun a => ?_
    set T : Finset (R n) := {x | x.weight = w}
    refine (Law.pr_mono _ (E' := fun b => ∃ q ∈ T ×ˢ T, b = a * q.1 + q.2) fun b ⟨s, e, hs, he, eq⟩ =>
      ⟨(s, e), by simp [T, hs, he], eq⟩).trans ?_
    refine (Law.pr_exists_mem_le_card_mul _ _ (p := 2 / 2 ^ n) fun q _ => ?_).trans_eq ?_
    · refine (Law.pr_cond_le (by rw [Cyclic.pr_parity]; norm_num) _).trans_eq ?_
      rw [Cyclic.pr_parity, pr_unif_eq, R.card_eq]
      push_cast
      ring
    · rw [card_product, Exact.card_weight, Nat.cast_mul, sq]
  rw [advantage, accepts, accepts]
  exact le_abs.2 (.inl (by linarith))

/-- Some distinguisher meets the hypothesis for problems of HQC's form, from one sample on. -/
theorem exists_distinguisher_hqc (c : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∀ (ℓ w : ℕ) (β : Fin (ℓ + 1) → F2), w ≤ c * √n →
    ∃ D : Distinguisher n (ℓ + 1), 1 / 2 ≤ advantage D (hqcSamples n w β) (hqcPairs n w β) := by
  have large : ∀ᶠ n : ℕ in atTop, c * √n ≤ n ∧ Real.exp (c * √n * Real.log n) ^ 2 * (2 / 2 ^ n) ≤ 1 / 2 := by growth
  filter_upwards [large.primes] with n ⟨sparse, few⟩ ℓ w β high
  refine ⟨_, le_trans ?_ (sparsePair_advantage (mod_cast high.trans sparse) β)⟩
  have count : (n.val.choose w : ℝ) ≤ Real.exp (c * √n * Real.log n) :=
    calc (n.val.choose w : ℝ) ≤ (n : ℝ) ^ w := mod_cast Nat.choose_le_pow ..
      _ = Real.exp (w * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log cast_pos]
      _ ≤ _ := by gcongr
  have : (n.val.choose w : ℝ) ^ 2 * (2 / 2 ^ n.val) ≤ 1 / 2 := le_trans (by gcongr) few
  linarith

/-- Some weight that can be computed in polynomial time is `Θ(n ^ (1 / 4))`. -/
theorem exists_hasOrder : ∃ w : ℕ → ℕ, PolyTime w ∧ HasOrder (fun n => w n) (1 / 4) := by
  have root (x : ℕ) : ((x ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = x := by
    rw [Nat.cast_pow, one_div]
    exact_mod_cast Real.pow_rpow_inv_natCast (Nat.cast_nonneg x) four_ne_zero
  refine ⟨fun n => n.sqrt.sqrt, by efficient, ⟨Asymptotics.isBigO_of_le _ fun n => ?_, .of_bound 2 ?_⟩,
    .of_forall fun _ => by positivity⟩
  · rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), ← root]
    gcongr
    nlinarith [Nat.sqrt_le n, Nat.mul_self_le_mul_self (Nat.sqrt_le n.sqrt)]
  · filter_upwards [eventually_gt_atTop 0] with n pos
    have one : 1 ≤ n.sqrt.sqrt := Nat.sqrt_pos.2 (Nat.sqrt_pos.2 pos)
    have upper : n ≤ (2 * n.sqrt.sqrt) ^ 4 :=
      calc n ≤ (n.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
        _ ≤ ((n.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _) 2
        _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    refine le_trans (by gcongr) ((root (2 * n.sqrt.sqrt)).trans (by push_cast; rfl)).le

/-! ## The problems can be hard, and can be easy -/

theorem expectedWeight_half : expectedWeight n (n / 2) = unif (R n) := by
  rw [expectedWeight, div_right_comm, div_self cast_pos.ne', bernoulli_half]
  exact R.law_ofTable

/-- With errors in half of the positions, the samples are uniform and decision is hard. -/
theorem decisionHard_half (N : Set Nat.Primes) : DecisionHard N fun n => n / 2 := fun ℓ D _ _ =>
  (Asymptotics.superpolynomialDecay_zero _ _).congr fun n => by
    simp only [decisionAdvantage, advantage, expectedWeight_half, samples_unif, Law.bind_const, sub_self, abs_zero,
      Pi.zero_apply]

/-- One law cannot give two different values with probability `2 / 3` each. -/
theorem not_both {α : Type} (μ : Law α) {x y : α} (ne : x ≠ y) (hx : 2 / 3 ≤ μ.pr (· = x)) : ¬2 / 3 ≤ μ.pr (· = y) := fun hy => by
  linarith [μ.pr_or_of_disjoint (E := (· = x)) (F := (· = y)) fun _ h h' => ne (h.symm.trans h'),
    μ.pr_le_one fun z => z = x ∨ z = y]

/-- Then search is hard too, since the samples say nothing about the secret. -/
theorem searchHard_half (N : Set Nat.Primes) : SearchHard N fun n => n / 2 := fun ℓ A _ _ =>
  Set.finite_empty.subset fun n ⟨_, recovers⟩ => by
    have zero := recovers 0
    have one := recovers 1
    rw [expectedWeight_half, samples_unif] at zero one
    exact not_both _ zero_ne_one zero one

/-- Nor do they reveal the secret modulo `Φ`. -/
theorem not_recoversModΦ_unif {M : ℕ} (two : 2 ≤ n) (A : Samples n M → Law (R n)) :
    ¬RecoversModΦ A (unif (R n)) (2 / 3) := fun recovers => by
  have zero := recovers 0
  have one := recovers 1
  rw [samples_unif] at zero one
  refine not_both _ (fun eq => ?_) zero one
  obtain ⟨z, hz⟩ := (modΦ_eq_iff _ _).1 eq
  have : Fact (1 < n) := ⟨two⟩
  rw [mul_comm, R.mul_Φ, zero_sub, CharTwo.neg_eq, ← R.mono_zero] at hz
  have first : (1 : F2) = z.parity := by simpa [R.coeff_mono, -R.mono_zero] using congrArg (·.coeff 0) hz
  have second : (0 : F2) = z.parity := by simpa [R.coeff_mono, -R.mono_zero] using congrArg (·.coeff 1) hz
  exact one_ne_zero (first.trans second.symm)

/-- In HQC's form, a test that reads only the parities has no advantage. -/
theorem advantage_parities {ℓ w : ℕ} (le : w ≤ n) (β : Fin ℓ → F2) (T : (Fin ℓ → F2 × F2) → Law F2) :
    advantage (fun S : Samples n ℓ => T fun i => ((S i).1.parity, (S i).2.parity)) (hqcSamples n w β) (hqcPairs n w β) = 0 := by
  have parity {b : F2} {x : R n} (mem : x ∈ (withParity n b).support) : x.parity = b :=
    ((Law.mem_support_cond (by rw [Cyclic.pr_parity]; norm_num)).1 mem).2
  have fixed (μ : Law (Samples n ℓ)) (h : ∀ S ∈ μ.support, ∀ i, (S i).1.parity = β i ∧ (S i).2.parity = β i * w + w) :
      (μ.bind fun S => T fun i => ((S i).1.parity, (S i).2.parity)) = T fun i => (β i, β i * w + w) :=
    (μ.bind_congr_support fun S hS => congrArg T (funext fun i => Prod.ext (h S hS i).1 (h S hS i).2)).trans
      (Law.bind_const ..)
  rw [advantage, fixed, fixed, sub_self, abs_zero]
  · exact fun S hS i => (Law.mem_support_prod.1 (Law.mem_support_pi.1 hS i)).imp parity parity
  · intro S hS i
    obtain ⟨s, hs, hS⟩ := Law.mem_support_bind.1 hS
    obtain ⟨a, ha, hp⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 hS i)
    obtain ⟨e, he, eq⟩ := Law.mem_support_map.1 hp
    simp [← eq, parity ha, Exact.parity_of_exactWeight le hs, Exact.parity_of_exactWeight le he]

/-- Gaussian elimination on all the equations of eight samples. -/
def eliminate (S : Samples n 8) : R n := solve fun q : Fin 8 × ZMod n => ((S q.1).1, q.2, (S q.1).2.coeff q.2)

/-- With no errors, the equations of eight samples determine the secret, and Gaussian elimination finds it. -/
theorem recovers_zero :
    ∀ᶠ n : Nat.Primes in cofinite, Recovers (n := n) (fun S => .pure (eliminate S)) (.pure 0) (2 / 3) := by
  filter_upwards [pr_light_codeword_le] with n light s
  simp only [eliminate, samples, iid_sample, Law.pi_pure, Law.pure_bind, Law.bind_pure_comp, Law.pr_map, pr_law, samplesOf,
    add_zero]
  refine le_trans ?_ ((Law.pr_not _ fun a : Fin 8 → R n => ∃ x : R n, x ≠ 0 ∧ ∑ t, (a t * x).weight < n).ge.trans
    (Law.pr_mono _ fun a distance => ?_))
  · linarith
  let system (q : Fin 8 × ZMod n) : Equation n := (a q.1, q.2, (a q.1 * s).coeff q.2)
  have solves (t : Fin 8) : a t * solve system = a t * s :=
    R.ext fun j => holds_solve (x := s) (E := system) (fun _ => rfl) (t, j)
  by_contra wrong
  exact distance ⟨solve system - s, sub_ne_zero.2 wrong, by simpa [mul_sub, solves, R.weight_eq_sum] using n.2.pos⟩

/-- So search is easy. -/
theorem not_searchHard_zero : ¬SearchHard Set.univ fun _ => 0 := fun hard => by
  have fails := hard (fun _ => 8) (fun n S => .pure (eliminate S)) (by efficient) (by unfold eliminate; efficient)
  obtain ⟨n, fails, recovers⟩ := (fails.eventually_cofinite_notMem.and recovers_zero).exists
  have zero : R.ofTable (fun _ : ZMod n => 0) = 0 := R.ext fun _ => rfl
  have noise : expectedWeight n 0 = .pure 0 := by simp [expectedWeight, bernoulliBits, bernoulliBit, zero]
  exact fails ⟨trivial, noise ▸ recovers⟩

/-- Decision is easy too. -/
theorem not_decisionHard_zero : ¬DecisionHard Set.univ fun _ => 0 := fun hard =>
  not_searchHard_zero (hard.searchHard (.of_forall fun _ => ⟨le_rfl, by positivity⟩))

open Exact in
/-- So is search modulo `Φ`: lift the samples, and solve. -/
theorem not_exactSearchHard_zero : ¬ExactSearchHard Set.univ 8 fun _ => 0 := fun hard => by
  have fails := hard (fun n S => (Law.pi fun i => liftSample 0 (S i)).map fun S' => (eliminate S').modΦ)
    (by unfold liftSample lift eliminate; efficient)
  obtain ⟨n, fails, recovers, above⟩ :=
    (fails.eventually_cofinite_notMem.and (recovers_zero.and (eventually_gt_atTop 2).primes)).exists
  refine fails ⟨trivial, fun s => (recovers (lift 0 s)).trans ?_⟩
  rw [exactWeight_zero, samples, ← sample_bind_liftSample (β := 0) (n.2.odd_of_ne_two above.ne') (by simp) s, Law.iid,
    Law.pi_bind]
  exact Law.ex_mono _ fun S => Law.pr_mono (Law.pi fun i => liftSample 0 (reduce S i)) fun S' eq =>
    (congrArg R.modΦ (by simpa [Law.pr_pure] using eq)).trans (modΦ_lift 0 s)

/-- And so is decision in HQC's form, where the right-hand side is zero. -/
theorem not_hqcHard_zero (β : ℕ → Fin 1 → F2) : ¬HQCHard Set.univ (fun _ => 0) β := fun hard => by
  classical
  have decays := hard (fun n S => .pure (if (S 0).2 = 0 then 1 else 0)) (by efficient) 0
  obtain ⟨n, small⟩ := (eventually_inf_principal.1 (decays.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have zero (x : R n) : x.weight = 0 ↔ x = 0 :=
    ⟨fun h => R.ext (congrFun (hammingNorm_eq_zero.1 h)), fun h => by simp [h, R.weight]⟩
  have same : sparsePair n 0 0 = fun S => .pure (if (S 0).2 = 0 then 1 else 0) := funext fun S => by simp [sparsePair, zero]
  have far := sparsePair_advantage (n := n) (Nat.zero_le _) (β n)
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ n.val := pow_le_pow_right₀ one_le_two n.2.two_le
  have quarter : (2 : ℝ) / 2 ^ n.val ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  rw [same, Nat.choose_zero_right] at far
  have small := small trivial
  simp only [pow_zero, one_mul] at small
  norm_num at far
  linarith

end RingLPN.Sanity
