import SparseSearchToDecision.Statements
import SparseSearchToDecision.Threshold.RingSum

/-!
# Search is easy beyond the exponent `t / 2` (Remark 9.6)

The reductions lose only `n ^ γ` in the samples, and just below `t / 2` there is a distinguisher to which they apply.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

variable {n k : ℕ} {e₀ : Fin k} {P : Predicate k} {θ σ γ : ℝ}

/-! ## Sparse LPN -/

theorem BoundedNoise.noiseRate {η : ℕ → ℝ} (bounded : BoundedNoise η) (γ_pos : 0 < γ) : NoiseRate γ η := by
  obtain ⟨η₀, lt_half, bounded⟩ := bounded
  have bias : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ / 3) ≤ 1 - 2 * η₀ := by growth
  filter_upwards [bounded, bias] with n ⟨nonneg, le⟩ bias using ⟨nonneg, by linarith⟩

/-- The reduction of Theorem 6.1 applies to the distinguisher that adds the labels of a ring. -/
theorem sparse_lpn_easy_beyond : SparseLpnEasyBeyond := fun k η σ three bounded beyond hard => by
  obtain ⟨β, β_pos, lt_one, β_le⟩ := exists_smallExponent (sub_pos.2 beyond)
  generalize (β : ℝ) = β at β_pos lt_one β_le
  obtain ⟨σ', close⟩ : ∃ σ' : ℝ, σ' = k / 2 - β / 8 := ⟨_, rfl⟩
  have one_le : 1 ≤ σ' := by linarith [show (3 : ℝ) ≤ k from mod_cast three]
  have γ_pos : 0 < σ - σ' := by linarith
  have weak (L : ℕ) := (reduces_sparseLpn .distinct three one_le γ_pos (bounded.noiseRate γ_pos)).weak (L := L)
    (by rwa [add_sub_cancel]) one_le (by linarith) (β := β) ⟨β_pos, lt_one, by linarith⟩
  obtain ⟨η₀, lt_half, bounded⟩ := bounded
  obtain ⟨L, L_pos, c, strong⟩ := exists_not_weak (I := (univ : Finset (Fin k))) (σ := σ') (θ := 1 - 2 * η₀)
    (by linarith) (by rw [card_fin]; omega) β_pos lt_one (by rwa [card_fin])
  obtain ⟨n, weak, strong, ⟨nonneg, le⟩, one_le⟩ :=
    ((weak L L_pos c).and (strong.and (bounded.and (eventually_ge_atTop 1)))).exists
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D, circuit, strong⟩ := strong
  rw [card_fin] at strong
  exact strong _ _ (noisyXor_actsAsParity nonneg (by linarith)) (le_trans (by linarith) (le_abs_self _))
    (weak D circuit)

/-! ## Goldreich's function -/

/-- A statistic of polynomial size on `n ^ τ` samples inverts the function at every larger exponent (Section 8). -/
theorem not_oneWayAt_of_statistic {P : Str k → F2} {τ : ℝ} {c d : ℕ} (pos : 0 < τ) (lt : τ < σ) (d_pos : 0 < d)
    (statistic : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ M, n ≤ M ∧ M ≤ power n τ ∧ HasStatistic .distinct (deterministic P) n M d (n ^ c) (n ^ c)) :
    ¬OneWayAt P σ := fun oneWay => by
  obtain ⟨C, lists⟩ := listsKey_of_statistic k
  obtain ⟨C', invert⟩ := ListsKey.exists_inverter P
  obtain ⟨e, e_large⟩ := exists_nat_gt σ
  have six : Tendsto (fun n : ℕ => 6 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have few : ∀ᶠ n in atTop, power n τ ≤ n ^ e ∧ power (6 * n) σ ≤ n ^ e := by
    have := lt.trans e_large
    growth
  have enough : ∀ᶠ n in atTop, C * power n τ * d ^ 2 * Nat.log 2 n ≤ power (6 * n) σ := by growth
  have polynomial : ∀ᶠ n in atTop, (n ^ (c + e + 1)) ^ C ≤ 2 ^ n := by growth
  obtain ⟨n, oneWay, statistic, ⟨few, few'⟩, enough, polynomial, d_le, large⟩ :=
    ((six.eventually (oneWay (((c + e + 1) * C + e + 7) * C' + (c + e + 1) * C + c + 3))).and (statistic.and
      (few.and (enough.and (polynomial.and ((eventually_ge_atTop (2 ^ d)).and (eventually_ge_atTop 5))))))).exists
  have : NeZero n := ⟨by omega⟩
  have two : 2 ≤ n := by omega
  obtain ⟨M, n_le, M_le, statistic⟩ := statistic
  have M_le' := M_le.trans few
  have list := lists .distinct _ n (6 * n) M _ d _ (n ^ (c + e + 1))
    (statistic.mono le_rfl le_rfl (by positivity) (by pow_bound)) d_pos (by pow_bound) n_le (by pow_bound) polynomial
    (.inl (by omega)) (le_trans (by gcongr) enough)
  rw [← pow_mul] at list
  obtain ⟨inverter, small, succeeds⟩ := invert _ _ _ _ _ (n ^ ((c + e + 1) * C + e + 7)) _ list (by pow_bound)
    (by pow_bound) (by pow_bound) (by pow_bound)
  rw [← pow_mul] at small
  have rarely := oneWay inverter (small.mono (le_trans (by pow_bound) (Nat.pow_le_pow_left (by omega : n ≤ 6 * n) _)))
  linarith [succeeds.trans rarely, one_div_le_fifth large]

/-- If the label is correlated with a single input, then the mean label of the samples that hold a fixed position there
is a statistic. -/
theorem hasStatistic_of_single [NeZero n] {M T : ℕ} (parity : ActsAsParity P {e₀} θ) (large : 2 * k ^ 2 ≤ n)
    (many : 128 * n ≤ θ ^ 2 * M) (margin : 2 * n ^ 2 ≤ θ ^ 2 * T) :
    HasStatistic .distinct P n M 1 (Statistic.tableSize n k 1) T := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have M_pos : (0 : ℝ) < M := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) many) (sq_nonneg θ)
  have T_pos : (0 : ℝ) < T := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) margin) (sq_nonneg θ)
  have : NeZero M := ⟨Nat.cast_ne_zero.1 M_pos.ne'⟩
  obtain ⟨v, -, often⟩ : ∃ v ∈ univ, (1 / n : ℝ) ≤ (Positions.distinct.tuple n k).pr (· e₀ = v) :=
    exists_le_of_sum_le univ_nonempty
      (le_of_eq_of_le (by simp [pos.ne']) ((Positions.distinct.tuple n k).map (· e₀)).sum_pr.ge)
  generalize hp : (Positions.distinct.tuple n k).pr (· e₀ = v) = p at often
  let B (z : Sample n k) : Law F2 := if z.1 e₀ = v then .pure z.2 else unif F2
  have sign (z : Sample n k) : meanSign (B z) = ind (z.1 e₀ = v) * bitSign z.2 := by
    by_cases h : z.1 e₀ = v <;> simp [B, h]
  have unbiased (μ : Law (Sample n k)) (g : Sample n k → ℝ) : ((μ.iid (Fin M)).ex fun W => (law W).ex g) = μ.ex g :=
    congrArg (·.ex g) (list_bind_pick (K := Fin M) μ)
  have error (x : Str n) :
      (((Positions.distinct.sample P x).iid (Fin M)).variance fun W => (law W).ex fun z => meanSign (B z)) ≤ p / M := by
    rw [Law.variance_eq, unbiased]
    simp only [sq, PlugIn.ex_average_mul_average, Law.covariance_self, Fintype.card_fin, add_sub_cancel_left]
    refine div_le_div_of_nonneg_right ((Law.variance_le_ex_sq _ _).trans_eq ?_) M_pos.le
    simp only [sign, mul_pow, ind_sq, bitSign_sq, mul_one, ex_ind]
    rw [← hp, ← Positions.distinct.sample_map_fst P x, Law.pr_map]
  have coefficient : Cube.coeff (fun x => (Positions.distinct.sample P x).ex fun z => meanSign (B z)) {v} = θ * p := by
    simp only [Cube.coeff, sign, Positions.sample, Law.ex_bind, Law.ex_map, Law.ex_const_mul, ← Law.ex_mul_const]
    rw [Law.ex_comm, ← hp, ← ex_ind, ← Law.ex_const_mul]
    refine Law.ex_congr_support _ fun a possible => ?_
    by_cases h : a e₀ = v
    · simpa [← h, meanSign, Cube.chi] using parity.ex_prod (A := fun _ : Unit => a)
        (fun _ => (Positions.distinct.mem_support_tuple large).1 possible rfl) (fun _ _ other => (other rfl).elim) univ
    · simp [h]
  refine ⟨∅, unif _, fun W => (unif (Fin M)).bind fun i => B (W i), by simp, fun x y _ => by simp [mass_unif],
    .coins _ fun i => Statistic.randomCirc_table (S := {i}) (fun W W' same => congrArg B (same i (by simp))) (by simp),
    ?_⟩
  change 64 * ((unif (Str n)).ex fun x => Law.variance _ fun W => (law W).ex fun z => meanSign (B z)) + 1 / T ≤
    (unif (Str n)).variance fun x => Law.ex _ fun W => (law W).ex fun z => meanSign (B z)
  simp only [unbiased]
  have p_pos : 0 < p := (one_div_pos.2 pos).trans_le often
  rw [div_le_iff₀ pos] at often
  calc _ ≤ 64 * (p / M) + 1 / T := by gcongr; exact Law.ex_le_const _ error
    _ ≤ (θ * p) ^ 2 / 2 + (θ * p) ^ 2 / 2 := by
        refine add_le_add ?_ ?_
        · rw [← mul_div_assoc, div_le_div_iff₀ M_pos two_pos]
          nlinarith [mul_le_mul_of_nonneg_left many (sq_nonneg p), mul_le_mul_of_nonneg_left often p_pos.le]
        · rw [div_le_div_iff₀ T_pos two_pos]
          nlinarith [mul_le_mul_of_nonneg_left margin (sq_nonneg p), one_le_pow₀ (n := 2) often]
    _ = (θ * p) ^ 2 := add_halves _
    _ ≤ _ := by
        rw [Cube.variance_eq, ← coefficient]
        exact single_le_sum (f := fun S => Cube.coeff _ S ^ 2) (fun _ _ => sq_nonneg _) (by simp)

/-- For `t ≥ 2` the statistic comes from rings, by Proposition 7.2. -/
theorem local_functions_easy_beyond : LocalFunctionsEasyBeyond := by
  intro k t P σ three balanced correlated one_lt beyond
  obtain ⟨t', resilient, not_more⟩ := balanced.exists_resilience
  obtain ⟨I, θ, parity, nonzero, small, not_immune⟩ :=
    exists_actsAsParity resilient.balanced fun immune => not_more (resilient_iff.2 ⟨resilient.balanced, immune⟩)
  obtain rfl : #I = t' := by_contra fun smaller => not_immune (resilient.mono (by omega)).correlationImmune
  have below : (#I : ℝ) / 2 < σ := lt_of_le_of_lt
    (by gcongr; exact not_lt.1 fun lt => correlated (resilient.mono (by omega))) beyond
  have bias : 0 < θ ^ 2 := by positivity
  obtain one | two := le_or_gt #I 1
  · obtain ⟨e₀, rfl⟩ := card_eq_one.1 (le_antisymm one (Nat.pos_of_ne_zero fun zero => not_more (zero ▸ resilient)))
    obtain ⟨τ, above, lt⟩ := _root_.exists_between one_lt
    have many : ∀ᶠ n : ℕ in atTop, 128 * n ≤ θ ^ 2 * power n τ := by growth
    have margin : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ 2 ≤ θ ^ 2 * (n ^ (k + 3) : ℕ) := by growth
    have size : ∀ᶠ n : ℕ in atTop, Statistic.tableSize n k 1 ≤ n ^ (k + 3) := by
      unfold Statistic.tableSize
      growth
    refine not_oneWayAt_of_statistic (c := k + 3) (by linarith) lt one_pos ?_
    filter_upwards [many, margin, size, eventually_ge_atTop (2 * k ^ 2)] with n many margin size large _
    exact ⟨_, le_power above.le n, le_rfl,
      (hasStatistic_of_single parity large many margin).mono le_rfl size (Nat.pow_pos (NeZero.pos n)) le_rfl⟩
  · obtain ⟨β, β_pos, lt_one, β_le⟩ := exists_smallExponent (sub_pos.2 below)
    generalize (β : ℝ) = β at β_pos lt_one β_le
    obtain ⟨σ', close⟩ : ∃ σ' : ℝ, σ' = #I / 2 - β / 8 := ⟨_, rfl⟩
    have range : 1 < σ' + β := by linarith [show (2 : ℝ) ≤ #I from mod_cast two]
    have σ_pos : 0 < σ' := by linarith
    obtain ⟨L, L_pos, c, strong⟩ := exists_not_weak (abs_pos.2 nonzero) two β_pos lt_one close
    obtain ⟨C, statistic⟩ := exists_statistic resilient.nonconstant resilient.correlationImmune
    have samples : ∀ᶠ n : ℕ in atTop, n ≤ 2 ^ 23 * polynomialBase β n * L * power n σ' ∧
        2 ^ 23 * polynomialBase β n * L * power n σ' ≤ power n (σ' + 2 * β) := by growth
    refine not_oneWayAt_of_statistic (τ := σ' + 2 * β) (c := c + C * L + 1) (d := k * L) (by linarith) (by linarith)
      (by positivity) ?_
    filter_upwards [strong, samples, eventually_inRange (t := #I) C L_pos β_pos lt_one σ_pos (by linarith),
      eventually_ge_atTop 2] with n strong ⟨many, few⟩ inRange two _
    obtain ⟨D, circuit, strong⟩ := strong
    exact ⟨_, many, few, (statistic .distinct n _ _ L _ D inRange circuit
      ((not_lt.1 (strong _ _ parity le_rfl)).trans_eq (labelAdvantage_eq resilient.balanced _ _))).mono le_rfl
      (by pow_bound) (by positivity) (by pow_bound)⟩

end SparseSearchToDecision
