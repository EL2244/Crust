import SpnFromLpn.Keyed.Convolution

/-!
# Random walks on a finite group (compare Lemma 6.5)

A walk approaches the uniform law exponentially fast unless its steps are trapped in cosets of a proper subgroup. We need
this when the law of each step is itself random, and many independent walks share the same sequence of laws: the laws are
chosen by the round keys, and there is one walk for each address.
-/

noncomputable section
namespace SpnFromLpn.Decks
open Filter

variable {K : Type} [Group K]

/-- The values of `μ` lie in one coset of `N`, and they normalize `N`. -/
structure Traps (N : Subgroup K) (μ : Law K) : Prop where
  coset : ∀ a ∈ μ.support, ∀ b ∈ μ.support, a⁻¹ * b ∈ N
  conj : ∀ a ∈ μ.support, ∀ k ∈ N, a * k * a⁻¹ ∈ N

/-- In a set of laws that is closed under products, one law takes every value in a subgroup that traps them all. The
subgroup consists of the `k` for which some law takes both the values `1` and `k`, as in the proof of Lemma 8.2. -/
theorem exists_trap [Finite K] (M : Submonoid (Law K)) :
    ∃ N : Subgroup K, (∀ μ ∈ M, Traps N μ) ∧ ∃ μ ∈ M, ∀ k ∈ N, k ∈ μ.support := by
  classical
  have one : (1 : K) ∈ (1 : Law K).support := mem_support_one.2 rfl
  have undo {μ a} (hμ : μ ∈ M) (ha : a ∈ μ.support) : ∃ ν ∈ M, a⁻¹ ∈ ν.support := by
    have pow (n : ℕ) : a ^ n ∈ (μ ^ n).support := by
      induction n with
      | zero => rwa [pow_zero, pow_zero]
      | succ n ih => rw [pow_succ, pow_succ]; exact mul_mem_support ih ha
    obtain ⟨n, inv⟩ : ∃ n : ℕ, a ^ n = a⁻¹ := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers a))
    exact ⟨_, pow_mem hμ n, inv ▸ pow n⟩
  let Reached (k : K) : Prop := ∃ μ ∈ M, 1 ∈ μ.support ∧ k ∈ μ.support
  have coset {μ a b} (hμ : μ ∈ M) (ha : a ∈ μ.support) (hb : b ∈ μ.support) : Reached (a⁻¹ * b) := by
    obtain ⟨ν, hν, h⟩ := undo hμ ha
    exact ⟨ν * μ, M.mul_mem hν hμ, inv_mul_cancel a ▸ mul_mem_support h ha, mul_mem_support h hb⟩
  let N : Subgroup K :=
    { carrier := {k | Reached k}
      one_mem' := ⟨1, M.one_mem, one, one⟩
      mul_mem' := fun ⟨μ, hμ, μ1, μa⟩ ⟨ν, hν, ν1, νb⟩ =>
        ⟨μ * ν, M.mul_mem hμ hν, mem_support_mul.2 ⟨1, μ1, 1, ν1, one_mul 1⟩, mul_mem_support μa νb⟩
      inv_mem' := fun {a} ⟨_, hμ, μ1, μa⟩ => mul_one a⁻¹ ▸ coset hμ μa μ1 }
  refine ⟨N, fun μ hμ => ⟨fun a ha b hb => coset hμ ha hb, ?_⟩, ?_⟩
  · rintro a ha k ⟨κ, hκ, κ1, κk⟩
    obtain ⟨ν, hν, h⟩ := undo hμ ha
    exact ⟨μ * κ * ν, M.mul_mem (M.mul_mem hμ hκ) hν, mem_support_mul.2 ⟨_, mul_mem_support ha κ1, _, h, by simp⟩,
      mul_mem_support (mul_mem_support ha κk) h⟩
  · have all (s : Finset K) : ∃ μ ∈ M, 1 ∈ μ.support ∧ ∀ k ∈ s, Reached k → k ∈ μ.support := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, M.one_mem, one, by simp⟩
      | insert a s _ ih =>
        obtain ⟨μ, hμ, μ1, μs⟩ := ih
        simp only [Finset.mem_insert, forall_eq_or_imp]
        by_cases ha : Reached a
        · obtain ⟨ν, hν, ν1, νa⟩ := ha
          exact ⟨μ * ν, M.mul_mem hμ hν, mem_support_mul.2 ⟨1, μ1, 1, ν1, one_mul 1⟩,
            fun _ => mem_support_mul.2 ⟨1, μ1, a, νa, one_mul a⟩,
            fun k hk h => mem_support_mul.2 ⟨k, μs k hk h, 1, ν1, mul_one k⟩⟩
        · exact ⟨μ, hμ, μ1, fun h => absurd h ha, μs⟩
    have := Fintype.ofFinite K
    obtain ⟨μ, hμ, -, h⟩ := all Finset.univ
    exact ⟨μ, hμ, fun k hk => h k (Finset.mem_univ k) hk⟩

/-! ## The separation from the uniform law -/

section
variable [Fintype K]

/-- The fraction of its fair share that the rarest element lacks. -/
def separation (μ : Law K) : ℝ := 1 - Fintype.card K * ⨅ k, μ.mass k

theorem separation_spec (μ : Law K) : ∃ k, separation μ = 1 - Fintype.card K * μ.mass k ∧ ∀ a, μ.mass k ≤ μ.mass a :=
  let ⟨k, least⟩ := exists_eq_ciInf_of_finite (f := μ.mass)
  ⟨k, by rw [separation, least], fun a => least.trans_le (Finite.ciInf_le _ a)⟩

theorem separation_nonneg (μ : Law K) : 0 ≤ separation μ := by
  obtain ⟨k, e, h⟩ := separation_spec μ
  have := Finset.sum_le_sum (s := Finset.univ) fun a _ => h a
  rw [μ.sum_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem separation_le_one (μ : Law K) : separation μ ≤ 1 :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (le_ciInf μ.mass_nonneg))

theorem separation_lt_one {μ : Law K} (h : ∀ k, k ∈ μ.support) : separation μ < 1 :=
  let ⟨k, e, _⟩ := separation_spec μ
  e.trans_lt (sub_lt_self _ (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Law.mass_pos (h k))))

theorem close_separation (μ : Law K) : Close (separation μ) μ (unif K) := by
  classical
  obtain ⟨k, e, h⟩ := separation_spec μ
  refine Close.symm (close_of_pr_le fun E => ?_)
  have pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have low : (unif K).pr E * (1 - separation μ) ≤ μ.pr E := by
    rw [μ.pr_eq_sum, pr_unif, e, sub_sub_cancel, ← mul_assoc, div_mul_cancel₀ _ pos.ne', ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => h a
  nlinarith [(unif K).pr_le_one E, separation_nonneg μ]

theorem separation_mul_le (μ ν : Law K) : separation (μ * ν) ≤ separation μ * separation ν := by
  obtain ⟨k, eμ, hμ⟩ := separation_spec μ
  obtain ⟨l, eν, hν⟩ := separation_spec ν
  obtain ⟨z, e, -⟩ := separation_spec (μ * ν)
  have mass : (μ * ν).mass z = ∑ a, μ.mass a * ν.mass (a⁻¹ * z) := by
    rw [← Law.ex_eq_sum_mass]
    exact μ.ex_congr fun a => ν.pr_congr fun b => eq_inv_mul_iff_mul_eq.symm
  have total : ∑ a, ν.mass (a⁻¹ * z) = 1 := (((Equiv.inv K).trans (Equiv.mulRight z)).sum_comp ν.mass).trans ν.sum_mass
  have excess : 0 ≤ ∑ a, (μ.mass a - μ.mass k) * (ν.mass (a⁻¹ * z) - ν.mass l) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (sub_nonneg.2 (hμ _)) (sub_nonneg.2 (hν _))
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, total, μ.sum_mass, ← mass,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at excess
  rw [e, eμ, eν]
  nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card K)) excess]

theorem ex_separation_mul_le (ζ ξ : Law (Law K)) : (ζ * ξ).ex separation ≤ ζ.ex separation * ξ.ex separation := by
  rw [ex_mul, ← Law.ex_mul_const]
  exact ζ.ex_mono fun μ => (ξ.ex_mono (separation_mul_le μ)).trans (ξ.ex_const_mul _ _).le

theorem ex_separation_pow_le (ζ : Law (Law K)) (n : ℕ) : (ζ ^ n).ex separation ≤ ζ.ex separation ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact separation_le_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ex_separation_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (ζ.ex_nonneg _ separation_nonneg))

/-- If no proper subgroup traps the steps, then a constant number of them halves the expected separation. -/
theorem ex_separation_le {ζ : Law (Law K)} (free : ∀ N, (∀ μ ∈ ζ.support, Traps N μ) → N = ⊤) :
    ∀ᶠ C : ℕ in atTop, ∀ t : ℕ, (ζ ^ (C * t)).ex separation ≤ 1 / 2 ^ t := by
  obtain ⟨N, traps, μ, ⟨n, hμ⟩, all⟩ := exists_trap (K := K)
    { carrier := {μ | ∃ n : ℕ, μ ∈ (ζ ^ n).support}
      one_mem' := ⟨0, by rw [pow_zero, mem_support_one]⟩
      mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [pow_add]; exact mul_mem_support hm hn⟩ }
  obtain rfl := free N fun μ hμ => traps μ ⟨1, by rwa [pow_one]⟩
  have progress : (ζ ^ n).ex separation < 1 :=
    ((ζ ^ n).ex_lt_ex (fun μ _ => separation_le_one μ)
      ⟨μ, hμ, separation_lt_one fun k => all k (Subgroup.mem_top k)⟩).trans_eq (Law.ex_const _ 1)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) progress
  filter_upwards [eventually_ge_atTop (n * j)] with C hC t
  have half : (ζ ^ C).ex separation ≤ 1 / 2 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hC
    rw [pow_add, pow_mul]
    exact (ex_separation_mul_le _ _).trans <|
      (mul_le_of_le_one_right (Law.ex_nonneg _ _ separation_nonneg) (Law.ex_le_const _ separation_le_one)).trans <|
      (ex_separation_pow_le _ j).trans hj.le
  rw [pow_mul, ← one_div_pow]
  exact (ex_separation_pow_le _ t).trans (pow_le_pow_left₀ (Law.ex_nonneg _ _ separation_nonneg) half t)

end

/-! ## Mixing -/

/-- Each walk in `I` takes a step. The steps are independent, and have one law, which is drawn from `ζ`. -/
def parallel (I : Type) [Finite I] (ζ : Law (Law K)) : Law (I → K) := ζ.bind (·.iid I)

theorem parallel_pow (I : Type) [Finite I] (ζ : Law (Law K)) (n : ℕ) : parallel I ζ ^ n = parallel I (ζ ^ n) := by
  have iid_mul (μ ν : Law K) : (μ * ν).iid I = μ.iid I * ν.iid I :=
    (Law.pi_bind _ _).trans (Law.bind_congr _ fun _ => Law.pi_map _ _)
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (Law.pi_pure 1).symm
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    refine Law.ext' fun φ => ?_
    simp only [parallel, Law.ex_bind, ex_mul, iid_mul]
    exact Law.ex_congr _ fun _ => Law.ex_comm _ _ _

/-- **Mixing.** After `C t` steps every walk is within `2 ^ (-t)` of uniform, independently of the others. -/
theorem parallel_mixes [Finite K] {ζ : Law (Law K)} (free : ∀ N, (∀ μ ∈ ζ.support, Traps N μ) → N = ⊤) :
    ∀ᶠ C : ℕ in atTop, ∀ (I : Type) [Finite I] (t : ℕ), Close (Nat.card I / 2 ^ t) (parallel I ζ ^ (C * t)) (unif _) := by
  have := Fintype.ofFinite K
  filter_upwards [ex_separation_le free] with C hC I _ t
  have := Fintype.ofFinite I
  have close := Close.bind_ex (ζ ^ (C * t)) fun μ => (close_separation μ).iid I
  rw [Law.bind_const, ← unif_fun, Law.ex_const_mul] at close
  rw [parallel_pow, Nat.card_eq_fintype_card, ← mul_one_div]
  exact close.mono (mul_le_mul_of_nonneg_left (hC t) (Nat.cast_nonneg _))

/-- A single walk mixes if a step can take every value. -/
theorem pow_mixes [Finite K] {μ : Law K} (all : ∀ k, k ∈ μ.support) :
    ∀ᶠ C : ℕ in atTop, ∀ t : ℕ, Close (1 / 2 ^ t) (μ ^ (C * t)) (unif K) := by
  have := Fintype.ofFinite K
  have free (N) (h : ∀ ν ∈ (Law.pure μ).support, Traps N ν) : N = ⊤ :=
    eq_top_iff.2 fun k _ => by simpa using (h μ (by simp [Law.support_pure])).coset 1 (all 1) k (all k)
  have pure_pow (n : ℕ) : Law.pure μ ^ n = Law.pure (μ ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ, pow_succ, ih]; rfl
  filter_upwards [ex_separation_le free] with C hC t
  exact (close_separation _).mono (by simpa only [pure_pow, Law.ex_pure] using hC t)

end SpnFromLpn.Decks
