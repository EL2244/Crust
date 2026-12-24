import Shared.Algebra.Codes.GilbertVarshamov
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Logb
import Shared.Probability.RandomSubsets
import TestableCodes.Central.Extension
import TestableCodes.Test.Buckets
import TestableCodes.Walk.Cayley

/-!
# The definitions mean what they should

Nothing here is needed for the main theorems. These facts show that a local test is a real demand, and that Theorem 1.1
is optimal, up to constant factors, both in its redundancy and in its number of queries. A few small objects that fail
the other definitions show that those ask for something too.
-/

namespace TestableCodes
open Filter Finset Real

variable {ι : Type} [Fintype ι] {N d : ℕ} {C : ℝ} {𝒞 : LinearCode F₂ (Fin N)} {T : Law (SpotCheck (Fin N))}
  {x : Fin N → F₂}

/-! ## The redundancy -/

theorem dim_add_redundancy (𝒞 : LinearCode F₂ (Fin N)) : 𝒞.dim + redundancy 𝒞 = N :=
  𝒞.dim_add_dim_dual.trans (Fintype.card_fin N)

/-- The redundancy is `N - log₂ |𝒞|`. In this form it makes sense for codes that are not linear. -/
theorem redundancy_eq_sub_logb (𝒞 : LinearCode F₂ (Fin N)) :
    redundancy 𝒞 = N - logb 2 (𝒞 : Set (Fin N → F₂)).ncard := by
  have size : (𝒞 : Set (Fin N → F₂)).ncard = Fintype.card F₂ ^ 𝒞.dim := (Nat.card_coe_set_eq _).symm.trans 𝒞.natCard_eq
  rw [size, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, eq_sub_iff_add_eq']
  exact_mod_cast dim_add_redundancy 𝒞

/-! ## The redundancy is optimal up to a constant factor -/

/-- **The sphere-packing bound.** A binary code of distance greater than `2 t`, linear or not, has redundancy at least
about `t log₂ N`, because the spheres of radius `t` around its words are disjoint. -/
theorem sphere_packing {𝒞 : Set (Fin N → F₂)} {t : ℕ} (nonempty : 𝒞.Nonempty) (long : t ≤ N)
    (distance : (2 * t : ℕ) < Code.minDist 𝒞) : t * logb 2 (N / t) ≤ N - logb 2 𝒞.ncard := by
  have apart : Code.DistanceAtLeast 𝒞 (2 * t + 1 : ℕ) := Code.le_minDist_iff.1 (Order.add_one_le_of_lt distance)
  have packing := calc 𝒞.ncard * N.choose t
    _ ≤ 𝒞.ncard * Code.ballVolume 2 N t := Nat.mul_le_mul_left _ (by simp [Code.ballVolume, sum_range_succ])
    _ ≤ 2 ^ N := by simpa using apart.card_mul_ballVolume_le (r := t) (by simp)
  have words : (0 : ℝ) < 𝒞.ncard := Nat.cast_pos.2 ((Set.ncard_pos 𝒞.toFinite).2 nonempty)
  have sphere : (0 : ℝ) < (N / t) ^ t := by
    obtain rfl | pos := t.eq_zero_or_pos
    · simp
    · exact pow_pos (div_pos (Nat.cast_pos.2 (pos.trans_le long)) (Nat.cast_pos.2 pos)) t
  rw [le_sub_iff_add_le', ← logb_pow, ← logb_mul words.ne' sphere.ne',
    logb_le_iff_le_pow one_lt_two (mul_pos words sphere)]
  exact (mul_le_mul_of_nonneg_left (Nat.div_pow_le_choose long) words.le).trans (by exact_mod_cast packing)

/-- **The redundancy in Theorem 1.1 is within the factor `C` of the least possible,** among all binary codes of the same
length and distance, testable or not. -/
theorem HasTestableCodes.near_optimal (h : HasTestableCodes d C) (hd : 2 ≤ d) :
    ∃ᶠ N : ℕ in atTop, ∃ (𝒞 : LinearCode F₂ (Fin N)) (T : Law (SpotCheck (Fin N))), d < 𝒞.minDist ∧ IsLocalTest 𝒞 d T ∧
      ∀ 𝒞' : Set (Fin N → F₂), 𝒞'.Nonempty → d < Code.minDist 𝒞' → redundancy 𝒞 ≤ C * (N - logb 2 𝒞'.ncard) := by
  refine (h.and_eventually (eventually_gt_atTop 1)).mono ?_
  rintro N ⟨⟨𝒞, T, distance, small, test⟩, long⟩
  refine ⟨𝒞, T, distance, test, fun 𝒞' nonempty distance' => small.trans ?_⟩
  have nonneg : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans small) (logb_pos one_lt_two (Nat.one_lt_cast.2 long))
  have packing := sphere_packing (t := 1) nonempty long.le ((Nat.cast_le.2 hd).trans_lt distance')
  exact mul_le_mul_of_nonneg_left (by simpa using packing) nonneg

/-- **The constant cannot be less than `⌊d / 2⌋`,** which is its value for BCH codes. -/
theorem HasTestableCodes.half_le (h : HasTestableCodes d C) : (d / 2 : ℕ) ≤ C := by
  have twice := Nat.mul_div_le d 2
  generalize d / 2 = t at twice
  by_contra! less
  have grows : ∀ᶠ N : ℕ in atTop, t * logb 2 t / (t - C) < logb 2 N :=
    ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨N, ⟨𝒞, -, distance, small, -⟩, large, long⟩ := (h.and_eventually (grows.and (eventually_ge_atTop t))).exists
  have apart : (2 * t : ℕ) < 𝒞.minDist := lt_of_le_of_lt (by exact_mod_cast twice) distance
  have packing := sphere_packing (Submodule.nonempty 𝒞) long apart
  rw [← redundancy_eq_sub_logb] at packing
  have expand : t * logb 2 (N / t) = t * (logb 2 N - logb 2 t) := by
    obtain rfl | pos := t.eq_zero_or_pos
    · simp
    · rw [logb_div (Nat.cast_ne_zero.2 (by omega)) (by positivity)]
  rw [div_lt_iff₀ (sub_pos.2 less)] at large
  linarith

/-! ## A local test has something to reject -/

/-- The word with its errors at the positions in `S`. -/
def errorsAt (S : Finset (Fin N)) : Fin N → F₂ := fun z => if z ∈ S then 1 else 0

/-- A word with `⌈d / 3⌉` errors is that far from the code, since a closer codeword would have weight at most `d`. -/
theorem far_errorsAt (distance : d < 𝒞.minDist) {S : Finset (Fin N)} (size : #S = (d + 2) / 3) :
    (d / 3 : ℝ) ≤ distanceTo 𝒞 (errorsAt S) := by
  have errors : hammingNorm (errorsAt S) = #S := by simp [hammingNorm, errorsAt]
  generalize errorsAt S = x at errors
  suffices d ≤ distanceTo 𝒞 x * 3 from (div_le_iff₀ three_pos).2 (by exact_mod_cast this)
  by_contra close
  obtain ⟨c, codeword, nearest⟩ := (distanceTo_le_iff (𝒞 := 𝒞) (w := x)).1 le_rfl
  have triangle : hammingNorm c ≤ hammingDist x c + hammingNorm x := by
    simpa only [hammingDist_zero_right] using hammingDist_triangle_left c 0 x
  obtain rfl : c = 0 := lt_minDist_iff.1 distance c codeword (by omega)
  rw [hammingDist_zero_right] at nearest
  omega

theorem exists_far_word (distance : d < 𝒞.minDist) (long : d ≤ N) : ∃ x, (d / 3 : ℝ) ≤ distanceTo 𝒞 x := by
  obtain ⟨S, -, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := (d + 2) / 3) (by simp; omega)
  exact ⟨errorsAt S, far_errorsAt distance size⟩

/-! ## A local test cannot cheat -/

/-- A local test accepts a word that looks like a codeword at the positions that it reads. -/
theorem IsLocalTest.accepts_of_agree (test : IsLocalTest 𝒞 d T) {t : SpotCheck (Fin N)} (ht : t ∈ T.support)
    {c : Fin N → F₂} (codeword : c ∈ 𝒞) (agree : ∀ z ∈ t.queries, c z = x z) : t.Accepts x := by
  have same : (fun z : t.queries => c z) = fun z : t.queries => x z := funext fun z => agree z z.2
  rw [SpotCheck.Accepts, ← same]
  exact Law.pr_eq_one_iff.1 (test.accepts c codeword) t ht

/-- **A code whose nonzero parity checks all have more than `N / d` positions has no local test,** because any values
that a test reads are consistent with some codeword. This is why BCH codes are not locally testable. -/
theorem not_isLocalTest (distance : d < 𝒞.minDist) (long : d ≤ N)
    (heavy : ∀ c ∈ 𝒞.dual, c ≠ 0 → (N / d : ℝ) < hammingNorm c) : ¬IsLocalTest 𝒞 d T := by
  intro test
  obtain ⟨x, far⟩ := exists_far_word distance long
  obtain ⟨t, ht, rejects⟩ := Law.pr_pos_iff.1 ((test.rejects x far).trans_lt' (by norm_num))
  have few : (#t.queries : ℝ) ≤ N / d := by simpa using test.few_queries t ht
  obtain ⟨c, codeword, agree⟩ : ∃ c ∈ 𝒞, ∀ z ∈ t.queries, c z = x z := by
    refine (𝒞.forall_exists_agree_iff t.queries).2 (fun c check inside => ?_) x
    have light : (hammingNorm c : ℝ) ≤ #t.queries := Nat.cast_le.2 (hammingNorm_le_card inside)
    by_contra nonzero
    linarith [heavy c check nonzero]
  exact rejects (test.accepts_of_agree ht codeword agree)

/-- Such codes exist: the repetition code of length `3` has distance `3`, and each of its checks reads two positions. -/
theorem repetition_not_isLocalTest (T : Law (SpotCheck (Fin 3))) :
    ¬IsLocalTest (.ofParityCheck !![1, 1, 0; 0, 1, 1]) 2 T := by
  refine not_isLocalTest (lt_minDist_iff.2 ?_) (by norm_num) fun c check nonzero => ?_
  · simp only [LinearCode.mem_ofParityCheck]
    decide
  have even : 1 ⬝ᵥ c = 0 := check 1 (LinearCode.mem_ofParityCheck.2 (by decide))
  have two : 2 ≤ hammingNorm c := by
    clear check
    revert c
    decide
  exact lt_of_lt_of_le (by norm_num) (Nat.cast_le.2 two)

/-- **No test can make do with fewer than `N / (4 d)` queries,** since it would usually miss all of `⌈d / 3⌉` randomly
placed errors. -/
theorem IsLocalTest.exists_many_queries (test : IsLocalTest 𝒞 d T) (distance : d < 𝒞.minDist) (long : d < N) :
    ∃ t ∈ T.support, N ≤ 4 * d * #t.queries := by
  classical
  have nonempty : ((univ : Finset (Fin N)).powersetCard ((d + 2) / 3)).Nonempty :=
    powersetCard_nonempty.2 (by simp; omega)
  let errors := unifOn _ nonempty
  -- Some spot check rejects random errors with probability at least 1 / 4.
  obtain ⟨t, ht, best⟩ := T.exists_mem_ex_le fun t => errors.pr fun S => ¬t.Accepts (errorsAt S)
  -- It can do that only by reading one of them.
  have reads (S) (rejects : ¬t.Accepts (errorsAt S)) : ∃ z ∈ t.queries, z ∈ S := by
    by_contra! misses
    exact rejects (test.accepts_of_agree ht 𝒞.zero_mem fun z hz => (ite_eq_right (misses z hz)).symm)
  have one (z) : errors.pr (z ∈ ·) ≤ d / N := by
    rw [pr_powersetCard_mem nonempty (mem_univ z), card_univ, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) N.cast_nonneg
  have union := calc (1 / 4 : ℝ)
    _ ≤ errors.ex fun S => T.pr (¬·.Accepts (errorsAt S)) :=
      Law.const_le_ex_support _ fun S hS => test.rejects _ (far_errorsAt distance (by simpa [errors] using hS))
    _ = T.ex fun t => errors.pr fun S => ¬t.Accepts (errorsAt S) := Law.ex_comm errors T _
    _ ≤ errors.pr fun S => ∃ z ∈ t.queries, z ∈ S := best.trans (Law.pr_mono _ reads)
    _ ≤ #t.queries * (d / N) := Law.pr_exists_mem_le_card_mul _ _ fun z _ => one z
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 (by omega))] at union
  exact ⟨t, ht, by exact_mod_cast (by linarith : (N : ℝ) ≤ 4 * d * #t.queries)⟩

/-- **Theorem 7.2 (c) is nearly tight.** If a random parity check reads each position with probability `p`, then a word
at distance `Δ` from the code violates it with probability at most `Δ p`. -/
theorem pr_violated_le {𝒞 : LinearCode F₂ ι} {check : Law (ι → F₂)} {p : ℝ}
    (checks : ∀ c ∈ check.support, c ∈ 𝒞.dual) (reads : ∀ z, (check.pr fun c => c z = 1) = p) (x : ι → F₂) :
    (check.pr fun c => c ⬝ᵥ x = 1) ≤ distanceTo 𝒞 x * p := by
  obtain ⟨y, codeword, nearest⟩ := (distanceTo_le_iff (𝒞 := 𝒞) (w := x)).1 le_rfl
  -- A violated check reads a position at which x differs from the nearest codeword y.
  have error (c) (hc : c ∈ check.support) (violated : c ⬝ᵥ x = 1) : ∃ z ∈ ({z | x z ≠ y z} : Finset ι), c z = 1 := by
    have differs : c ⬝ᵥ (x - y) ≠ 0 := by
      simp [dotProduct_sub, violated, dotProduct_comm c y, checks c hc y codeword]
    obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero differs
    exact ⟨z, mem_filter.2 ⟨mem_univ z, sub_ne_zero.1 (right_ne_zero_of_mul hz)⟩,
      F₂.ne_zero_iff.1 (left_ne_zero_of_mul hz)⟩
  rw [← nearest.antisymm (distanceTo_le_iff.2 ⟨y, codeword, le_rfl⟩)]
  exact (check.pr_mono_support error).trans (Law.pr_exists_mem_le_card_mul _ _ fun z _ => (reads z).le)

/-! ## Hashes -/

open Matrix in
/-- **One fixed hash does not count errors,** because some two positions always share a bucket. -/
theorem not_countsErrors_pure {K n : ℕ} {γ : ℝ} {V : LinearCode F₂ (Position n)} (φ : Hash K n) (short : K < n)
    (hd : 1 ≤ d) (hγ : γ < 1) : ¬CountsErrors V (.pure φ) d γ := fun h => by
  obtain ⟨z, z', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (φ *ᵥ ·)
    (by simpa using Nat.pow_lt_pow_right one_lt_two short)
  have separates := h.separates {z, z'} (card_le_two.trans (by omega))
  rw [Law.pr_eq_zero_iff.2 fun φ' mem apart => ne (apart (by simp) (by simp) (by simp_all))] at separates
  linarith

/-! ## Cayley graphs -/

/-- The entries in each row are the probabilities of the steps from one vertex. -/
theorem cayleyWalk_stochastic {m : ℕ} (𝒟 : Law (Fin m → F₂)) : cayleyWalk 𝒟 ∈ Matrix.rowStochastic ℝ (Fin m → F₂) :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨fun _ _ => 𝒟.pr_nonneg _, fun v => (𝒟.map (v + ·)).sum_mass⟩

/-- **Each half of Theorem 1.2 is easy alone.** The walk that never moves has only the eigenvalue `1`, -/
theorem card_eigenvalues_pure_zero {m : ℕ} :
    #{i | (isHermitian_cayleyWalk (.pure (0 : Fin m → F₂))).eigenvalues i = 1} = 2 ^ m := by
  rw [Walk.card_eigenvalues _ (· = 1)]
  have dual : Nat.card (Module.Dual F₂ (Fin m → F₂)) = 2 ^ m := by simp [Walk.card_dual]
  simpa [Walk.eigenvalue, ← Nat.card_eq_fintype_card] using dual

/-- but no set expands. -/
theorem expansion_pure_zero {m : ℕ} (S : Finset (Fin m → F₂)) : expansion (cayleyWalk (.pure 0)) S = 0 := by
  refine div_eq_zero_iff.2 (.inl (sum_eq_zero fun v hv => sum_eq_zero fun v' hv' => ?_))
  have ne : v ≠ v' := fun same => mem_compl.1 hv' (same ▸ hv)
  simp [cayleyWalk, Law.pr_pure, ne]

/-- In the complete graph every small set expands, -/
theorem expansion_unif {m : ℕ} {S : Finset (Fin m → F₂)} (nonempty : S.Nonempty) :
    expansion (cayleyWalk (unif _)) S = 1 - #S / 2 ^ m := by
  have step (v v' : Fin m → F₂) : cayleyWalk (unif _) v v' = 1 / 2 ^ m :=
    ((unif _).pr_congr fun c => eq_sub_iff_add_eq'.symm).trans (by simp [pr_unif_eq])
  have size : (#Sᶜ : ℝ) = 2 ^ m - #S := by rw [card_compl, Nat.cast_sub (card_le_univ S)]; simp
  have pos : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 nonempty.card_pos.ne'
  simp only [expansion, step, sum_const, nsmul_eq_mul, size]
  field_simp

/-- but only one eigenvalue is not zero. -/
theorem card_eigenvalues_unif {m : ℕ} :
    #{i | (isHermitian_cayleyWalk (unif (Fin m → F₂))).eigenvalues i ≠ 0} = 1 := by
  classical
  have value (w : Module.Dual F₂ (Fin m → F₂)) : Walk.eigenvalue (unif _) w = if w = 0 then 1 else 0 := by
    have := Walk.orthonormal w 0
    split_ifs at this ⊢ <;> simpa [Walk.eigenvalue] using this
  rw [Walk.card_eigenvalues _ (· ≠ 0)]
  simp [value, filter_eq']

/-! ## Central extensions -/

/-- The group `G` itself meets the hypotheses of Proposition 6.2. -/
theorem nonempty_symmetricExtension (F : Type) [Field F] (ν : ℕ) : Nonempty (SymmetricExtension F ν (G F ν)) :=
  ⟨{ proj := .id _
     lift := u
     proj_lift _ _ := rfl
     lift_add := u_add
     generates := eq_top_iff.2 fun g _ => by
       induction g using G.induction with
       | one => exact one_mem _
       | step g i x ih => exact mul_mem (ih trivial) (Subgroup.subset_closure ⟨i, x, rfl⟩)
     central z hz g := (show z = 1 from hz) ▸ .one_left g
     smul_lift := smul_u
     smul_kernel τ z hz := (show z = 1 from hz) ▸ smul_one τ }⟩

end TestableCodes
