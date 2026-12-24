import GroupDiameter.AffineGroup
import GroupDiameter.Collisions
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Bernoulli

/-! # Tests of the definitions

The hypotheses of the theorems can be met, and their conclusions can fail. Example 1.5 is a further test: it computes
`a_t` for a group that is neither trivial nor everything, and gives walks that never become uniform up to sign. -/

open Equiv Filter Finset MulAction Real

namespace GroupDiameter

variable {n t : ℕ}

open scoped Pointwise in
/-- Short words do not suffice: an `n`-cycle and a transposition have fewer than `2 ^ (d + 1)` products of length at
most `d`. -/
theorem exists_not_isProductOfAtMost (hn : 2 ≤ n) {d : ℕ} (hd : 2 ^ (d + 1) ≤ n.factorial) :
    ∃ S : Set (Perm (Fin n)), Subgroup.closure S = ⊤ ∧ ∃ g, ¬IsProductOfAtMost d S g := by
  let x : Fin n := ⟨0, by omega⟩
  let S : Finset (Perm (Fin n)) := {finRotate n, Equiv.swap x (finRotate n x)}
  refine ⟨S, ?_, ?_⟩
  · simpa [S] using Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le hn) (support_finRotate_of_le hn) x
  by_contra! all
  have cover : univ ⊆ (range (d + 1)).biUnion (S ^ ·) := fun g _ => by
    obtain ⟨k, hk, hg⟩ := all g
    exact mem_biUnion.2 ⟨k, mem_range_succ_iff.2 (by exact_mod_cast hk), by exact_mod_cast hg⟩
  have count := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun k _ =>
    card_pow_le.trans (Nat.pow_le_pow_left card_le_two k)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, Nat.geomSum_eq le_rfl] at count
  have := Nat.two_pow_pos (d + 1)
  omega

/-- The product of measures is the usual convolution. -/
theorem mass_mul (μ₁ μ₂ : Law (Perm (Fin n))) (g : Perm (Fin n)) :
    (μ₁ * μ₂).mass g = ∑ h, μ₁.mass h * μ₂.mass (h⁻¹ * g) := by
  rw [← Law.ex_eq_sum_mass]
  exact μ₁.ex_congr fun h => μ₂.pr_congr (E := (h * · = g)) fun _ => eq_inv_mul_iff_mul_eq.symm

/-- The threshold is passed, below `n / 3`, for `n = 10⁹` and `t = 10⁸`. -/
theorem pastThreshold_example : PastThreshold (10 ^ 9) (10 ^ 8) := ⟨by norm_num, by norm_num, by push_cast; numerical⟩

/-- And so it is for every large `n`. -/
theorem exists_pastThreshold : ∀ᶠ n : ℕ in atTop, ∃ t, PastThreshold n t ∧ 3 * t ≤ n := by
  have large : ∀ᶠ n : ℕ in atTop, 10 ^ 6 * (log n ^ 2 / log (log n)) ≤ (n / 3 : ℕ) := by growth
  filter_upwards [large, threshold_order] with n large order
  exact ⟨n / 3, (order _ (by omega)).2 large, by omega⟩

/-- A uniform even permutation mixes `n - 2` points. -/
theorem mixes_alternatingGroup (ht : t + 2 ≤ n) : Mixes (unifSubgroup (alternatingGroup (Fin n))) t :=
  mixes_of_transitive (by omega) (transitive_of_alternatingGroup_le le_rfl ht)

/-- For a fixed permutation, `a_t` is the number of all tuples. -/
theorem collisions_pure (g : Perm (Fin n)) : collisions t (.pure g) = n.descFactorial t := by
  simp [collisions, Law.pr_pure]

/-- So a fixed permutation does not mix even one point. -/
theorem not_mixes_pure (hn : 3 ≤ n) (ht : 1 ≤ t) (g : Perm (Fin n)) : ¬Mixes (.pure g) t := fun h => by
  have := (h.mono ht).collisions_le
  rw [collisions_pure, Nat.descFactorial_one] at this
  exact absurd (by exact_mod_cast this : n ≤ 2) (by omega)

/-- The measure that gives the identity with probability `ε` and a uniform permutation otherwise. -/
noncomputable def restOrShuffle (n : ℕ) (ε : ℝ) : Law (Perm (Fin n)) :=
  (coin ε).bind fun b => if b then .pure 1 else unifSubgroup ⊤

theorem collisions_restOrShuffle (ht : t ≤ n) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    collisions t (restOrShuffle n ε) = 1 + ε ^ 2 * (n.descFactorial t - 1) := by
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb ht⟩
  have card : (Fintype.card (Tuple n t) : ℝ) = n.descFactorial t := by simp
  have pos : (0 : ℝ) < n.descFactorial t := card ▸ Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨least, uniform, -⟩ := collisions_measure_uniformity n t (unifSubgroup ⊤)
  have transitive : IsMultiplyPretransitive (⊤ : Subgroup (Perm (Fin n))) (Fin n) t := ⟨fun x y =>
    (Perm.exists_extending_pair x y x.injective y.injective).elim fun g hg => ⟨⟨g, trivial⟩, Function.Embedding.ext hg⟩⟩
  replace uniform := uniform.1 (le_antisymm (collisions_le_one_of_transitive transitive) least)
  have entry (x y : Tuple n t) : ((restOrShuffle n ε).pr fun g => g • x = y) ^ 2 =
      (if x = y then ε ^ 2 + 2 * ε * (1 - ε) / n.descFactorial t else 0) + ((1 - ε) / n.descFactorial t) ^ 2 := by
    have : ((unifSubgroup ⊤).pr fun g : Perm (Fin n) => g • x = y) = 1 / n.descFactorial t := by
      rw [← Law.mass_map, uniform, mass_unif, card]
    rw [restOrShuffle, Law.pr_bind, ex_coin h0 h1]
    simp only [ite_true, Bool.false_eq_true, ite_false, this, Law.pr_pure, one_smul]
    split_ifs <;> ring
  simp only [collisions, entry, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul,
    card]
  field_simp
  ring

/-- A measure can mix `t` points and no more, so the points that Theorem 1.3 gains do come from the doubling. -/
theorem exists_mixes_not_mixes_succ (ht : t + 3 ≤ n) : ∃ μ : Law (Perm (Fin n)), Mixes μ t ∧ ¬Mixes μ (t + 1) := by
  have one_le : (1 : ℝ) ≤ n.descFactorial t := Nat.one_le_cast.2 (Nat.descFactorial_pos.2 (by omega))
  have root : (√(n.descFactorial t)⁻¹ : ℝ) ^ 2 = (n.descFactorial t : ℝ)⁻¹ := sq_sqrt (by positivity)
  have small : (√(n.descFactorial t)⁻¹ : ℝ) ≤ 1 := sqrt_le_one.2 (inv_le_one_of_one_le₀ one_le)
  have inv_pos : (0 : ℝ) < (n.descFactorial t : ℝ)⁻¹ := by positivity
  have cancel := inv_mul_cancel₀ (zero_lt_one.trans_le one_le).ne'
  refine ⟨restOrShuffle n √(n.descFactorial t)⁻¹, ⟨by omega, ?_⟩, fun h => ?_⟩
  · rw [collisions_restOrShuffle (by omega) (sqrt_nonneg _) small, root]
    linarith
  · have more := h.collisions_le
    have room : (3 : ℝ) ≤ (n - t : ℕ) := by exact_mod_cast (by omega : 3 ≤ n - t)
    rw [collisions_restOrShuffle (by omega) (sqrt_nonneg _) small, root, Nat.descFactorial_succ, Nat.cast_mul] at more
    nlinarith [inv_le_one_of_one_le₀ one_le]

/-- The vectors of `F₂^d` can be numbered, as Example 1.5 asks. -/
theorem nonempty_numbering (d : ℕ) : Nonempty (Fin (2 ^ d) ≃ (Fin d → ZMod 2)) := ⟨Fintype.equivOfCardEq (by simp)⟩

/-- The uniform measure is uniform up to sign, with no error. -/
theorem uniformUpToSign_unif (hn : 2 ≤ n) : UniformUpToSign 0 (unif (Perm (Fin n))) := fun g => by
  have odd : sgn (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩) = -1 := by rw [sgn, Perm.sign_swap (by simp)]; simp
  have flip := ex_unif_comp (law_mul_left (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩)) sgn
  simp only [sgn_mul, odd, Law.ex_const_mul] at flip
  simp [(by linarith : (unif (Perm (Fin n))).ex sgn = 0), mass_unif, Fintype.card_perm, n.factorial_ne_zero]

/-- So is a uniform even permutation, whose sign has mean 1. -/
theorem uniformUpToSign_alternatingGroup (hn : 2 ≤ n) :
    UniformUpToSign 0 (unifSubgroup (alternatingGroup (Fin n))) := fun g => by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have mean : (unifSubgroup (alternatingGroup (Fin n))).ex sgn = 1 := by
    rw [unifSubgroup, Law.ex_map]
    exact (Law.ex_congr _ fun h => by simp [sgn, Perm.mem_alternatingGroup.1 h.2]).trans (Law.ex_const _ 1)
  have half : (n.factorial : ℝ) = 2 * Fintype.card (alternatingGroup (Fin n)) := by
    have := two_mul_card_alternatingGroup (α := Fin n)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    exact_mod_cast this.symm
  by_cases even : g ∈ alternatingGroup (Fin n)
  · have : (unifSubgroup (alternatingGroup (Fin n))).mass g = (unif (alternatingGroup (Fin n))).mass ⟨g, even⟩ := by
      rw [unifSubgroup, Law.mass_map]; exact Law.pr_congr _ fun _ => (Subtype.ext_iff (a2 := ⟨g, even⟩)).symm
    rw [this, mass_unif, mean, half, sgn, Perm.mem_alternatingGroup.1 even]
    have : (Fintype.card (alternatingGroup (Fin n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
    norm_num
  · have : (unifSubgroup (alternatingGroup (Fin n))).mass g = 0 := by
      simpa [Law.support] using (mem_support_unifSubgroup _).not.2 even
    rw [this, mean, sgn, (Int.units_eq_one_or _).resolve_left even]
    simp

/-- Without its threshold, the statement of Theorem 1.4 is false, by Example 1.5. -/
theorem not_whole_group_without_threshold : ¬WholeGroupFrom fun n t => 2 ≤ t ∧ t ≤ n := by
  rintro ⟨C, whole⟩
  obtain ⟨d, hd, large⟩ : ∃ d ≥ 4, C < (2 ^ d : ℕ) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
    exact ⟨k + 4, by omega, hk.trans_le (by push_cast; gcongr <;> norm_num)⟩
  obtain ⟨e⟩ := nonempty_numbering d
  obtain ⟨mixes, fails⟩ := threshold_is_needed d hd e
  refine fails ⌈C * (log (2 ^ d : ℕ) / log (4 : ℕ)) ^ (30 * log (2 ^ d : ℕ))⌉₊ _
    ((div_lt_one (by positivity)).2 large) ?_
  rw [← List.prod_replicate _ (unifSubgroup _)]
  exact whole _ 4 _ ⟨by norm_num, (mixes 4 le_rfl).le⟩ (fun _ h => List.eq_of_mem_replicate h ▸ mixes 4 le_rfl)
    (by rw [List.length_replicate]; exact Nat.le_ceil _)

/-- The open problem `LogarithmicThreshold` is not false for some trivial reason: with `log² n` in place of `log n`, the
same statement follows from Theorem 1.4. -/
theorem whole_group_from_log_sq : ∃ C' : ℝ, WholeGroupFrom fun n t => 2 ≤ t ∧ C' * log n ^ 2 ≤ t := by
  obtain ⟨C, whole⟩ := whole_group
  refine ⟨10 ^ 6 / log 2, max C 1, fun n t μs ⟨two_le, large⟩ mixes long => ?_⟩
  have log_t : log 2 ≤ log t := log_le_log two_pos (by exact_mod_cast two_le)
  have pos : 0 < (log n / log t) ^ (30 * log n) := by
    obtain zero | pos := (log_natCast_nonneg n).eq_or_lt'
    · rw [zero, mul_zero, rpow_zero]; exact one_pos
    · exact rpow_pos_of_pos (div_pos pos ((log_pos one_lt_two).trans_le log_t)) _
  -- There is at least one factor, and since it mixes `t` points, `t ≤ n`.
  obtain ⟨μ, hμ⟩ := List.exists_mem_of_length_pos (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) long))
  rw [div_mul_eq_mul_div, div_le_iff₀ (log_pos one_lt_two)] at large
  have past : PastThreshold n t := ⟨two_le, (mixes μ hμ).le, large.trans (by gcongr)⟩
  have := le_max_left C 1
  exact (whole n t μs past mixes (le_trans (by gcongr) long)).mono (by gcongr)

end GroupDiameter
