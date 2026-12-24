import MatchingSDP.Formulations.Factorization
import MatchingSDP.MaxCSP.RandomInstances
import MatchingSDP.Pattern
import Shared.LinearAlgebra.GrowthTactic

/-!
# Max-3XOR and Max-3SAT

Corollary 7.2. Take an instance with a low optimum that a pseudo-expectation believes to be satisfiable, and hide each
of its variables in a table of constant size. A good relaxation certifies that the optimum is low wherever in the tables
the variables lie. These certificates factor a pattern matrix, whose psd rank is exponential by Proposition 7.1.
-/

namespace MatchingSDP

open Filter

variable {P : Predicate} {n r : ℕ}

/-- Let `I` be a simple instance on `v` variables whose optimum is at most `s`. The size of a `(c, s)`-approximation on
`v L` or more variables is at least the psd rank of the pattern matrix of `c - I`, less one. -/
theorem Relaxation.Achieves.le_size {R : Relaxation P n r} {c s t : ℝ} (h : R.Achieves (simpleInstances n) c s)
    {v L : ℕ} (fits : v * L ≤ n) {I : Instance v} (simple : I ∈ simpleInstances v) (sound : ∀ z, value P I z ≤ s)
    (hard : PsdRankAtLeast (patternMatrix (fun z => c - value P I z) L) t) : t - 1 ≤ r := by
  let tables : Fin v × Fin L ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb fits)
  -- A column gives a copy of the instance on the bits that it points to, and a row gives an assignment.
  let copy (p : Fin v → Fin L) : Instance n :=
    I.rename ⟨fun u => tables (u, p u), fun _ _ eq => congrArg Prod.fst (tables.injective eq)⟩
  let assignment (x : Fin v → Fin L → Bool) : Fin n → Bool := Function.extend tables x.uncurry default
  refine hard.transpose.needsSize (K := R.feasible) (fun p => .const ℝ _ c - R.objective (copy p))
    (fun x => R.point (assignment x)) (fun p Y hY => ?_) (fun x => R.point_mem _) (fun p x => ?_) r
    ⟨_, .id ℝ _, R.isSpectrahedron, (Set.image_id _).symm⟩
  · exact sub_nonneg.2 (h _ (Instance.rename_mem simple _) (fun x => (value_rename ..).trans_le (sound _)) Y hY)
  · simp only [AffineMap.coe_sub, Pi.sub_apply, R.objective_point, copy, value_rename]
    exact congrArg (c - value P I ·) (funext fun u => (tables.injective.extend_apply x.uncurry _ (u, p u)).symm)

/-- There are instances with a low optimum whose pattern matrices, with tables of constant size, have exponential psd
rank. -/
theorem exists_hard_pattern (hP : ∀ b, xor3 b → P b) {ε : ℝ} (hε : 0 < ε) (gap : P.density + ε ≤ 1 - ε) :
    ∃ L > 0, ∀ᶠ v : ℕ in atTop, ∃ I ∈ simpleInstances v, (∀ z, value P I z ≤ P.density + ε) ∧
      PsdRankAtLeast (patternMatrix (fun z => 1 - ε - value P I z) L) (ε * 2 ^ v) := by
  obtain ⟨a, ha, instances⟩ := grigoriev_schoenebeck hP hε
  refine ⟨16 * (16 ^ a) ^ 4, by positivity, ?_⟩
  filter_upwards [instances, eventually_ge_atTop (2 * a)] with v ⟨I, simple, sound, pE, pseudo, complete⟩ hv
  set f := fun z => 1 - ε - value P I z
  have range (z) : 0 ≤ f z ∧ f z ≤ 1 := by constructor <;> linarith [sound z, value_nonneg P I z]
  have degree : Cube.DegreeLE f (2 * (v / a)) :=
    ((Cube.degreeLE_const _ 3).sub (degreeLE_value P I)).mono (by grind [(Nat.le_div_iff_mul_le ha).2 hv])
  have negative : ε ≤ -pE f := by
    rw [show f = (1 - ε) • 1 - value P I by ext; simp [f], map_sub, map_smul, pseudo.map_one, smul_eq_mul]
    linarith
  refine ⟨I, simple, sound, (patternMatrix_bound v (v / a) f range degree pE (-pE f) pseudo (by linarith)
    (neg_neg _).symm (16 ^ a) _ (one_le_pow₀ (by norm_num)) (by simp)).mono ?_⟩
  calc ε * 2 ^ v = ε * 16 ^ v / 8 ^ v := by rw [mul_div_assoc, ← div_pow]; norm_num
    _ ≤ -pE f * (16 ^ a) ^ (v / a + 1) / 8 ^ v := by
      rw [← pow_mul]
      gcongr
      exacts [by linarith, by norm_num, (Nat.lt_mul_div_succ v ha).le]

/-- **Corollary 7.2**, for every predicate that holds whenever an odd number of its literals do. A relaxation needs size
`2^Ω(n)` to tell nearly satisfiable instances from those on which a random assignment is nearly optimal. -/
theorem maxCSP_bound (hP : ∀ b, xor3 b → P b) {ε : ℝ} (hε : 0 < ε) (gap : P.density + ε ≤ 1 - ε) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (r : ℕ) (R : Relaxation P n r), R.Achieves (simpleInstances n) (1 - ε) (P.density + ε) →
        (2 : ℝ) ^ (c * n) ≤ r := by
  obtain ⟨L, hL, patterns⟩ := exists_hard_pattern hP hε gap
  have large : ∀ᶠ v : ℕ in atTop, (2 : ℝ) ^ ((v + 1) / 2 : ℝ) + 1 ≤ ε * 2 ^ v := by growth
  have tables := Nat.tendsto_div_const_atTop hL.ne'
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [tables.eventually (patterns.and large)] with n ⟨⟨I, simple, sound, hard⟩, large⟩ r R achieves
  have size := achieves.le_size (Nat.div_mul_le_self n L) simple sound hard
  have exponent : 1 / (2 * L) * (n : ℝ) ≤ ((n / L : ℕ) + 1) / 2 := by
    have : (n : ℝ) < L * ((n / L : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hL
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  linarith [Real.rpow_le_rpow_of_exponent_le one_le_two exponent]

/-- **Corollary 7.2** for Max-3XOR. -/
theorem max3Xor_bound : Max3XorBound := fun ε hε small =>
  density_xor3 ▸ maxCSP_bound (fun _ odd => odd) hε (by rw [density_xor3]; linarith)

/-- **Corollary 7.2** for Max-3SAT. -/
theorem max3Sat_bound : Max3SatBound := fun ε hε small =>
  density_or3 ▸ maxCSP_bound (by decide) hε (by rw [density_or3]; linarith)

/-- A relaxation with ratio `α` achieves a `(c, s)`-approximation whenever `s ≤ α c`. -/
theorem Relaxation.HasRatio.achieves {R : Relaxation P n r} {instances : Set (Instance n)} {α c s : ℝ}
    (h : R.HasRatio instances α) (hα : 0 < α) (le : s ≤ α * c) : R.Achieves instances c s := fun I mem sound Y hY =>
  let ⟨x, hx⟩ := h I mem Y hY
  le_of_mul_le_mul_left ((hx.trans (sound x)).trans le) hα

/-- **Corollary 7.2** in terms of the approximation ratio. -/
theorem max3SatRatio_bound : Max3SatRatioBound := by
  intro δ hδ
  obtain ⟨ε, hε, small, below⟩ : ∃ ε > 0, ε ≤ 1 / 16 ∧ ε ≤ δ / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨c, hc, bound⟩ := max3Sat_bound ε hε small
  refine ⟨c, hc, bound.mono fun n bound r R ratio => bound r R (ratio.achieves (by positivity) ?_)⟩
  linarith [mul_le_mul_of_nonneg_left small hδ.le]

end MatchingSDP
