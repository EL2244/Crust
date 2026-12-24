import PlantedClique.TensorPca.OneRun.RealRun

/-!
# The weight is nearly a polynomial (Lemma 14.12)

Fix Bob's signal `ψ`. The weight `W` that turns null cores into real ones is `exp (r x - r² v / 2)`. Here `r` is Alice's
strength, `v` is the sum of the squared overlaps `g = √M ⟨φ, ψ⟩`, and given the overlaps `x` is a Gaussian of variance
`v`. The overlaps are of order 1 and `r` is tiny, so on average the power series of `W` in `r` converges fast.

The paper sets aside the rare event that some overlap exceeds `n`. We use the moments of the overlaps instead, and need
only the first claim of Lemma 14.12.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {k m n : ℕ} (H : Network k)

/-! ## The overlaps are of order 1 -/

/-- The overlaps `g = σ √M ⟨φ, ψ⟩` of the two signals, if Alice gives her nodes the signs `σ`. -/
def overlaps (σ : Fin k → Bool) (φ ψ : Tensors k n) (u : Fin k) : ℝ := sgn (σ u) * (sqrtM k n * φ u ⬝ᵥ ψ u)

@[fun_prop] theorem measurable_overlaps (σ : Fin k → Bool) {φ : Ω → Tensors k n} (hφ : Measurable φ) (ψ : Tensors k n) :
    Measurable fun ω => overlaps σ (φ ω) ψ := by
  unfold overlaps; fun_prop

/-- The overlap `√m ⟨y, v⟩` of two edge vectors has bounded moments. -/
private theorem edge_moment (q : ℕ) : ∃ c : ℕ, ∀ {m : ℕ} [NeZero m] {y : Fin m → ℝ}, l2Norm y = 1 →
    (sphere (Fin m)).MeanLE (fun v => (m * (y ⬝ᵥ v) ^ 2) ^ q) c := by
  refine ⟨(2 * q) ^ q, fun {m} _ y unit => ?_⟩
  simp only [mul_pow (m : ℝ), ← pow_mul]
  refine ((meanLE_sphere_dotProduct_pow unit q).const_mul (by positivity)).mono ?_
  rw [Fintype.card_fin, ← mul_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne m))]
  simp

/-- The overlap of two tensors is a product of three overlaps of edge vectors, and we bound each by the largest. -/
private theorem overlaps_pow_le [NeZero k] (x y : H.Edge → Fin m → ℝ) (q : ℕ) :
    (∑ u, (threshold m ^ 2 * nodeTensor H x u ⬝ᵥ nodeTensor H y u) ^ 2) ^ q
      ≤ k ^ q * ∑ e, (m * (y e ⬝ᵥ x e) ^ 2) ^ (3 * q) := by
  obtain ⟨e, -, largest⟩ := exists_max_image univ (fun e => m * (y e ⬝ᵥ x e) ^ 2) ⟨.inl 0, mem_univ _⟩
  have node (u) : (threshold m ^ 2 * nodeTensor H x u ⬝ᵥ nodeTensor H y u) ^ 2 ≤ (m * (y e ⬝ᵥ x e) ^ 2) ^ 3 := by
    rw [mul_pow, threshold_sq_eq, pow_right_comm, Real.sq_sqrt m.cast_nonneg]
    simpa [mul_pow, ← pow_mul, nodeTensor_dotProduct, prod_mul_distrib, prod_pow, dotProduct_comm] using
      Finset.prod_le_prod₀ (s := univ) (fun _ _ => by positivity) fun l _ => largest (H.edge u l) (mem_univ _)
  calc _ ≤ (∑ _u : Fin k, (m * (y e ⬝ᵥ x e) ^ 2) ^ 3) ^ q := by grw [node]
    _ = k ^ q * (m * (y e ⬝ᵥ x e) ^ 2) ^ (3 * q) := by
        rw [Fin.sum_const, nsmul_eq_mul, mul_pow, ← pow_mul]
    _ ≤ _ := by
        gcongr
        exact single_le_sum (f := fun e => (m * (y e ⬝ᵥ x e) ^ 2) ^ (3 * q)) (fun _ _ => by positivity) (mem_univ e)

/-- So the overlaps of a random signal with a fixed one have bounded moments. -/
theorem overlap_moment (k q : ℕ) [NeZero k] : ∃ c : ℕ, ∀ {n : ℕ} [NeZero n] {H : Network k} {b} {ψ : Tensors k n},
    IsSignal H b ψ → ∀ σ, (signal H _).MeanLE (fun φ => l2Norm (overlaps σ φ ψ) ^ q) c := by
  obtain ⟨c, edge⟩ := edge_moment (3 * q)
  refine ⟨k ^ q * (2 * k * c) + 1, ?_⟩
  rintro n _ H b ψ ⟨σ', y, unit, -, tensors⟩ σ
  have edges : ((sphere _).iid H.Edge).MeanLE (fun x => ∑ e, (side k n * (y e ⬝ᵥ x e) ^ 2) ^ (3 * q)) (2 * k * c) := by
    refine (Random.MeanLE.sum univ fun e _ => (edge (unit e)).pi_apply (ν := fun _ => sphere _) e).mono ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right c (by have := H.card_edge; omega)
  -- The edges bound the even moment `2 q`, and that bounds the moment `q`.
  have square : (signal H _).MeanLE (fun φ => (l2Norm (overlaps σ φ ψ) ^ q) ^ 2) (k ^ q * (2 * k * c)) := by
    refine .map ((edges.const_mul (by positivity)).of_le (ae_of_all _ fun x => ?_))
    rw [abs_sq, pow_right_comm, l2Norm_sq_real]
    simpa only [overlaps, tensors, sqrtM, dotProduct_smul, smul_eq_mul, mul_pow, sgn_sq, one_mul] using
      overlaps_pow_le H x y q
  exact .of_sq (square.mono (mod_cast (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _))) (by positivity)

/-! ## The weight -/

/-- A null run, reduced to its cores and the signal that Alice has drawn and not sent. -/
def nullRun (n : ℕ) : Random (Cores k n × Tensors k n) := (cores k n).prod (signal H _)

theorem ae_nullRun [NeZero n] :
    ∀ᵐ p ∂(nullRun H n).toMeasure, (∀ u, (p.1 u).Regular) ∧ ∀ u, l2Norm (p.2 u) = 1 :=
  Random.ae_prod ae_cores (ae_signal H)

section

variable (ψ : Tensors k n) (r : ℝ) (σ : Fin k → Bool) (p : Cores k n × Tensors k n)

/-- The number `x = ∑ g ⟨c, ξ⟩`. It measures how much the cores of the null run `p` look as if Alice had sent her
signal. -/
def evidence : ℝ := overlaps σ p.2 ψ ⬝ᵥ readings p.1

/-- The number `v = ∑ g²`. It is the variance of the evidence, given the two signals. -/
def energy : ℝ := overlaps σ p.2 ψ ⬝ᵥ overlaps σ p.2 ψ

/-- The weight `W` of the null run `p`, if Alice has the strength `r` and the signs `σ`. -/
abbrev runWeight : ℝ := shiftDensity r (evidence ψ σ p) (energy ψ σ p)

/-- The terms of the weight whose degree in `r` is below the cutoff of Alice's filter. -/
abbrev truncatedWeight : ℝ := truncatedDensity (cutoff k) r (evidence ψ σ p) (energy ψ σ p)

/-- The coefficient of `r ^ i` in the weight is at most the `i`-th power of this number. -/
def weightGrowth : ℝ := |evidence ψ σ p| + √(energy ψ σ p)

@[fun_prop] theorem measurable_evidence : Measurable (evidence ψ σ) := by unfold evidence; fun_prop
@[fun_prop] theorem measurable_energy : Measurable (energy ψ σ) := by unfold energy; fun_prop

/-- The evidence is linear in Alice's signs. -/
theorem evidence_eq : evidence ψ σ p = ∑ u, sgn (σ u) * (sqrtM k n * p.2 u ⬝ᵥ ψ u * readings p.1 u) := by
  rw [evidence, dotProduct]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The energy does not depend on them. -/
theorem energy_eq : energy ψ σ p = ∑ u, (sqrtM k n * p.2 u ⬝ᵥ ψ u) ^ 2 := by
  rw [energy, dotProduct]
  exact sum_congr rfl fun _ _ => by rw [← sq, overlaps, mul_pow, sgn_sq, one_mul]

theorem weightGrowth_nonneg : 0 ≤ weightGrowth ψ σ p := by unfold weightGrowth; positivity

theorem abs_hermite_le_weightGrowth (i : ℕ) :
    |hermite i (evidence ψ σ p) (energy ψ σ p)| ≤ weightGrowth ψ σ p ^ i := by
  have nonneg : 0 ≤ energy ψ σ p := energy_eq ψ σ p ▸ sum_nonneg fun _ _ => sq_nonneg _
  refine abs_hermite_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ?_ i
  calc |energy ψ σ p| = √(energy ψ σ p) ^ 2 := by rw [abs_of_nonneg nonneg, Real.sq_sqrt nonneg]
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) 2

end

/-! ## Its size on average -/

variable {H}

/-- Given the overlaps `g`, the evidence is `⟨g, N⟩` for a standard Gaussian vector `N`. So a function of the evidence
and the energy can be bounded for each `g` first, and the bound averaged over Alice's signal. -/
theorem meanLE_of_overlaps [NeZero n] {ψ : Tensors k n} {σ : Fin k → Bool} (Φ : ℝ → ℝ → ℝ) {bound : (Fin k → ℝ) → ℝ}
    {B : ℝ} (each : ∀ g, (gaussian _).MeanLE (fun N => Φ (g ⬝ᵥ N) (g ⬝ᵥ g)) (bound g))
    (average : (signal H _).MeanLE (fun φ => bound (overlaps σ φ ψ)) B)
    (hΦ : Measurable fun p => Φ (evidence ψ σ p) (energy ψ σ p) := by fun_prop) :
    (nullRun H n).MeanLE (fun p => Φ (evidence ψ σ p) (energy ψ σ p)) B := by
  refine average.prod_symm (ae_of_all _ fun φ => ?_) hΦ
  have given := each (overlaps σ φ ψ)
  rw [← show (cores k n).map readings = gaussian _ from core_map_readings] at given
  exact (Random.MeanLE.map_iff (by fun_prop) given.measurable).1 given

/-- The weight is a likelihood ratio, so its mean is at most 1. -/
theorem meanLE_runWeight [NeZero n] (ψ : Tensors k n) (r : ℝ) (σ : Fin k → Bool) :
    (nullRun H n).MeanLE (runWeight ψ r σ) 1 := by
  refine meanLE_of_overlaps (shiftDensity r) (bound := fun _ => 1) (fun g => ?_) (.const zero_le_one)
  exact .of_nonneg (integrable_shiftDensity _ _ g) (fun _ => (Real.exp_pos _).le)
    (by simpa using (ex_gaussian_shift r g (measurable_const (a := 1))).ge)

/-- The growth of its coefficients has bounded moments. -/
theorem weightGrowth_moment (k q : ℕ) [NeZero k] : ∃ c : ℕ, ∀ {n : ℕ} [NeZero n] {H : Network k} {b} {ψ : Tensors k n},
    IsSignal H b ψ → ∀ σ, (nullRun H n).MeanLE (fun p => weightGrowth ψ σ p ^ q) c := by
  obtain ⟨c, moment⟩ := overlap_moment k q
  obtain ⟨c', normal⟩ := exists_nat_ge (∫ z, (|z| + 1) ^ q ∂stdNormal)
  have given (g : Fin k → ℝ) : (gaussian _).MeanLE (fun N => (|g ⬝ᵥ N| + √(g ⬝ᵥ g)) ^ q) (c' * l2Norm g ^ q) := by
    simp only [dotProduct_self_eq_l2Norm_sq, Real.sqrt_sq (l2Norm_nonneg g)]
    exact .of_nonneg (by integrable_by_growth) (fun _ => by positivity)
      ((ex_gaussian_abs_add_pow g q).trans_le (by gcongr))
  exact ⟨c' * c, fun bob σ =>
    (meanLE_of_overlaps (fun x v => (|x| + √v) ^ q) given ((moment bob σ).const_mul c'.cast_nonneg)).mono (by simp)⟩

/-- **The first claim of Lemma 14.12,** with the degree `k + D` in place of `D`. On average, the weight is within `m⁻⁵`
of its truncation. -/
theorem weight_truncation (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, ∀ {H : Network k} {b} {ψ : Tensors k n},
    IsSignal H b ψ → ∀ r, Weak n r → ∀ σ,
      (nullRun H n).MeanLE (fun p => runWeight ψ r σ p - truncatedWeight ψ r σ p) (1 / (side k n : ℝ) ^ 5) := by
  obtain ⟨c, moment⟩ := overlap_moment k (cutoff k)
  obtain ⟨c', truncation⟩ := ex_abs_density_sub_le (cutoff k)
  filter_upwards [beyond_cutoff_le k (c' * c), eventually_neZero] with n small _ H b ψ bob r weak σ
  have nonneg := weak.nonneg
  -- Given the overlaps, the error is of the order of the first term that is left out.
  have given (g : Fin k → ℝ) : (gaussian _).MeanLE
      (fun N => shiftDensity r (g ⬝ᵥ N) (g ⬝ᵥ g) - truncatedDensity (cutoff k) r (g ⬝ᵥ N) (g ⬝ᵥ g))
      (c' * r ^ cutoff k * l2Norm g ^ cutoff k) :=
    ⟨by fun_prop, (integrable_shiftDensity _ _ g).sub (integrable_truncatedDensity _ _ _ g),
      (truncation _ g r nonneg).trans_eq (by ring)⟩
  refine (meanLE_of_overlaps (fun x v => shiftDensity r x v - truncatedDensity (cutoff k) r x v) given
    ((moment bob σ).const_mul (by positivity))).mono (le_trans ?_ small)
  calc c' * r ^ cutoff k * c ≤ c' * (1 / (n : ℝ) ^ cutoff k) * c := by
        gcongr _ * ?_ * _
        simpa only [one_mul] using weak.pow_le zero_le_one (one_le_pow₀ (one_le_cast n)) (cutoff k)
    _ = _ := by push_cast; ring

end PlantedClique.Pca
