import LatticeGap.Simulation.Spanning
import LatticeGap.Smoothing.RandomMatrix
/-!
# The ratio of two blocks of samples (Lemmas 9.7 and 11.1)

The event `V₁ + A V₂ = 0` is an average of waves, one for each pair `(Y, AᵀY)`. So the probability of getting the ratio
`A` together with given errors is at most `dualSum f A` times what it would be if they were uniform and independent.
-/
noncomputable section
namespace LatticeGap
open Matrix
open ZMod (stdAddChar)

variable {n k q : ℕ} [Fact q.Prime] {E : Type} {f : (Fin n → ZMod q) → ℝ} {χ : Law E} {μ : Law ((Fin n → ZMod q) × E)}

/-- `k` samples, as a matrix of coefficients and a vector of errors. -/
abbrev Block (k n q : ℕ) (E : Type) := Matrix (Fin k) (Fin n) (ZMod q) × (Fin k → E)

/-- A block of independent samples. -/
def block (μ : Law ((Fin n → ZMod q) × E)) (k : ℕ) : Law (Block k n q E) :=
  (μ.iid (Fin k)).map fun X => (.of fun i => (X i).1, fun i => (X i).2)

/-- The paper's procedure `Rel`: two blocks, and a uniform solution `A` of `V₁ + A V₂ = 0`. -/
def relation (μ : Law ((Fin n → ZMod q) × E)) (k : ℕ) :
    Law (Matrix (Fin k) (Fin k) (ZMod q) × Block k n q E × Block k n q E) :=
  (block μ k).bind fun B₁ => (block μ k).bind fun B₂ =>
    ((unif (Matrix (Fin k) (Fin k) (ZMod q))).cond fun A => B₁.1 + A * B₂.1 = 0).map fun A => (A, B₁, B₂)

/-! ## Waves on matrices -/

/-- The character of matrices with the frequency `Y`. -/
def wave (Y V : Matrix (Fin k) (Fin n) (ZMod q)) : ℂ := ∏ i, stdAddChar (Y i ⬝ᵥ V i)

theorem wave_add_mul (Y V₁ V₂ : Matrix (Fin k) (Fin n) (ZMod q)) (A : Matrix (Fin k) (Fin k) (ZMod q)) :
    wave Y (V₁ + A * V₂) = wave Y V₁ * wave (Aᵀ * Y) V₂ := by
  have eq (Y V : Matrix (Fin k) (Fin n) (ZMod q)) : wave Y V = stdAddChar (Yᵀ * V).trace := by
    rw [wave, ← AddChar.map_sum_eq_prod]
    exact congrArg _ Finset.sum_comm
  rw [eq, eq, eq, Matrix.mul_add, trace_add, AddChar.map_add_eq_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

theorem sum_wave (V : Matrix (Fin k) (Fin n) (ZMod q)) : ∑ Y, wave Y V = if V = 0 then ((q : ℂ) ^ n) ^ k else 0 := by
  have row (i : Fin k) : ∑ y, stdAddChar (y ⬝ᵥ V i) = if V i = 0 then (q : ℂ) ^ n else 0 := by
    simpa [dotProduct_comm] using (ZMod.isPrimitive_stdAddChar q).sum_dotProduct (V i)
  have split : ∑ Y, wave Y V = ∏ i, ∑ y, stdAddChar (y ⬝ᵥ V i) :=
    (Fintype.prod_sum fun i y => stdAddChar (y ⬝ᵥ V i)).symm
  simp only [split, row]
  split_ifs with zero
  · simp [show ∀ i, V i = 0 from congrFun zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 zero
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The bounds for independent samples multiply. -/
theorem IsSpread.product (h : IsSpread μ f χ) (r : Fin k → E) :
    ∃ W : Matrix (Fin k) (Fin n) (ZMod q) → ℝ, (∀ V, (block μ k).mass (V, r) ≤ W V) ∧
      ∀ Y, ‖∑ V, (W V : ℂ) * wave Y V‖ ≤ (χ.iid (Fin k)).mass r * ∏ i, f (Y i) := by
  obtain ⟨W, below, bound⟩ := h
  refine ⟨fun V => ∏ i, W (V i) (r i), fun V => ?_, fun Y => ?_⟩
  · calc _ ≤ (μ.iid (Fin k)).mass fun i => (V i, r i) := (μ.iid (Fin k)).pr_mono fun X h => by cases h; rfl
      _ ≤ _ := (Law.mass_pi _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => μ.mass_nonneg _) fun i _ => below _ _)
  · have split : ∑ V : Matrix (Fin k) (Fin n) (ZMod q), ((∏ i, W (V i) (r i) : ℝ) : ℂ) * wave Y V =
        ∏ i, ∑ v, (W v (r i) : ℂ) * stdAddChar (Y i ⬝ᵥ v) := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib, Complex.ofReal_prod]
      rfl
    rw [split, norm_prod, Law.mass_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => bound _ _

/-- **Lemma 9.7.** The probability that two blocks satisfy a given relation and have given errors. -/
theorem IsSpread.pr_related_le (h : IsSpread μ f χ) (A : Matrix (Fin k) (Fin k) (ZMod q)) (r₁ r₂ : Fin k → E) :
    ((q : ℝ) ^ n) ^ k * (((block μ k).prod (block μ k)).pr fun B =>
      B.1.1 + A * B.2.1 = 0 ∧ B.1.2 = r₁ ∧ B.2.2 = r₂) ≤
        (χ.iid (Fin k)).mass r₁ * (χ.iid (Fin k)).mass r₂ * dualSum f A := by
  obtain ⟨W₁, below₁, bound₁⟩ := h.product r₁
  obtain ⟨W₂, below₂, bound₂⟩ := h.product r₂
  generalize block μ k = ρ at below₁ below₂
  let related := Finset.univ.filter fun V : Matrix (Fin k) (Fin n) (ZMod q) × Matrix (Fin k) (Fin n) (ZMod q) =>
    V.1 + A * V.2 = 0
  have union : ((ρ.prod ρ).pr fun B => B.1.1 + A * B.2.1 = 0 ∧ B.1.2 = r₁ ∧ B.2.2 = r₂) ≤
      ∑ V ∈ related, W₁ V.1 * W₂ V.2 := by
    refine (Law.pr_mono _ ?_).trans (((ρ.prod ρ).pr_exists_mem_le related fun V B => B = ((V.1, r₁), V.2, r₂)).trans
      (Finset.sum_le_sum fun V _ => (ρ.mass_prod ρ _).trans_le ?_))
    · rintro B ⟨hB, rfl, rfl⟩
      exact ⟨(B.1.1, B.2.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩, rfl⟩
    · exact mul_le_mul (below₁ _) (below₂ _) (ρ.mass_nonneg _) ((ρ.mass_nonneg _).trans (below₁ _))
  have expand : ((((q : ℝ) ^ n) ^ k * ∑ V ∈ related, W₁ V.1 * W₂ V.2 : ℝ) : ℂ) =
      ∑ Y, (∑ V, (W₁ V : ℂ) * wave Y V) * ∑ V, (W₂ V : ℂ) * wave (Aᵀ * Y) V := by
    have product (Y) : (∑ V, (W₁ V : ℂ) * wave Y V) * ∑ V, (W₂ V : ℂ) * wave (Aᵀ * Y) V =
        ∑ V : _ × _, (W₁ V.1 : ℂ) * W₂ V.2 * wave Y (V.1 + A * V.2) := by
      simp only [Finset.sum_mul_sum, Fintype.sum_prod_type, wave_add_mul, mul_mul_mul_comm]
    simp only [product]
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← Finset.mul_sum, sum_wave]
    split_ifs <;> simp [mul_comm]
  refine (mul_le_mul_of_nonneg_left union (by positivity)).trans ((le_norm_ofReal _).trans ?_)
  rw [expand, dualSum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun Y _ => ?_
  rw [mul_mul_mul_comm, norm_mul]
  exact mul_le_mul (bound₁ _) (bound₂ _) (norm_nonneg _) ((norm_nonneg _).trans (bound₁ _))

/-! ## Choosing the ratio -/

/-- If `V₂` spans, then the number of solutions does not depend on `V₁` and `V₂`. -/
theorem Spans.pr_solution {V₂ : Matrix (Fin k) (Fin n) (ZMod q)} (h : Spans V₂) (V₁ : Matrix (Fin k) (Fin n) (ZMod q)) :
    ((unif (Matrix (Fin k) (Fin k) (ZMod q))).pr fun A => V₁ + A * V₂ = 0) = 1 / ((q : ℝ) ^ n) ^ k := by
  let times : Matrix (Fin k) (Fin k) (ZMod q) →+ Matrix (Fin k) (Fin n) (ZMod q) :=
    .mk' (· * V₂) fun _ _ => Matrix.add_mul ..
  have onto : Function.Surjective times := fun V => by
    choose a ha using fun i => h (V i)
    exact ⟨.of a, funext ha⟩
  calc _ = (law times).mass (-V₁) := Law.pr_congr (unif _) fun A => add_eq_zero_iff_eq_neg'
    _ = 1 / Nat.card (Fin k → Fin n → ZMod q) := by rw [law_of_surjective times onto, mass_unif']; rfl
    _ = _ := by simp

theorem Spans.pr_solution_pos {V₂ : Matrix (Fin k) (Fin n) (ZMod q)} (h : Spans V₂)
    (V₁ : Matrix (Fin k) (Fin n) (ZMod q)) :
    0 < (unif (Matrix (Fin k) (Fin k) (ZMod q))).pr fun A => V₁ + A * V₂ = 0 := by
  have : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  rw [h.pr_solution]
  positivity

/-- The density of the ratio and the errors. -/
theorem IsSpread.pr_relation_le (h : IsSpread μ f χ) (a : Matrix (Fin k) (Fin k) (ZMod q) × (Fin k → E) × (Fin k → E)) :
    ((relation μ k).pr fun R => Spans R.2.2.1 ∧ (R.1, R.2.1.2, R.2.2.2) = a) ≤
      ((unif _).prod ((χ.iid (Fin k)).prod (χ.iid (Fin k)))).mass a * dualSum f a.1 := by
  classical
  obtain ⟨A, r₁, r₂⟩ := a
  rw [Law.mass_prod, Law.mass_prod, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pr_related_le A r₁ r₂) (Law.mass_nonneg _ _))
  simp only [relation, Law.pr_bind, Law.pr_map, Law.pr_eq (Law.prod _ _), Law.ex_prod, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun B₁ => Law.ex_mono _ fun B₂ => ?_
  by_cases possible : Spans B₂.1 ∧ B₁.2 = r₁ ∧ B₂.2 = r₂
  · simp only [possible, Prod.mk.injEq, and_true, true_and]
    refine (Law.mass_cond (possible.1.pr_solution_pos B₁.1) A).trans_le ?_
    split_ifs <;> simp [possible.1.pr_solution]
  · refine (Law.pr_mono _ (E' := fun _ => False) fun _ h => possible ⟨h.1, by cases h.2; simp⟩).trans ?_
    rw [Law.pr_false]
    exact mul_nonneg (Law.mass_nonneg _ _) (by split_ifs <;> positivity)

variable [Fintype E]

theorem IsSpread.one_le_dualSum (h : IsSpread μ f χ) (A : Matrix (Fin k) (Fin k) (ZMod q)) : 1 ≤ dualSum f A := by
  have nonneg (Y : Matrix (Fin k) (Fin n) (ZMod q)) : 0 ≤ ∏ i, f (Y i) := Finset.prod_nonneg fun _ _ => h.nonneg _
  have zero : 1 ≤ ∏ _i : Fin k, f 0 := by simpa using one_le_pow₀ h.one_le_zero
  refine le_trans ?_ (Finset.single_le_sum (fun Y _ => mul_nonneg (nonneg Y) (nonneg (Aᵀ * Y))) (Finset.mem_univ 0))
  rw [Matrix.mul_zero]
  exact one_le_mul_of_one_le_of_one_le zero zero

/-- What Lemma 11.1 says of `relation`: it hardly ever fails, and the ratio is uniform and independent of the errors. -/
structure HasUniformRatio (μ : Law ((Fin n → ZMod q) × E)) (k : ℕ) (χ : Law E) (δ : ℝ) : Prop where
  spans : ((relation μ k).pr fun R => ¬ Spans R.2.2.1) ≤ δ
  uniform : Close δ ((relation μ k).map fun R => (R.1, R.2.1.2, R.2.2.2))
    ((unif _).prod ((χ.iid (Fin k)).prod (χ.iid (Fin k))))

theorem IsSpread.hasUniformRatio (h : IsSpread μ f χ) (hk : k ≠ 0) (enough : n ≤ k) {δ : ℝ} (hδ : δ ≤ 1)
    (small : k * (2 / √q) + (rankSum k f - 1) ≤ δ) : HasUniformRatio μ k χ δ := by
  have mean := ex_dualSum_le (k := k) h.nonneg
  have one_le : 1 ≤ rankSum k f := (Law.const_le_ex _ fun A => h.one_le_dualSum A).trans mean
  have nonneg : 0 ≤ k * (2 / √q) := by positivity
  have fails : ((relation μ k).pr fun R => ¬ Spans R.2.2.1) ≤ k * (2 / √q) := by
    have marginal : ((relation μ k).map fun R => R.2.2) = block μ k := by simp [relation]
    have rare : ((block μ k).pr fun B => ¬ Spans B.1) ≤ k * (2 / √q) := by
      rw [block, Law.pr_map]
      exact h.pr_not_spans_le hk enough (by linarith only [small, hδ, nonneg])
    rwa [← marginal, Law.pr_map] at rare
  have close := close_of_density_le (relation μ k) (fun R => (R.1, R.2.1.2, R.2.2.2)) (fun R => Spans R.2.2.1)
    (F := fun a => dualSum f a.1) (fun a => h.one_le_dualSum a.1) fun a => h.pr_relation_le a
  refine ⟨fails.trans (by linarith only [small, one_le]), close.mono (le_trans (add_le_add fails ?_) small)⟩
  simpa only [Law.ex_prod, Law.ex_const, sub_le_sub_iff_right] using mean

omit [Fintype E] in
/-- The form in which Lemma 11.1 is used: whatever is computed from a successful relation, and depends only on the ratio
and the errors, might as well be computed from a uniform matrix and fresh errors. -/
theorem HasUniformRatio.close {δ δ' : ℝ} (h : HasUniformRatio μ k χ δ) {X : Type}
    {real : Matrix (Fin k) (Fin k) (ZMod q) → Block k n q E → Block k n q E → Law X}
    {ideal : Matrix (Fin k) (Fin k) (ZMod q) → (Fin k → E) → (Fin k → E) → Law X} (nonneg : 0 ≤ δ')
    (agree : ∀ A B₁ B₂, Spans B₂.1 → B₁.1 + A * B₂.1 = 0 → Close δ' (real A B₁ B₂) (ideal A B₁.2 B₂.2)) :
    Close (δ' + 2 * δ)
      ((block μ k).bind fun B₁ => (block μ k).bind fun B₂ =>
        ((unif (Matrix (Fin k) (Fin k) (ZMod q))).cond fun A => B₁.1 + A * B₂.1 = 0).bind fun A => real A B₁ B₂)
      ((unif _).bind fun A => (χ.iid (Fin k)).bind fun r₁ => (χ.iid (Fin k)).bind fun r₂ => ideal A r₁ r₂) := by
  have solves : ((relation μ k).pr fun R => ¬ (Spans R.2.2.1 ∧ R.2.1.1 + R.1 * R.2.2.1 = 0)) ≤ δ := by
    refine (Law.pr_mono_support _ fun R hR fails spans => fails ⟨spans, ?_⟩).trans h.spans
    simp only [relation, Law.mem_support_bind, Law.mem_support_map] at hR
    obtain ⟨B₁, -, B₂, -, A, hA, rfl⟩ := hR
    exact ((Law.mem_support_cond (Spans.pr_solution_pos spans B₁.1)).1 hA).2
  have first := Close.bind_of_bad (relation μ k) (f := fun R => real R.1 R.2.1 R.2.2)
    (g := fun R => ideal R.1 R.2.1.2 R.2.2.2) (bad := fun R => ¬ (Spans R.2.2.1 ∧ R.2.1.1 + R.1 * R.2.2.1 = 0)) nonneg
    fun R good => agree _ _ _ (not_not.1 good).1 (not_not.1 good).2
  exact (first.trans (h.uniform.bind_left fun a => ideal a.1 a.2.1 a.2.2)).mono (by linarith)

end LatticeGap
