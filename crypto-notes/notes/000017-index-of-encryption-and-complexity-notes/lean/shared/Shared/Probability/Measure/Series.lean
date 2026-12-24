import Mathlib

/-! # Real series

Convenient forms of Mathlib's comparison test and of its rules for double sums, and two standard series. -/

noncomputable section

theorem HasSum.congr_value {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ι → M} {a b : M} (h : HasSum f a)
    (e : a = b) : HasSum f b := e ▸ h

variable {ι κ : Type*} {f g : ι → ℝ} {a b : ℝ}

/-! ## Comparison -/

/-- The comparison test, with absolute values in place of norms. -/
theorem Summable.of_abs_le (hg : Summable g) (h : ∀ i, |f i| ≤ g i) : Summable f := hg.of_norm_bounded h

theorem Summable.abs_tsum_le (hg : Summable g) (h : ∀ i, |f i| ≤ g i) : |∑' i, f i| ≤ ∑' i, g i :=
  (hg.of_abs_le h).hasSum.norm_le_of_bounded hg.hasSum h

theorem Summable.mul_of_abs_le (hf : Summable f) (h : ∀ i, |g i| ≤ a) : Summable fun i => f i * g i :=
  (hf.abs.mul_right a).of_abs_le fun i => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

protected theorem Summable.ite (hf : Summable f) (p : ι → Prop) [DecidablePred p] :
    Summable fun i => if p i then f i else 0 :=
  hf.abs.of_abs_le fun i => by split_ifs <;> simp

/-! ## Double sums -/

theorem Summable.hasSum_rows {f : ι × κ → ℝ} (h : Summable f) : HasSum (fun i => ∑' k, f (i, k)) (∑' p, f p) :=
  h.hasSum.prod_fiberwise fun i => (h.prod_factor i).hasSum

theorem summable_prod_of_rows {f : ι × κ → ℝ} (h0 : ∀ p, 0 ≤ f p) (rows : ∀ i, HasSum (fun k => f (i, k)) (g i))
    (hg : Summable g) : Summable f :=
  (summable_prod_of_nonneg h0).2 ⟨fun i => (rows i).summable, hg.congr fun i => (rows i).tsum_eq.symm⟩

/-- The product of two real series. -/
theorem HasSum.mul_real {g : κ → ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-! ## Standard series -/

/-- The geometric series in both directions. -/
theorem hasSum_pow_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : HasSum (fun k : ℤ => r ^ k.natAbs) ((1 + r) / (1 - r)) := by
  have h := hasSum_geometric_of_lt_one h0 h1
  refine (HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => r ^ k.natAbs) h
    ((h.mul_right r).congr_fun fun n => pow_succ r n)).congr_value (by ring)

/-- The exponential series. -/
theorem Real.hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x
