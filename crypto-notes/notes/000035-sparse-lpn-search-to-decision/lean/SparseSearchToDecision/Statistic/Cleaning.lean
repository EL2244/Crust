import SparseSearchToDecision.Statistic.Setting

/-!
# Cleaning the predictor (Lemma 7.4)

A heavy component of a predictor may ignore the key. Cleaning subtracts from the predictor everything that can be
explained by the target and a few samples at a time. It is done by boosting: as long as some bounded function of few
samples is correlated with the predictor, a small multiple of that function is subtracted. Each step lowers the norm, so
the process stops. The edge is unharmed, because without a cover a few samples carry no information about the label of
the target.

The paper subtracts indicators of partial assignments. Here any bounded function of a partial assignment is allowed,
since its table is no larger than the test for small covers.
-/

noncomputable section
namespace SparseSearchToDecision.Statistic
open Complexity Cryptography Finset Function

variable {ι : Type} [Fintype ι] {n m k t b L s : ℕ} [NeZero n]

/-- No bounded function of the target and at most `L` samples has a correlation above `δ` with `H`. -/
def IsClean (model : Positions) (P : Predicate k) (L : ℕ) (δ : ℝ) (H : Tuple n k → (ι → Sample n k) → ℝ) : Prop :=
  ∀ (S : Finset ι) (g : Tuple n k → (ι → Sample n k) → ℝ), #S ≤ L → (∀ a, DependsOn (g a) S) →
    (∀ a z, |g a z| ≤ 1) → (model.mean P fun _ a z => H a z * g a z) ≤ δ

variable {model : Positions} {P : Predicate k} {S : Finset ι} {h g : Tuple n k → (ι → Sample n k) → ℝ} {δ : ℝ}

/-! ## One step -/

/-- A function of the target and at most `L` samples has no edge, once it is set to zero on small covers. -/
theorem edge_eq_zero (immune : CorrelationImmune (t - 1) P) (small : #S ≤ L) (few : ∀ a, DependsOn (g a) S) :
    (model.edge P fun a z => ind (GirthAbove t (L + 1) (withTarget a z)) * g a z) = 0 := by
  rw [Positions.edge, Positions.mean, Law.ex_comm]
  refine (Law.ex_congr _ fun a => ?_).trans (Law.ex_const _ 0)
  let G (z : ι → Sample n k) : ℝ := ind (GirthAbove t (L + 1) (withTarget a z)) * g a z
  have few_labels (z z' : ι → Sample n k) (tuples : ∀ i, (z i).1 = (z' i).1) (same : ∀ i ∈ S, z i = z' i) :
      G z = G z' := by
    have : withTarget a z = withTarget a z' := funext fun | none => rfl | some i => tuples i
    simp only [G, this, few a same]
  have uninformative (z : ι → Sample n k) :
      ((unif (Str n)).ex fun x => excess P (x ∘ a) * likelihood P S z x) * G z = 0 := by
    by_cases girth : GirthAbove t (L + 1) (withTarget a z)
    · rw [ex_excess_mul_likelihood immune (girth.coverFree small), zero_mul]
    · simp only [G, ind_neg girth, zero_mul, mul_zero]
  calc ((unif (Str n)).ex fun x => ((model.sample P x).iid ι).ex fun z => excess P (x ∘ a) * G z)
      = (unif (Str n)).ex fun x => ((model.nullSample P n).iid ι).ex fun z =>
          excess P (x ∘ a) * likelihood P S z x * G z := by
        simp only [mul_assoc, Law.ex_const_mul, ← ex_planted_eq model P _ few_labels]
    _ = 0 := by
        rw [Law.ex_comm]
        simp only [Law.ex_mul_const, uninformative, Law.ex_const]

/-- The predictor `h` minus `δ g`, where `g` is set to zero on small covers. -/
def subtract (t L : ℕ) (δ : ℝ) (h g : Tuple n k → (ι → Sample n k) → ℝ) (a : Tuple n k) (z : ι → Sample n k) : ℝ :=
  h a z - δ * (ind (GirthAbove t (L + 1) (withTarget a z)) * g a z)

theorem edge_subtract (immune : CorrelationImmune (t - 1) P) (small : #S ≤ L) (few : ∀ a, DependsOn (g a) S) :
    model.edge P (subtract t L δ h g) = model.edge P h :=
  calc _ = model.edge P h - δ * model.edge P fun a z => ind (GirthAbove t (L + 1) (withTarget a z)) * g a z := by
        simp only [subtract, Positions.edge, Positions.mean, mul_sub, mul_left_comm _ δ, Law.ex_sub, Law.ex_const_mul]
    _ = model.edge P h := by rw [edge_eq_zero immune small few, mul_zero, sub_zero]

/-- If `g` has a correlation above `δ` with the predictor, then the step lowers the squared norm by more than `δ²`. -/
theorem norm_subtract_lt (hh : IsPredictor model P t b L h) (δ_pos : 0 < δ) (bounded : ∀ a z, |g a z| ≤ 1)
    (correlated : δ < model.mean P fun _ a z => h a z * g a z) :
    (model.mean P fun _ a z => subtract t L δ h g a z ^ 2) < (model.mean P fun _ a z => h a z ^ 2) - δ ^ 2 := by
  have pointwise (a : Tuple n k) (z : ι → Sample n k) :
      subtract t L δ h g a z ^ 2 ≤ h a z ^ 2 - 2 * δ * (h a z * g a z) + δ ^ 2 := by
    by_cases girth : GirthAbove t (L + 1) (withTarget a z)
    · rw [subtract, ind_pos girth]
      linarith [mul_le_of_le_one_right (sq_nonneg δ) ((sq_le_one_iff_abs_le_one _).2 (bounded a z))]
    · rw [subtract, ind_neg girth, hh.vanishes a z girth]
      linarith [sq_nonneg δ]
  calc _ ≤ model.mean P fun _ a z => h a z ^ 2 - 2 * δ * (h a z * g a z) + δ ^ 2 :=
        Law.ex_mono _ fun _ => Law.ex_mono _ fun a => Law.ex_mono _ (pointwise a)
    _ = (model.mean P fun _ a z => h a z ^ 2) - 2 * δ * (model.mean P fun _ a z => h a z * g a z) + δ ^ 2 := by
        simp only [Positions.mean, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
    _ < _ := by linarith [mul_lt_mul_of_pos_left correlated δ_pos]

/-- A predictor that is not clean can be replaced by one of smaller norm, which is hardly more difficult to compute. -/
theorem exists_cleaner (immune : CorrelationImmune (t - 1) P) (count : Fintype.card ι + 1 = m) (δ_pos : 0 < δ) {R : ℝ}
    (R_pos : 0 < R) (hh : IsPredictor model P t b L h) (computed : ∀ a, ComputedInMean (h a) R (s + overhead n m k L))
    (dirty : ¬IsClean model P L δ h) :
    ∃ H, IsPredictor model P t b L H ∧ (∀ a, ComputedInMean (H a) (R + δ) (s + overhead n m k L)) ∧
      (model.mean P fun _ a (z : ι → Sample n k) => H a z ^ 2) < (model.mean P fun _ a z => h a z ^ 2) - δ ^ 2 := by
  simp only [IsClean, not_forall, not_le] at dirty
  obtain ⟨S, g, small, few, bounded, correlated⟩ := dirty
  have smaller := norm_subtract_lt hh δ_pos bounded correlated
  have predicts : IsPredictor model P t b L (subtract t L δ h g) :=
    { vanishes := fun a z cover => by simp [subtract, cover, hh.vanishes a z cover]
      norm_le := by linarith [hh.norm_le, sq_nonneg δ]
      edge := by rw [edge_subtract immune small few]; exact hh.edge }
  refine ⟨_, predicts, fun a => ?_, smaller⟩
  have term := computedInMean_few (g := fun z => -g a z) (dependsOn_comp Neg.neg (few a)) small
    (fun z => (abs_neg _).trans_le (bounded a z)) count t s a
  unfold subtract
  simpa only [mul_neg, ← sub_eq_add_neg] using (computed a).add_mul term R_pos δ_pos.le

/-! ## The whole process -/

/-- If the squared norm is at most `steps * δ²`, then the cleaning stops within that many steps. -/
theorem exists_clean_of_norm_le (immune : CorrelationImmune (t - 1) P) (count : Fintype.card ι + 1 = m) (δ_pos : 0 < δ)
    (steps : ℕ) {R : ℝ} (R_pos : 0 < R) (hh : IsPredictor model P t b L h)
    (computed : ∀ a, ComputedInMean (h a) R (s + overhead n m k L))
    (norm_le : (model.mean P fun _ a z => h a z ^ 2) ≤ steps * δ ^ 2) :
    ∃ H : Tuple n k → (ι → Sample n k) → ℝ, IsPredictor model P t b L H ∧ IsClean model P L δ H ∧
      ∀ a, ComputedInMean (H a) (R + steps * δ) (s + overhead n m k L) := by
  induction steps using Nat.strong_induction_on generalizing h R with | _ steps ih
  by_cases clean : IsClean model P L δ h
  · exact ⟨h, hh, clean, fun a => (computed a).mono R_pos (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨H, hH, computed', smaller⟩ := exists_cleaner immune count δ_pos R_pos hh computed clean
  obtain _ | steps := steps
  · have nonneg : 0 ≤ model.mean P fun _ a z => H a z ^ 2 :=
      Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _
    rw [Nat.cast_zero, zero_mul] at norm_le
    linarith [sq_nonneg δ]
  · rw [Nat.cast_succ] at norm_le ⊢
    rw [show R + (steps + 1) * δ = R + δ + steps * δ by ring]
    exact ih steps steps.lt_succ_self (add_pos R_pos δ_pos) hH computed' (by linarith)

/-- **Lemma 7.4.** Every predictor can be cleaned down to correlations of `1 / R`. The price is that a circuit of the
same size computes only `H / (R + 1)` in expectation. -/
theorem exists_clean (immune : CorrelationImmune (t - 1) P) (count : Fintype.card ι + 1 = m)
    (hh : IsPredictor model P t b L h) (computed : ∀ a, ComputedInMean (h a) 1 (s + overhead n m k L)) {R : ℕ}
    (R_pos : 0 < R) :
    ∃ H : Tuple n k → (ι → Sample n k) → ℝ, IsPredictor model P t b L H ∧ IsClean model P L (1 / R) H ∧
      ∀ a, ComputedInMean (H a) (R + 1) (s + overhead n m k L) := by
  have pos : (0 : ℝ) < R := Nat.cast_pos.2 R_pos
  rw [show (R + 1 : ℝ) = 1 + (R ^ 2 : ℕ) * (1 / R) by push_cast; field_simp; ring]
  exact exists_clean_of_norm_le immune count (one_div_pos.2 pos) (R ^ 2) one_pos hh computed
    (hh.norm_le.trans_eq (by push_cast; field_simp))

/-! ## Functions that are bounded only on average

Every partial assignment that can occur has probability at least `n ^ -O(L)`. So a function of few samples that is
bounded on average is bounded by `n ^ O(L)`, and a clean predictor is almost orthogonal to it too. -/

private theorem label_possible (nonconstant : ∃ z z', P z ≠ P z') (y : F2) : 0 < (nullLabel P).mass y := by
  obtain ⟨z, z', different⟩ := nonconstant
  refine Law.mass_pos (by_contra fun impossible => different (meanSign_injective ?_))
  have never (z : Str k) : (1 + bitSign y * meanSign (P z)) / 2 = 0 :=
    (pr_eq_of_meanSign _ y).symm.trans
      (Law.mass_eq_zero fun occurs => impossible (Law.mem_support_bind.2 ⟨z, mem_support_unif z, occurs⟩))
  exact mul_left_cancel₀ (bitSign_ne_zero y) (by linarith [never z, never z'])

private theorem le_mass_nullSample (setting : Setting P n m t L) {z : Sample n k} (allowed : model.Allows z.1) :
    ((n : ℝ) ^ (k + 1))⁻¹ ≤ (model.nullSample P n).mass z := by
  have label : (n : ℝ)⁻¹ ≤ (nullLabel P).mass z.2 :=
    inv_le_of_inv_le₀ (label_possible setting.nonconstant z.2) ((inv_mass_le_rarity P z.2).trans setting.rarity_le)
  rw [Positions.nullSample, Law.mass_prod, pow_succ, mul_inv, ← one_div]
  exact mul_le_mul (model.le_mass_tuple setting.large allowed) label (by positivity) (Law.mass_nonneg _ _)

private theorem prod_mass_mul_le_ex {Z : Type} (μ : Law Z) {f : (ι → Z) → ℝ} (few : DependsOn f S) (z : ι → Z) :
    (∏ i ∈ S, μ.mass (z i)) * |f z| ≤ (μ.iid ι).ex fun z' => |f z'| := by
  have agree : ∏ i ∈ S, μ.mass (z i) = (μ.iid ι).ex fun z' => ind (∀ i ∈ S, z' i = z i) :=
    (Law.pr_pi_forall_mem (fun _ => μ) S fun i y => y = z i).symm
  rw [agree, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun z' => ?_
  by_cases same : ∀ i ∈ S, z' i = z i
  · rw [ind_pos same, one_mul, few same]
  · rw [ind_neg same, zero_mul]
    exact abs_nonneg _

private theorem abs_le_of_light (setting : Setting P n m t L) (small : #S ≤ L) (few : ∀ a, DependsOn (g a) S)
    (light : ((model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => |g a z|) ≤ 1) {a : Tuple n k}
    {z : ι → Sample n k} (target : model.Allows a) (samples : ∀ i, model.Allows (z i).1) :
    |g a z| ≤ ((n : ℝ) ^ (k + 1)) ^ (L + 1) := by
  have one_le : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  set least := ((n : ℝ) ^ (k + 1))⁻¹
  have nonneg : 0 ≤ least := by positivity
  have target_likely : least ≤ (model.tuple n k).mass a :=
    le_trans (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le k.le_succ))
      (model.le_mass_tuple setting.large target)
  have samples_likely : least ^ L ≤ ∏ i ∈ S, (model.nullSample P n).mass (z i) :=
    calc least ^ L ≤ least ^ #S := pow_le_pow_of_le_one nonneg (inv_le_one_of_one_le₀ (one_le_pow₀ one_le)) small
      _ = ∏ _i ∈ S, least := (prod_const _).symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => nonneg) fun i _ => le_mass_nullSample setting (samples i)
  rw [← div_le_one (by positivity), div_eq_inv_mul, ← inv_pow, pow_succ' _ L, mul_assoc]
  calc least * (least ^ L * |g a z|)
      ≤ (model.tuple n k).mass a * ((model.nullSample P n).iid ι).ex fun z => |g a z| :=
        mul_le_mul target_likely
          ((mul_le_mul_of_nonneg_right samples_likely (abs_nonneg _)).trans (prod_mass_mul_le_ex _ (few a) z))
          (mul_nonneg (pow_nonneg nonneg L) (abs_nonneg _)) (Law.mass_nonneg _ _)
    _ ≤ (model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => |g a z| :=
        Law.mass_mul_le_ex _ (fun a => Law.ex_nonneg _ _ fun z => abs_nonneg (g a z)) a
    _ ≤ 1 := light

/-- A clean predictor is almost orthogonal to every function of few samples whose mean absolute value under the null
distribution is at most 1. -/
theorem IsClean.mean_mul_le (clean : IsClean model P L δ h) (setting : Setting P n m t L) (small : #S ≤ L)
    (few : ∀ a, DependsOn (g a) S)
    (light : ((model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => |g a z|) ≤ 1) :
    (model.mean P fun _ a z => h a z * g a z) ≤ ((n : ℝ) ^ (k + 1)) ^ (L + 1) * δ := by
  set B := ((n : ℝ) ^ (k + 1)) ^ (L + 1)
  have B_pos : 0 < B := pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos n)) _) _
  have bounded (y : ℝ) : |ind (|y| ≤ B) * y / B| ≤ 1 := by
    by_cases within : |y| ≤ B
    · rwa [ind_pos within, one_mul, abs_div, abs_of_pos B_pos, div_le_one B_pos]
    · simp [within]
  rw [← div_le_iff₀' B_pos]
  refine le_of_eq_of_le ?_ (clean S (fun a z => ind (|g a z| ≤ B) * g a z / B) small
    (fun a z z' same => by simp only [few a same]) fun a z => bounded (g a z))
  simp only [Positions.mean, ← Law.ex_div_const]
  refine Law.ex_congr _ fun x => Law.ex_congr_support _ fun a target => Law.ex_congr_support _ fun z samples => ?_
  have allowed (i : ι) : model.Allows (z i).1 := by
    rw [← model.mem_support_tuple setting.large, ← model.sample_map_fst P x]
    exact Law.mem_support_map.2 ⟨z i, Law.mem_support_pi.1 samples i, rfl⟩
  rw [ind_pos (abs_le_of_light setting small few light ((model.mem_support_tuple setting.large).1 target) allowed),
    one_mul, mul_div_assoc]

end SparseSearchToDecision.Statistic
