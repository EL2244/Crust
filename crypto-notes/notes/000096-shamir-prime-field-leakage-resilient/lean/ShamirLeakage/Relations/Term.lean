import ShamirLeakage.Relations.Basic

/-!
# The term of a relation (Lemma 11.12)

Adding to `f` a random multiple of the modulus leaves the product of a relation's phases alone, and makes any `0.98 k`
of the other shares independent. So at that many parties, a function can be exchanged for its projection onto the phase.
-/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ} {ψ φ : ZMod p → ZMod p → ℂ}

theorem productMean_congr (h : ∀ z ∈ I, ψ z = φ z) : productMean I k ψ = productMean I k φ :=
  expect_congr rfl fun _ _ => prod_congr rfl fun z hz => by rw [h z hz]

/-- Any `k` shares are independent. -/
theorem productMean_of_card_le (h : #I ≤ k) (ψ : ZMod p → ZMod p → ℂ) :
    productMean I k ψ = ∏ z ∈ I, 𝔼 x ∼ unif (ZMod p), ψ z x := by
  rw [productMean_eq_mean, ← randomMultiple_one, mean_prod_values h (by simp)]

namespace Relation

variable (R : Relation I d k)

/-- Each function projected onto that party's phase, except at the roots of the modulus. -/
def project (ψ : ZMod p → ZMod p → ℂ) (z x : ZMod p) : ℂ :=
  if R.modulus.eval z = 0 then ψ z x else corr (ψ z) (R.poly z) * e ((R.poly z).eval x)

/-- The phases of the relation, with the functions themselves at the roots of the modulus. -/
def phases (ψ : ZMod p → ZMod p → ℂ) (z x : ZMod p) : ℂ := if R.modulus.eval z = 0 then ψ z x else e ((R.poly z).eval x)

theorem term_eq_productMean (ψ : ZMod p → ZMod p → ℂ) : R.term ψ = productMean I k (R.project ψ) := rfl

/-- The term as Definition 11.11 writes it. -/
theorem term_eq (ψ : ZMod p → ZMod p → ℂ) :
    R.term ψ = (∏ z ∈ I, if R.modulus.eval z = 0 then 1 else corr (ψ z) (R.poly z)) * productMean I k (R.phases ψ) := by
  simp only [term, productMean_eq_mean, ← cex_const_mul, ← prod_mul_distrib, phases]
  exact mean_congr fun f _ => prod_congr rfl fun z _ => by split_ifs <;> simp

theorem prod_phases_add (ψ : ZMod p → ZMod p → ℂ) {f w : (ZMod p)[X]} (hf : f ∈ degreeLT (ZMod p) k)
    (dvd : R.modulus ∣ w) (hw : w ∈ degreeLT (ZMod p) (k - k / 100)) :
    ∏ z ∈ I, R.phases ψ z ((f + w).eval z) = ∏ z ∈ I, R.phases ψ z (f.eval z) := by
  have split (z x) : R.phases ψ z x =
      e ((R.poly z).eval x) * if R.modulus.eval z = 0 then e (-(R.poly z).eval x) * ψ z x else 1 := by
    unfold phases
    split_ifs <;> simp [← mul_assoc, e_mul_e_neg]
  simp only [split, prod_mul_distrib, ← map_sum_eq_prod, sum_eval_add_eq R.orthogonal hf dvd hw]
  obtain ⟨g, rfl⟩ := dvd
  exact congrArg _ (prod_congr rfl fun z _ => by split_ifs with root <;> simp [root])

/-- **Lemma 11.12(a).** If all but `0.98 k` functions are their own projections, the term is the whole average. -/
theorem productMean_eq_term {T : Finset (ZMod p)} (few : #T + 2 * (k / 100) ≤ k)
    (pure : ∀ z ∈ I, z ∉ T → ψ z = R.project ψ z) : productMean I k ψ = R.term ψ := by
  set χ := fun z x => if R.modulus.eval z = 0 then 1 else ψ z x * e (-(R.poly z).eval x)
  set b := fun z => if R.modulus.eval z = 0 then 1 else corr (ψ z) (R.poly z)
  set free := fun z => z ∈ T ∧ R.modulus.eval z ≠ 0
  have deg := R.modulus_le
  have factor (z x) : ψ z x = χ z x * R.phases ψ z x := by
    simp only [χ, phases]
    split_ifs <;> simp [mul_assoc, ← map_add_eq_mul]
  have constant (x : ZMod p → ZMod p) : ∏ z ∈ I with ¬free z, χ z (x z) = ∏ z ∈ I with ¬free z, b z :=
    prod_congr rfl fun z hz => by
      obtain ⟨hz, fixed⟩ := mem_filter.1 hz
      simp only [χ, b]
      split_ifs with root
      · rfl
      · rw [congrFun (pure z hz fun mem => fixed ⟨mem, root⟩) (x z), project, ite_eq_right root, mul_assoc, e_mul_e_neg,
          mul_one]
  have independent (f : (ZMod p)[X]) :
      𝔼 w ∼ randomMultiple R.modulus #T, ∏ z ∈ I, χ z ((f + w).eval z) = ∏ z ∈ I, b z := by
    simp only [← prod_filter_mul_prod_filter_not I free, constant, cex_mul_const, eval_add]
    rw [mean_prod_values (card_le_card fun z hz => (mem_filter.1 hz).2.1) (fun z hz => (mem_filter.1 hz).2.2)
      fun z y => χ z (f.eval z + y)]
    refine congrArg (· * _) (prod_congr rfl fun z hz => ?_)
    rw [mean_add_left _ (χ z)]
    simp only [χ, b, ite_eq_right (mem_filter.1 hz).2.2, corr_eq_mean]
  rw [term_eq, productMean_eq_mean, productMean_eq_mean, ← cex_const_mul,
    mean_random_shift (μ := randomMultiple R.modulus #T) fun w hw => mem_degreeLT_of_mem_randomMultiple hw (by omega)]
  refine mean_congr fun f hf => ?_
  rw [← independent f, ← cex_mul_const]
  refine mean_congr fun w hw => ?_
  rw [← R.prod_phases_add ψ (mem_support_randomPoly.1 hf) (dvd_of_mem_randomMultiple hw)
    (mem_degreeLT_of_mem_randomMultiple hw (by omega)), ← prod_mul_distrib]
  exact prod_congr rfl fun z _ => factor _ _

theorem corr_project (ψ : ZMod p → ZMod p → ℂ) (z : ZMod p) :
    corr (R.project ψ z) (R.poly z) = corr (ψ z) (R.poly z) := by
  unfold project
  split_ifs
  · rfl
  · rw [corr_eq_mean]
    simp [mul_assoc, e_mul_e_neg]

/-- The term can be computed with the functions left unprojected on any small set. -/
theorem term_eq_unprojected (ψ : ZMod p → ZMod p → ℂ) {T : Finset (ZMod p)} (few : #T + 2 * (k / 100) ≤ k) :
    R.term ψ = productMean I k fun z => if z ∈ T then ψ z else R.project ψ z := by
  have same : R.project (fun z => if z ∈ T then ψ z else R.project ψ z) = R.project ψ := by
    ext z x
    by_cases mem : z ∈ T
    · simp only [project, ite_eq_left mem]
    · rw [project, ite_eq_right mem, corr_project, project]
      split_ifs <;> rfl
  rw [R.productMean_eq_term few fun z _ hz => by rw [same, ite_eq_right hz], term_eq_productMean, term_eq_productMean, same]

/-- **Lemma 11.12(b).** Equivalent relations have the same term. -/
theorem Equivalent.term_eq {R R' : Relation I d k} (h : R.Equivalent R') (ψ : ZMod p → ZMod p → ℂ) :
    R.term ψ = R'.term ψ := by
  have few : #{z ∈ I | R.modulus.eval z = 0 ∨ R'.modulus.eval z = 0} + 2 * (k / 100) ≤ k :=
    (Nat.add_le_add_right (card_le_of_roots R.modulus_ne_zero R'.modulus_ne_zero R.modulus_le R'.modulus_le
      (by tauto)) _).trans (by omega)
  rw [R.term_eq_unprojected ψ few, R'.term_eq_unprojected ψ few]
  refine productMean_congr fun z hz => ?_
  split_ifs with root
  · rfl
  · simp only [mem_filter, hz, true_and, not_or] at root
    ext x
    simp only [project, root, equivalent_iff.1 h z hz root.1 root.2]

/-- **Lemma 11.12(c).** The term of the trivial relation is the main term, the average for independent shares. -/
theorem term_trivial (ψ : ZMod p → ZMod p → ℂ) : (trivial I d k).term ψ = ∏ z ∈ I, 𝔼 x ∼ unif (ZMod p), ψ z x := by
  simp [term, productMean_eq_mean, corr_eq_mean]

/-- **Lemma 11.12(d).** A term is at most the product of the correlations. -/
theorem norm_term_le (ψ : ZMod p → ZMod p → ℂ) : ‖R.term ψ‖ ≤
    ∏ z ∈ I, if R.modulus.eval z = 0 then (unif (ZMod p)).ex fun x => ‖ψ z x‖ else ‖corr (ψ z) (R.poly z)‖ := by
  have roots : ‖productMean I k (R.phases ψ)‖ ≤ ∏ z ∈ I with R.modulus.eval z = 0, (unif (ZMod p)).ex (‖ψ z ·‖) := by
    have := productMean_of_card_le (R.card_roots_le.trans (Nat.div_le_self k 100)) fun z x => (‖ψ z x‖ : ℂ)
    simp only [productMean_eq_mean, cex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_inj] at this
    rw [productMean_eq_mean]
    refine (norm_cex_le _ _).trans_eq ((Law.ex_congr _ fun f => ?_).trans this)
    simp only [norm_prod, prod_filter, phases, apply_ite norm, AddChar.norm_apply]
  rw [term_eq, norm_mul]
  refine (mul_le_mul_of_nonneg_left roots (norm_nonneg _)).trans_eq ?_
  rw [norm_prod, prod_filter, ← prod_mul_distrib]
  exact prod_congr rfl fun z _ => by split_ifs <;> simp

variable (hψ : ∀ z x, ‖ψ z x‖ ≤ 1)
include hψ

/-- Each party whose function does not correlate with its phase makes the term smaller. -/
theorem norm_term_le_pow (η : ℝ) :
    ‖R.term ψ‖ ≤ η ^ #{z ∈ I | R.modulus.eval z ≠ 0 ∧ ‖corr (ψ z) (R.poly z)‖ < η} := by
  refine (R.norm_term_le ψ).trans (prod_le_pow_of_small (fun z => ?_) (fun z => ?_) (filter_subset _ _) fun z hz => ?_)
  · split_ifs
    exacts [Law.ex_nonneg _ _ fun _ => norm_nonneg _, norm_nonneg _]
  · split_ifs
    exacts [Law.ex_le_const _ (hψ z), norm_corr_le (hψ z) _]
  · rw [ite_eq_right (mem_filter.1 hz).2.1]
    exact (mem_filter.1 hz).2.2.le

theorem norm_term_le_one : ‖R.term ψ‖ ≤ 1 := by simpa using R.norm_term_le_pow hψ 1

/-- If the term is large, almost all the functions correlate with their phases. -/
theorem card_uncorrelated_le {B : ℕ} (large : (2⁻¹ : ℝ) ^ B ≤ ‖R.term ψ‖) (A : ℕ) :
    A * #{z ∈ I | R.modulus.eval z ≠ 0 ∧ ‖corr (ψ z) (R.poly z)‖ < 2⁻¹ ^ A} ≤ B :=
  half_pow_le_iff.1 (large.trans ((R.norm_term_le_pow hψ _).trans_eq (pow_mul ..).symm))

end Relation

end ShamirLeakage
