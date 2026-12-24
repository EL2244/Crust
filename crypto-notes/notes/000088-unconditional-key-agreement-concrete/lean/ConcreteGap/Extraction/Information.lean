import ConcreteGap.Extraction.Excess
import ConcreteGap.Extraction.RowByRow
import Shared.LinearAlgebra.Logb

/-!
# The information in the symbols of a string

Credit each symbol with how surprising it is given the earlier rows, but with no more than `χ` bits. If a string comes from
a large set, all its symbols together almost always earn nearly its entropy. Conversely, symbols from different rows that
earn `x` bits are hard to guess: they take given values with probability at most `2⁻ˣ`.
-/

noncomputable section
namespace ConcreteGap
open Finset

/-- The probability `p`, raised a little so that it is at least `2 ^ (-χ)`. -/
def floored (χ p : ℝ) : ℝ := (2 : ℝ) ^ (-χ) + (1 - (2 : ℝ) ^ (-χ)) * p

variable {Row X Z Y : Type} (V : X → Z → Y) {χ : ℝ}

/-- The credit for the symbol of `x` at `z`, if the row was expected to follow the law `ν`. -/
def surprise (χ : ℝ) (ν : Law X) (x : X) (z : Z) : ℝ := -Real.logb 2 (floored χ (ν.pr (V · z = V x z)))

section
variable (χ0 : 0 ≤ χ) (ν : Law X)
include χ0

theorem floored_bounds (E : X → Prop) :
    (2 : ℝ) ^ (-χ) ≤ floored χ (ν.pr E) ∧ ν.pr E ≤ floored χ (ν.pr E) ∧ floored χ (ν.pr E) ≤ 1 := by
  have low : (0 : ℝ) < 2 ^ (-χ) := by positivity
  have high : (2 : ℝ) ^ (-χ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have := ν.pr_nonneg E
  have := ν.pr_le_one E
  unfold floored
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem floored_pos (E : X → Prop) : 0 < floored χ (ν.pr E) := lt_of_lt_of_le (by positivity) (floored_bounds χ0 ν E).1

theorem two_rpow_neg_surprise (x : X) (z : Z) : (2 : ℝ) ^ (-surprise V χ ν x z) = floored χ (ν.pr (V · z = V x z)) := by
  rw [surprise, neg_neg, Real.rpow_logb two_pos (by norm_num) (floored_pos χ0 ν _)]

theorem surprise_bounds (x : X) (z : Z) : 0 ≤ surprise V χ ν x z ∧ surprise V χ ν x z ≤ χ := by
  obtain ⟨low, -, high⟩ := floored_bounds χ0 ν (V · z = V x z)
  rw [← two_rpow_neg_surprise V χ0] at low high
  rw [← Real.rpow_zero 2] at high
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at low high
  constructor <;> linarith

/-- Betting on one value of a symbol at the odds `2 ^ surprise` gains nothing on average. -/
theorem sum_bet_le [Fintype X] [DecidableEq Y] (z : Z) (x₀ : X) :
    ∑ x, ν.mass x * (if V x z = V x₀ z then (2 : ℝ) ^ surprise V χ ν x z else 0) ≤ 1 :=
  calc ∑ x, ν.mass x * (if V x z = V x₀ z then (2 : ℝ) ^ surprise V χ ν x z else 0)
      = ν.pr (V · z = V x₀ z) / (2 : ℝ) ^ (-surprise V χ ν x₀ z) := by
        rw [ν.pr_eq_sum, sum_filter, Real.rpow_neg two_pos.le, div_inv_eq_mul, sum_mul]
        exact sum_congr rfl fun x _ => by by_cases same : V x z = V x₀ z <;> simp [same, surprise]
    _ ≤ 1 := by
        rw [two_rpow_neg_surprise V χ0]
        exact (div_le_one (floored_pos χ0 ν _)).2 (floored_bounds χ0 ν _).2.1

end

variable [Fintype Row] [Fintype X]

theorem multiplicity_pos (x : X) : 0 < multiplicity V x := by
  unfold multiplicity
  exact_mod_cast card_pos.2 ⟨x, by simp⟩

variable [Nonempty X]

/-- Few public strings are exceptional. -/
theorem pr_exceptional_le : (unif (Row → X)).pr (Exceptional V) ≤ 1 / 2 ^ 60 := by
  have mean := (unif X).ex_pos (multiplicity_pos V)
  refine ((unif (Row → X)).pr_gt_le (φ := fun t => ∏ ρ, multiplicity V (t ρ))
    (fun t => prod_nonneg fun _ _ => (multiplicity_pos V _).le) (by positivity)).trans_eq ?_
  rw [ex_unif_prod fun _ : Row => multiplicity V, prod_const, card_univ]
  field_simp

variable [DecidableEq Row] {V} {μ : Law (Row → X)} {P : Row → (Row → X) → Law X}

omit [Nonempty X] in
/-- A row that is always the same earns nothing. -/
theorem PredictsRows.surprise_eq_zero (predicts : PredictsRows μ P) {t : Row → X} (mem : t ∈ μ.support) {ρ : Row}
    (constant : ∀ t' ∈ μ.support, t' ρ = t ρ) (z : Z) : surprise V χ (P ρ t) (t ρ) z = 0 := by
  have certain : (P ρ t).pr (V · z = V (t ρ) z) = 1 := Law.pr_eq_one_iff.2 fun x predicted => by
    obtain ⟨t', mem', rfl⟩ := predicts.occurs t mem ρ x predicted
    rw [constant t' mem']
  simp [surprise, certain, floored]

/-- **All symbols together hold nearly all the entropy.** -/
theorem PredictsRows.pr_total_lt [Fintype Z] [DecidableEq Z] (predicts : PredictsRows μ P) {k₀ : ℕ} {loss I : ℝ} (χ0 : 0 ≤ χ)
    (shows : ShowsEntropy V k₀ χ loss) {erased : Row → Finset Z} (few : ∀ ρ, #(erased ρ) ≤ k₀)
    (entropy : ∀ t, μ.mass t ≤ 1 / (2 : ℝ) ^ (I + loss * Fintype.card Row + 120)) :
    μ.pr (fun t => ¬Exceptional V t ∧ ∑ ρ, ∑ z ∈ (erased ρ)ᶜ, surprise V χ (P ρ t) (t ρ) z < I) ≤ 1 / 2 ^ 60 := by
  have mean := (unif X).ex_pos (multiplicity_pos V)
  let w (ρ : Row) (ν : Law X) (x : X) : ℝ :=
    (unif X).ex (multiplicity V) * ((∏ z ∈ (erased ρ)ᶜ, (2 : ℝ) ^ (-surprise V χ ν x z)) / multiplicity V x)
  have nonneg (ρ ν x) : 0 ≤ w ρ ν x :=
    mul_nonneg mean.le (div_nonneg (prod_nonneg fun _ _ => by positivity) (multiplicity_pos V x).le)
  have total := predicts.sum_le w (2 ^ loss) nonneg fun ρ ν => by
    simp only [w, two_rpow_neg_surprise V χ0, ← mul_sum]
    exact shows _ (few ρ) fun z => ν.map (V · z)
  -- Markov's inequality for the product of the weights.
  refine (μ.pr_le_ex (φ := fun t => 2 ^ 60 * 2 ^ I * ∏ ρ, w ρ (P ρ t) (t ρ))
    (fun t => mul_nonneg (by positivity) (prod_nonneg fun _ _ => nonneg _ _ _)) fun t h => ?_).trans ?_
  · obtain ⟨ordinary, little⟩ := h
    have mult : 0 < ∏ ρ, multiplicity V (t ρ) := prod_pos fun _ _ => multiplicity_pos V _
    have one := Real.one_le_rpow one_le_two (sub_nonneg.2 little.le)
    refine (one_le_mul_of_one_le_of_one_le ((one_le_div mult).2 (not_lt.1 ordinary)) one).trans_eq ?_
    simp only [w, prod_mul_distrib, prod_div_distrib, ← Real.rpow_sum_of_pos two_pos, sum_neg_distrib, prod_const, card_univ,
      sub_eq_add_neg, Real.rpow_add two_pos]
    ring
  · rw [Law.ex_const_mul, Law.ex_eq_sum_mass]
    calc 2 ^ 60 * 2 ^ I * ∑ t, μ.mass t * ∏ ρ, w ρ (P ρ t) (t ρ)
        ≤ 2 ^ 60 * 2 ^ I * (1 / (2 : ℝ) ^ (I + loss * Fintype.card Row + 120) * (2 ^ loss) ^ Fintype.card Row) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left total (by positivity))) (by positivity)
          rw [mul_sum]
          exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (entropy t) (prod_nonneg fun _ _ => nonneg _ _ _)
      _ = 1 / 2 ^ 60 := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_ofNat]
          field_simp

omit [Nonempty X] in
/-- **Symbols from different rows that earn `x` bits are hard to guess.** -/
theorem PredictsRows.pr_guess_le (predicts : PredictsRows μ P) (χ0 : 0 ≤ χ) {S : Finset (Row × Z)}
    (different : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p') (guess : Row → X) (x : ℝ) :
    μ.pr (fun t => (∀ p ∈ S, V (t p.1) p.2 = V (guess p.1) p.2) ∧ x ≤ ∑ p ∈ S, surprise V χ (P p.1 t) (t p.1) p.2) ≤
      1 / (2 : ℝ) ^ x := by
  classical
  let bet (p : Row × Z) (ν : Law X) (x : X) : ℝ := if V x p.2 = V (guess p.1) p.2 then (2 : ℝ) ^ surprise V χ ν x p.2 else 0
  have nonneg (p ν x) : 0 ≤ bet p ν x := by simp only [bet]; split_ifs <;> positivity
  have fair : μ.ex (fun t => ∏ p ∈ S, bet p (P p.1 t) (t p.1)) ≤ 1 := by
    refine le_of_eq_of_le ?_ ((predicts.sum_le (fun ρ ν x => ν.mass x * ∏ p ∈ S with p.1 = ρ, bet p ν x) 1
      (fun ρ ν x => mul_nonneg (ν.mass_nonneg x) (prod_nonneg fun _ _ => nonneg _ _ _)) fun ρ ν => ?_).trans_eq (one_pow _))
    · rw [Law.ex_eq_sum_mass]
      refine sum_congr rfl fun t _ => ?_
      rw [prod_mul_distrib, predicts.mass_eq, ← prod_fiberwise S Prod.fst]
      exact congrArg _ (prod_congr rfl fun ρ _ => prod_congr rfl fun p hp => by rw [(mem_filter.1 hp).2])
    · rcases (S.filter (·.1 = ρ)).eq_empty_or_nonempty with empty | ⟨p, hp⟩
      · simp [empty]
      · rw [eq_singleton_iff_unique_mem.2 ⟨hp, fun p' hp' => different _ (mem_filter.1 hp').1 _ (mem_filter.1 hp).1
          ((mem_filter.1 hp').2.trans (mem_filter.1 hp).2.symm)⟩]
        simpa only [prod_singleton] using sum_bet_le V χ0 ν p.2 (guess p.1)
  refine (μ.pr_mono fun t ⟨right, earned⟩ => ?_).trans ((μ.pr_ge_le (fun t => prod_nonneg fun _ _ => nonneg _ _ _)
    (Real.rpow_pos_of_pos two_pos x)).trans (div_le_div_of_nonneg_right fair (by positivity)))
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two earned).trans_eq ?_
  rw [Real.rpow_sum_of_pos two_pos]
  exact prod_congr rfl fun p hp => (ite_eq_left (right p hp)).symm

end ConcreteGap
