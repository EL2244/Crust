import RandomWiring.Algorithms.Predictor
import Shared.Probability.Duality.Weights

/-!
# A predictor gives a natural property

A short list of predictors is mostly right about every shallow function, and right only half of the time about a random
one. So if there are no natural properties, then shallow functions are not predictable, and hence some are pseudorandom.
This proves Fact 8.11(a), which the paper cites from its companion (note 000023).
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Finset

variable {μ e Z : ℕ}

/-- A predictor errs on half of all functions. -/
theorem Predictor.pr_errs (P : Predictor μ Z) : (unif _).pr P.Errs = 1 / 2 := by
  have half (f : Str μ → F2) : ((unif F2).pr fun b => P.Errs (Function.update f P.point b)) = 1 / 2 := by
    have same (b : F2) : P.guess (Function.update f P.point b) = P.guess f :=
      P.blind fun _ ne => Function.update_of_ne ne ..
    rw [Law.pr_eq, ex_unif_F2]
    rcases F2.eq_zero_or_one (P.guess f) with value | value <;> simp [Predictor.Errs, same, value]
  rw [unif_pi, Law.pr_pi_update _ P.point, Law.ex_congr _ half, Law.ex_const]

/-- The test that counts the errors of a list of predictors rejects all shallow tables, and at most 2/3 of all
tables. -/
theorem Predictable.exists_test (predictable : Predictable μ e Z (1 / 8)) :
    ∃ test : (Str μ → F2) → F2, HasCirc test (256 * 2 ^ μ * (Z + 1) + (256 * 2 ^ μ + 2) ^ 3) ∧
      (unif _).pr (test · = 0) ≤ 2 / 3 ∧ ∀ f, HasDepth e f → test f = 0 := by
  obtain ⟨predictors, good⟩ := predictable
  have long : 2 * (1 - 0 : ℝ) ^ 2 * Real.log (2 * Fintype.card (Str μ → F2)) ≤ (256 * 2 ^ μ : ℕ) * (1 / 8) ^ 2 := by
    have count : (2 * Fintype.card (Str μ → F2) : ℝ) = 2 ^ (2 ^ μ + 1) := by simp [pow_succ, mul_comm]
    have one_le : (1 : ℝ) ≤ 2 ^ μ := one_le_pow₀ one_le_two
    rw [count, Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  have N_pos : 0 < 256 * 2 ^ μ := by positivity
  generalize 256 * 2 ^ μ = N at *
  replace N_pos : (0 : ℝ) < N := Nat.cast_pos.2 N_pos
  obtain ⟨P, -, sample⟩ := predictors.exists_sparse_approximation (fun f P => if P.Errs f then 1 else 0) zero_lt_one
    (fun f P _ => by split_ifs <;> norm_num) (by norm_num) long
  let errors (f : Str μ → F2) : ℕ := #{i | (P i).Errs f}
  have rejects (f) : (if N < 4 * errors f then 1 else 0 : F2) = 0 ↔ ¬(N : ℝ) / 4 < errors f := by
    rw [div_lt_iff₀' four_pos]
    norm_cast
    simp
  refine ⟨fun f => if N < 4 * errors f then 1 else 0, ?_, ?_, fun f depth => (rejects f).2 (not_lt.2 ?_)⟩
  · refine (hasCirc_count (b := fun i f => (P i).guess f + f (P i).point) (s := Z + 1)
      (fun i => (P i).small.op (· + ·) ((IsProj.apply _).hasCirc (s := 0))) (Fintype.card_fin N).le
      fun count => if N < 4 * count then 1 else 0).congr fun f => ?_
    simp only [F2.add_eq_one_iff, errors]
  · have mean : ((unif _).ex fun f => (errors f : ℝ)) = N / 2 := by
      rw [Law.ex_card_filter _ _ fun i => (P i).Errs, sum_congr rfl fun i _ => (P i).pr_errs]
      simp [div_eq_mul_inv]
    have markov := (unif _).ex_sub_le_mul_pr_gt (φ := fun f => (errors f : ℝ)) (M := N)
      (fun f => Nat.cast_le.2 ((card_le_univ _).trans (Fintype.card_fin N).le)) (N / 4)
    rw [Law.pr_congr _ rejects, Law.pr_not]
    rw [mean] at markov
    nlinarith
  · have close := (abs_le.1 (sample f)).2
    rw [← Law.pr_eq, sum_boole] at close
    have few := mul_le_mul_of_nonneg_left (good f depth) N_pos.le
    show (#{i | (P i).Errs f} : ℝ) ≤ N / 4
    linarith

/-- Applying that test to two disjoint subcubes of a larger table gives a natural property. -/
theorem Predictable.naturalProperty (predictable : Predictable μ e Z (1 / 8)) {μ' Z' : ℕ} (more : μ < μ')
    (size : 2 * (256 * 2 ^ μ * (Z + 1) + (256 * 2 ^ μ + 2) ^ 3) + 1 ≤ Z') : NaturalProperty μ' e Z' := by
  obtain ⟨test, small, rarely, rejects⟩ := predictable.exists_test
  let point (b : F2) (p : Str μ) : Str μ' := fun i => if low : i.val < μ then p ⟨i, low⟩ else b
  have distinct : Function.Injective fun q : F2 × Str μ => point q.1 q.2 := fun q q' same =>
    Prod.ext (by simpa [point] using congrFun same ⟨μ, more⟩)
      (funext fun i => by simpa [point] using congrFun same ⟨i, i.2.trans more⟩)
  have subcube (b : F2) : IsProj (point b) := IsProj.pi fun i => by
    by_cases low : i.val < μ <;> simp only [point, low, dite_true, dite_false] <;> fun_prop
  have independent : (law fun (f : Str μ' → F2) b p => f (point b p)) = unif (F2 → Str μ → F2) :=
    (law_comp (law_restrict distinct) Function.curry).trans (law_bijective (Equiv.curry F2 (Str μ) F2).bijective)
  let either (x y : F2) : F2 := x + y + x * y
  have accepts : ∀ g : F2 → F2, either (g 0) (g 1) = 1 ↔ ¬∀ b, g b = 0 := by decide
  have half (b : F2) : HasCirc (fun f : Str μ' → F2 => test fun p => f (point b p)) _ := small.comp_proj (by fun_prop)
  refine ⟨_, ((half 0).op either (half 1)).mono (by omega), ?_, fun f depth => ?_⟩
  · rw [Law.pr_congr _ fun f : Str μ' → F2 => accepts fun b => test fun p => f (point b p), Law.pr_not,
      pr_unif_comp independent fun g => ∀ b, test (g b) = 0, pr_unif_forall (test · = 0), ZMod.card]
    nlinarith [(unif _).pr_nonneg (test · = 0)]
  · simp [either, rejects _ (depth.comp_proj (subcube _))]

/-- Where there is no natural property on `60 t` bits, there are formulas that look random to size `2 ^ t`. -/
theorem pseudorandom_of_no_property {t k : ℕ} (none : ¬NaturalProperty (t * 60) e (2 ^ (t * 60))) (μ_le : μ ≤ t)
    (three_le : 3 ≤ t) (copies : 8 * t ≤ 2 ^ k) : PseudorandomFormulas μ (e + k) (2 ^ t) := by
  have large : 8 ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos three_le
  refine (predictable_or_pseudorandom e μ_le (by omega) large copies).resolve_left fun predictable => none ?_
  refine Predictable.naturalProperty (by simpa only [Nat.cast_ofNat] using predictable) (by omega) ?_
  have short : 2 ^ μ ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos μ_le
  rw [pow_mul]
  generalize 2 ^ t = Z, 2 ^ μ = m at large short
  monomial_bound large

theorem PseudorandomFormulas.mono {e' Z' : ℕ} (formulas : PseudorandomFormulas μ e Z) (deeper : e ≤ e')
    (pos : 0 < Z') (smaller : Z' ≤ Z) : PseudorandomFormulas μ e' Z' :=
  let ⟨Ψ, shallow, pseudorandom⟩ := formulas
  ⟨Ψ, fun ψ mem => (shallow ψ mem).mono deeper,
    pseudorandom.mono smaller (one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 smaller))⟩

end RandomWiring
