import Forrelation.LowerBounds
import Forrelation.Score.OneBit

/-!
# The lower bounds are not vacuous

The matrix and the forrelation are normalized as in the paper, both answers occur, and the circuits and probabilistic
polynomials that the lower bounds speak of exist. Without a bound on the degree, the level-two sum is unbounded.
-/

namespace Forrelation
open Complexity Matrix

/-- The Walsh–Hadamard matrix is orthogonal, and the forrelation lies in `[-1, 1]`. -/
theorem forr_normalized (k : ℕ) : walshHadamard k * (walshHadamard k)ᵀ = 1 ∧ ∀ z : Input k, |forr z| ≤ 1 :=
  ⟨walshHadamard_mul_transpose k, abs_forr_le_one⟩

/-- For long lists, some inputs have the answer "yes" and some have the answer "no". -/
theorem both_answers_occur {k : ℕ} (hk : 14 ≤ k) : (forrelation k).yes.Nonempty ∧ (forrelation k).no.Nonempty := by
  have rare : (10 ^ 4 / 2 ^ k : ℝ) < 1 := (div_lt_one (by positivity)).2 <|
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ one_le_two hk)
  obtain ⟨z, -, hz⟩ := Law.exists_not_of_pr_lt_one _ ((pr_unif_not_no k).trans_lt rare)
  exact ⟨exists_yes k, z, not_not.1 hz⟩

/-- The circuits have the paper's gates AND, OR, MODₚ and NOT. -/
theorem standard_gates (p n : ℕ) : GateSet.andOrMod p (.and n) ∧ GateSet.andOrMod p (.or n) ∧
    GateSet.andOrMod p (.mod p n) ∧ GateSet.andOrMod p ⟨1, fun x => !x 0⟩ := by
  refine ⟨.of ⟨n, .inl rfl⟩, ⟨_, ⟨n, .inl rfl⟩, fun _ => true, true, ?_⟩, .of ⟨n, .inr rfl⟩,
    ⟨_, ⟨1, .inl rfl⟩, fun _ => false, true, ?_⟩⟩ <;>
  exact congrArg (Gate.mk _) (funext fun x => by rw [Bool.eq_iff_iff]; simp [Gate.and])

/-- A large circuit of depth two solves Forrelation: it lists the inputs with the answer "yes". -/
theorem exists_circuit (p k : ℕ) : ∃ f s, InSizeDepth (.andOrMod p) f s 2 ∧ (forrelation k).SolvedBy f := by
  classical
  have circuit := InSizeDepth.any (F := fun (z : Input k) (y : (forrelation k).yes) => false ^^ decide (∀ v, z v = y.1 v))
    fun y => inSizeDepth_forall y.1 false
  refine ⟨_, _, circuit.mono_gates fun g hg => GateSet.andOrMod_iff.2 (.inl hg), fun z hz => ?_, fun z hz => ?_⟩
  · exact decide_eq_true ⟨⟨z, hz⟩, by simp⟩
  · refine decide_eq_false fun ⟨y, hy⟩ => (forrelation k).disjoint y y.2 ?_
    rwa [← funext (of_decide_eq_true ((Bool.false_xor _).symm.trans hy))]

/-- Over every field, Forrelation has a probabilistic polynomial of degree `2 N`. -/
theorem exists_probDegreeLE (K : Type) [Field K] (k : ℕ) : ProbDegreeLE K (forrelation k) (2 * 2 ^ k) := by
  classical
  obtain ⟨P, low, value⟩ := hasCubeDegreeLE_card fun z : Input k => if z ∈ (forrelation k).yes then (1 : K) else 0
  refine ⟨.pure P, by simpa using low, fun z hz => ?_, fun z hz => ?_⟩ <;> rw [Law.pr_pure, ← value, ite_eq_left]
  · norm_num
  · exact ite_eq_left hz
  · norm_num
  · exact ite_eq_right fun yes => (forrelation k).disjoint z yes hz

/-- Theorem 1.4 needs its hypothesis: Boolean functions have arbitrarily large level-two sums. -/
theorem levelL1_unbounded (L : ℝ) : ∃ (n : ℕ) (f : (Fin n → Bool) → Bool), L < Cube.levelL1 (fun x => (f x).toNat) 2 := by
  classical
  by_contra! bounded
  have large : ∀ᶠ k : ℕ in Filter.atTop, (10 ^ 4 / 2 ^ k + 1600 ^ 2 * L / √(2 ^ k) : ℝ) < 1 / 20 := by growth
  obtain ⟨k, large⟩ := large.exists
  let f (z : Input k) : Bool := decide (z ∈ (forrelation k).yes)
  have levelTwo : LevelTwoWithin 0 L fun z => (f z).toNat := levelTwoWithin_of_levelL1 fun ρ => by
    let e := Fintype.equivFin (Variable k)
    rw [← levelL1_rename e]
    exact bounded _ fun x => f (ρ.fill (x ∘ e))
  have fooled := (le_abs_self _).trans levelTwo.fooled
  have mean (μ : Law (Input k)) : (μ.ex fun z => ((f z).toNat : ℝ)) = μ.pr (· ∈ (forrelation k).yes) :=
    μ.ex_congr fun z => by by_cases h : z ∈ (forrelation k).yes <;> simp [f, h]
  have rare := ((unif (Input k)).pr_mono (E := (· ∈ (forrelation k).yes)) (forrelation k).disjoint).trans (pr_unif_not_no k)
  rw [mean, mean] at fooled
  linarith [le_pr_forrelated_yes k]

/-- The example of Section 3: the polynomial `x₁` in one variable has the score `1 / (1 + q)`, which is more than 1/2. -/
theorem score_one_bit (K : Type) [Field K] {q : ℝ} (q_pos : 0 < q) (q_lt : q < 1) :
    score q (fun x : Fin 1 → Bool => if x 0 then (1 : K) else 0) = 1 / (1 + q) := by
  have line (r : ℕ) : hilbert (fun x : Fin 1 → Bool => if x 0 then (1 : K) else 0) r = 1 := by
    have nonzero : (fun x : Fin 1 → Bool => if x 0 then (1 : K) else 0) ≠ 0 := fun h => by
      simpa using congrFun h fun _ => true
    refine (congrArg (fun U : Submodule K _ => Module.finrank K U) (le_antisymm ?_ ?_)).trans
      (finrank_span_singleton (K := K) nonzero)
    · rintro _ ⟨v, -, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨v fun _ => true, funext fun x => ?_⟩
      by_cases h : x 0 = true
      · obtain rfl : x = fun _ => true := funext (Fin.forall_fin_one.2 h)
        simp
      · simp [h]
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, (HasDegreeLEIn.const 1).mono r.zero_le, mul_one _⟩
  have gap : 1 - q ≠ 0 := (sub_pos.2 q_lt).ne'
  simp only [score, line, Nat.cast_one, mul_one, pow_one, tsum_geometric_of_lt_one q_pos.le q_lt]
  field_simp

end Forrelation
