import Shared.Cryptography.Noise.Basic
import Shared.Cryptography.Noise.Rates
import WorstCaseCodes.Reduction.Notions

/-!
# Sums and trials (Section 3.3)

Two facts about a trial. Its probability of success does not depend on the codeword, so the decoder can practice on errors
alone. And once all but a few positions join the sums with probability 1/2, the minimum distance makes the coefficients
uniform, the equations are an instance of LPN, and the solver is bound to work.
-/

noncomputable section
namespace WorstCaseCodes.Params
open Complexity Cryptography Finset Matrix

variable {h : ℕ} (P : Params h) (solver : Solver P.k P.m)

/-- The probability that the solver succeeds on noisy equations whose solution is 0. -/
def success (equations : Fin P.m → Law P.Row) : ℝ := (P.solve solver equations).pr (· = 0)

/-- The probability `π` that a trial succeeds on the error `e`. -/
def trialSuccess (e : Str P.n) (trust : P.Trust) (ζ : P.Extra) : ℝ := P.success solver fun _ => P.equation e trust ζ

variable {P} {C : BinaryCode P.n} {d τ : ℝ}

/-! ## The codeword does not matter -/

/-- Since the solution is shifted at random, the solver cannot tell what it was. -/
theorem solve_add_solution (equations : Fin P.m → Law P.Row) (s : Str P.k) :
    (P.solve solver fun j => (equations j).map fun row => (row.1, row.1 ⬝ᵥ s + row.2)) =
      (P.solve solver equations).map (· + s) := by
  simp only [solve, Law.pi_map, Law.map_bind, Law.bind_map]
  refine Law.bind_congr _ fun rows => ?_
  conv_rhs => rw [← law_add_right s]
  simp only [law_bind, Law.map_map, dotProduct_add, add_assoc, LinearBits.add_self s, add_zero]

/-- On any codeword, a trial finds the error at least as often as it does in practice. -/
theorem trialSuccess_le (presents : Presents P.G P.pad C) {c : Str P.n} (hc : c ∈ C) (e : Str P.n) (trust : P.Trust)
    (ζ : P.Extra) : P.trialSuccess solver e trust ζ ≤ (P.trial solver (c + e) trust ζ).pr (· = e) := by
  obtain ⟨s, rfl, unpadded⟩ := presents.message c hc
  have equation : P.equation (s ᵥ* P.G + e) trust ζ = (P.equation e trust ζ).map fun row => (row.1, row.1 ⬝ᵥ s + row.2) := by
    have right (v : Str P.n) (u : Str P.k) : (P.G *ᵥ v + P.pad *ᵥ u) ⬝ᵥ s = v ⬝ᵥ (s ᵥ* P.G) := by
      rw [dotProduct_comm, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec, unpadded, zero_dotProduct, add_zero,
        dotProduct_comm]
    exact Law.ext' fun φ => by
      simp only [equation, filler, sumOf, add_ex, Law.ex_map, Law.ex_prod, ex_law, Prod.mk_add_mk, right, dotProduct_add,
        add_assoc]
  rw [trial, equation, solve_add_solution]
  refine Law.pr_mono (P.solve solver _) ?_
  rintro _ rfl
  simp only [zero_add, LinearBits.add_add_cancel_middle]

/-! ## On uniform coefficients the solver works -/

/-- To let some positions join with probability 1/2 is to add a uniform word on them. -/
theorem sums_raise (trust : P.Trust) (U : Finset (Fin P.n)) :
    P.sums (P.raise trust U) = P.sums trust + law fun (u : Str P.n) i => if i ∈ U then u i else 0 := by
  rw [law_pi_eq_pi fun i (b : F2) => if i ∈ U then b else 0, sums, sums, pi_add]
  refine congrArg Law.pi (funext fun i => ?_)
  by_cases hi : i ∈ U
  · simp only [raise, hi, ite_true, law_id, add_comm _ (unif F2), unif_add]
    exact ite_eq_left rfl
  · simp only [raise, hi, ite_false, law_const, ← zero_def, add_zero]

/-- No nonzero codeword lies within a set smaller than the minimum distance, so the other columns span the range of `G`. -/
theorem law_coefficients (presents : Presents P.G P.pad C) (distance : C.DistanceAtLeast d) {skipped : Finset (Fin P.n)}
    (few : #skipped < d) :
    (law fun u : Str P.n × Str P.k => (P.G *ᵥ fun i => if i ∈ skippedᶜ then u.1 i else 0) + P.pad *ᵥ u.2) = unif _ := by
  refine Law.eq_unif_of_bias_eq_zero fun s nonzero => ?_
  have move (c u : Str P.n) : (c ⬝ᵥ fun i => if i ∈ skippedᶜ then u i else 0) =
      (fun i => if i ∈ skippedᶜ then c i else 0) ⬝ᵥ u :=
    sum_congr rfl fun i _ => by simp
  simp only [Law.bias, ex_law, ex_unif_pair, dotProduct_add, dotProduct_mulVec, move, bitSign_add, Law.ex_const_mul,
    Law.ex_mul_const, Cube.ex_bitSign_dotProduct, ite_zero_mul_ite_zero]
  refine ite_eq_right fun ⟨within, unpadded⟩ => nonzero (presents.unique s (not_not.1 fun codeword => ?_) unpadded)
  have light : hammingNorm (s ᵥ* P.G) ≤ #skipped := hammingNorm_le_card fun i hi => by simpa [hi] using congrFun within i
  exact ((distance _ (presents.mem s) codeword).trans (Nat.cast_le.2 light)).not_gt few

/-- The coefficients become uniform and independent of the noise, and the noise does not change. -/
theorem equation_raise (presents : Presents P.G P.pad C) (distance : C.DistanceAtLeast d) {skipped : Finset (Fin P.n)}
    (few : #skipped < d) {e : Str P.n} (covers : ∀ i ∉ skipped, e i = 0) (trust : P.Trust) (ζ : P.Extra) :
    P.equation e (P.raise trust skippedᶜ) ζ =
      (unif (Str P.k)).prod (bernoulliBit (P.sumNoise e trust + P.rateOf ζ * (1 - 2 * P.sumNoise e trust))) := by
  have rate := Law.map_eq_bernoulliBit ((P.sums trust).map (· ⬝ᵥ e) + bernoulliBit (P.rateOf ζ)) fun b => b
  rw [Law.map_id, pr_add_eq_one, pr_bernoulliBit (p := P.rateOf ζ) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_le_one_of_le₀ (Nat.cast_le.2 ζ.is_le) (Nat.cast_nonneg _))] at rate
  have harmless (u : Str P.n) : (fun i => if i ∈ skippedᶜ then u i else 0) ⬝ᵥ e = 0 :=
    sum_eq_zero fun i _ => by by_cases hi : i ∈ skipped <;> simp [hi, covers]
  refine Eq.trans (Law.ext' fun φ => ?_) (congrArg _ rate)
  simp only [equation, sums_raise, filler, sumOf, add_ex, Law.ex_map, Law.ex_prod, ex_law, Prod.mk_add_mk, mulVec_add,
    add_dotProduct, harmless, add_zero, zero_add, add_assoc, Law.ex_comm (unif (Str P.k)) (P.sums trust)]
  refine Law.ex_congr _ fun v => ?_
  rw [← ex_unif_comp ((law_comp (law_coefficients presents distance few) _).trans (law_add_left (P.G *ᵥ v)))
    fun a => (bernoulliBit _).ex fun b => φ (a, v ⬝ᵥ e + b), ex_unif_pair]

theorem success_uniform (τ : ℝ) :
    (P.success solver fun _ => (unif (Str P.k)).prod (bernoulliBit τ)) = solveProb τ solver := by
  have matrix : (Law.pi fun _ : Fin P.m => unif (Str P.k)) = unif (Matrix (Fin P.m) (Fin P.k) F2) := (unif_pi _).symm
  simp only [success, solve, solveProb, NoisyEquations.ex_planted, Law.pi_prod, Law.pr_bind, Law.ex_map, Law.ex_prod,
    Law.pr_map, LinearBits.add_eq_zero, Law.ex_comm (Law.pi fun _ : Fin P.m => bernoulliBit τ)]
  rw [matrix]
  rfl

/-- Some rate of extra noise brings a rate `ν ≤ τ` to within `1 / grid` of `τ`. -/
theorem exists_extra {ν : ℝ} (nonneg : 0 ≤ ν) (le : ν ≤ τ) (half : τ ≤ 1 / 2) :
    ∃ ζ : P.Extra, |τ - (ν + P.rateOf ζ * (1 - 2 * ν))| ≤ 1 / grid P.n P.m P.T := by
  have pos : (0 : ℝ) < grid P.n P.m P.T := Nat.cast_pos.2 P.grid_pos
  obtain ⟨x, x0, x1, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ τ = ν + x * (1 - 2 * ν) := by
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨0, le_rfl, zero_le_one, by ring⟩
    have gap : 0 < 1 - 2 * ν := by linarith
    exact ⟨(τ - ν) / (1 - 2 * ν), div_nonneg (by linarith) gap.le, (div_le_one gap).2 (by linarith),
      by rw [div_mul_cancel₀ _ gap.ne']; ring⟩
  refine ⟨⟨⌊x * grid P.n P.m P.T⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_left pos.le x1))⟩, ?_⟩
  have below : P.rateOf ⌊x * grid P.n P.m P.T⌋₊ ≤ x := (div_le_iff₀ pos).2 (Nat.floor_le (mul_nonneg x0 pos.le))
  have above : x ≤ P.rateOf ⌊x * grid P.n P.m P.T⌋₊ + 1 / grid P.n P.m P.T := by
    rw [rateOf, ← add_div, le_div_iff₀ pos]
    exact (Nat.lt_floor_add_one _).le
  have slope : 0 ≤ 1 - 2 * ν := by linarith
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (sub_nonneg.2 below) slope, mul_nonneg (sub_nonneg.2 below) nonneg]

/-- **The solver is bound to work** once all positions but a few, among them the errors, are uniform. -/
theorem exists_trialSuccess_raise (presents : Presents P.G P.pad C) (distance : C.DistanceAtLeast d)
    {skipped : Finset (Fin P.n)} (few : #skipped < d) {e : Str P.n} (covers : ∀ i ∉ skipped, e i = 0) {trust : P.Trust}
    (quiet : P.sumNoise e trust ≤ τ) (half : τ ≤ 1 / 2) :
    ∃ ζ, solveProb τ solver - P.m / grid P.n P.m P.T ≤ P.trialSuccess solver e (P.raise trust skippedᶜ) ζ := by
  obtain ⟨ζ, near⟩ := exists_extra (P := P) (ν := P.sumNoise e trust) (Law.pr_nonneg _ _) quiet half
  refine ⟨ζ, ?_⟩
  rw [trialSuccess, equation_raise presents distance few covers, success_uniform]
  generalize P.sumNoise e trust + P.rateOf ζ * (1 - 2 * P.sumNoise e trust) = τ' at near ⊢
  have close : |solveProb τ solver - solveProb τ' solver| ≤ 0 + (0 + Fintype.card (Fin P.m) * |τ - τ'|) :=
    (NoisyEquations.close_planted (P := lpn P.k P.m τ) (P' := lpn P.k P.m τ') (.refl _) (.refl _)
      (Noise.close_bernoulli _ τ τ')).abs_ex_sub_le (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _
  rw [Fintype.card_fin] at close
  rw [div_eq_mul_one_div]
  linarith [(abs_le.1 close).2, mul_le_mul_of_nonneg_left near P.m.cast_nonneg]

end WorstCaseCodes.Params
