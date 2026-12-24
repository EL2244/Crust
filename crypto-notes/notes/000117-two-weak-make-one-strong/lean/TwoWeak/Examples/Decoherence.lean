import TwoWeak.Examples.Signs
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.OperatorNorm
import Shared.Probability.Part
import Shared.Quantum.Queries.Search

/-!
# The queried points can be measured

This is step 2 in the proof of Proposition 5.1. Let the values of a random function `F` be independent, and let every parity of
every value be almost unbiased. Then non-adaptive standard queries to `F` are hardly better than classical ones.

In the Hadamard basis of the answer registers, the queries multiply each basis state by a product of at most `Q` independent
signs, one for each queried point. Subtracting its mean from each sign hardly moves the state. After that, basis states that query
different sets of points do not interfere, on average, so the set may as well be measured.
-/

noncomputable section
namespace TwoWeak.Examples
open Finset Matrix Shared.Quantum
open scoped Kronecker
variable {n Q : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ν : X → Law (Block n)} {β δ : ℝ}

/-! ## Products of independent signs -/

/-- The mean of the character `c`, or zero if `c` is trivial. -/
def bias (ν : Law (Block n)) (c : Block n) : ℝ := if c = 0 then 0 else ν.ex (χ c)

/-- The paper's `χ_D(F)`. -/
def character (D F : X → Block n) : ℝ := ∏ x, χ (D x) (F x)

/-- The paper's `χ'_D(F)`, in which each nontrivial factor has its mean subtracted. -/
def centred (ν : X → Law (Block n)) (D F : X → Block n) : ℝ := ∏ x, (χ (D x) (F x) - bias (ν x) (D x))

/-- The points at which `χ_D` reads `F`. -/
def points (D : X → Block n) : Finset X := univ.filter (D · ≠ 0)

theorem character_sq (D F : X → Block n) : character D F ^ 2 = 1 := by simp [character, sq, ← prod_mul_distrib, χ_mul_self]

/-- The correlation of a centred sign with the sign (`a = 0`) and with itself (`a = 1`). -/
theorem ex_centred_sign (ν : Law (Block n)) (c : Block n) (a : ℝ) :
    (ν.ex fun y => (χ c y - a * bias ν c) * (χ c y - bias ν c)) = 1 - bias ν c ^ 2 := by
  have mean : bias ν c * ν.ex (χ c) = bias ν c ^ 2 := by unfold bias; split_ifs <;> ring
  have expand (y) : (χ c y - a * bias ν c) * (χ c y - bias ν c) = 1 + a * bias ν c ^ 2 - (1 + a) * (bias ν c * χ c y) := by
    linear_combination χ_mul_self c y
  simp only [expand, Law.ex_sub, Law.ex_const, Law.ex_const_mul, mean]
  ring

theorem ex_centred_sq (D : X → Block n) : ((Law.pi ν).ex fun F => centred ν D F ^ 2) = ∏ x, (1 - bias (ν x) (D x) ^ 2) := by
  simp only [← ex_centred_sign _ _ 1, ← Law.ex_pi_prod]
  simp only [one_mul, prod_mul_distrib, centred, sq]

theorem bias_sq_le_one (ν : Law (Block n)) (c : Block n) : bias ν c ^ 2 ≤ 1 := by
  rw [← sub_nonneg, ← ex_centred_sign ν c 1, one_mul]
  exact ν.ex_nonneg _ fun _ => mul_self_nonneg _

/-- The first fact: centring moves a product of `Q` signs by at most `Q β²` in mean square. -/
theorem ex_character_sub_centred_sq_le (small : ∀ x c, |bias (ν x) c| ≤ β) {D : X → Block n} (few : (points D).card ≤ Q) :
    ((Law.pi ν).ex fun F => (character D F - centred ν D F) ^ 2) ≤ Q * β ^ 2 := by
  have mixed : ((Law.pi ν).ex fun F => character D F * centred ν D F) = ∏ x, (1 - bias (ν x) (D x) ^ 2) := by
    simp only [← ex_centred_sign _ _ 0, ← Law.ex_pi_prod]
    simp only [zero_mul, sub_zero, prod_mul_distrib, character, centred]
  calc _ = 1 - ∏ x, (1 - bias (ν x) (D x) ^ 2) := by
        simp only [sub_sq, character_sq, mul_assoc, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, mixed, ex_centred_sq]
        ring
    _ ≤ ∑ x, bias (ν x) (D x) ^ 2 :=
        sub_le_comm.1 (Real.one_sub_sum_le_prod_one_sub _ (fun _ _ => sq_nonneg _) fun _ _ => bias_sq_le_one _ _)
    _ ≤ ∑ _x ∈ points D, β ^ 2 := by
        rw [points, sum_filter]
        refine sum_le_sum fun x _ => ?_
        split_ifs with read
        exacts [sq_le_sq.2 ((small _ _).trans (le_abs_self β)), by simp [bias, not_not.1 read]]
    _ ≤ Q * β ^ 2 := by rw [sum_const, nsmul_eq_mul]; gcongr

/-- The second fact: centred products over different sets of points are uncorrelated. -/
theorem ex_centred_mul_centred {D D' : X → Block n} (differ : points D ≠ points D') :
    ((Law.pi ν).ex fun F => centred ν D F * centred ν D' F) = 0 := by
  obtain ⟨x, alone⟩ : ∃ x, ¬(D x = 0 ↔ D' x = 0) := by simpa [points, Finset.ext_iff, not_iff_not] using differ
  simp only [centred, ← prod_mul_distrib]
  rw [Law.ex_pi_prod ν fun x y => (χ (D x) y - bias (ν x) (D x)) * (χ (D' x) y - bias (ν x) (D' x))]
  refine prod_eq_zero (mem_univ x) ?_
  by_cases h : D x = 0 <;> simp_all [bias, Law.ex_sub]

/-! ## Tests that query in the phase

A state `ψ` has its basis vector `i` multiplied by `χ_(D i)(F)`. Then a contraction `T` is applied, and the squared length of the
result is the acceptance probability. -/

section Phases
variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] {T : Matrix H I ℂ} {D : I → X → Block n} {ψ : Ket I}

omit [DecidableEq I] in
theorem contracts_iff : T.opNorm ≤ 1 ↔ ∀ v, normSq (T *ᵥ v) ≤ normSq v :=
  opNorm_le_one_iff.trans (forall_congr' fun _ => norm₂_le_norm₂)

/-- Random vectors that are close in mean square are accepted with about the same probability. -/
theorem abs_ex_normSq_sub_le (contracts : T.opNorm ≤ 1) {Ω : Type} (μ : Law Ω) {u v : Ω → Ket I}
    (hu : (μ.ex fun ω => normSq (u ω)) ≤ 1) (hv : (μ.ex fun ω => normSq (v ω)) ≤ 1) :
    |(μ.ex fun ω => normSq (T *ᵥ u ω)) - μ.ex fun ω => normSq (T *ᵥ v ω)| ≤ 2 * √(μ.ex fun ω => normSq (u ω - v ω)) := by
  have squares {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : |a - b| ≤ 2 * |√a - √b| := by
    conv_lhs => rw [← Real.sq_sqrt ha.1, ← Real.sq_sqrt hb.1, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_one.2 ha.2, Real.sqrt_le_one.2 hb.2]) (abs_nonneg _)
  have range {u : Ω → Ket I} (hu : (μ.ex fun ω => normSq (u ω)) ≤ 1) : (μ.ex fun ω => normSq (T *ᵥ u ω)) ∈ Set.Icc 0 1 :=
    ⟨μ.ex_nonneg _ fun _ => normSq_nonneg _, (μ.ex_mono fun ω => contracts_iff.1 contracts (u ω)).trans hu⟩
  have lengths (ω) : |√(normSq (T *ᵥ u ω)) - √(normSq (T *ᵥ v ω))| ≤ 1 * √(normSq (u ω - v ω)) := by
    simp only [← norm₂_eq_sqrt, one_mul]
    exact (abs_norm₂_sub_le _ _).trans (mulVec_sub T (u ω) (v ω) ▸ opNorm_le_one_iff.1 contracts _)
  linarith [squares (range hu) (range hv), abs_sqrt_ex_sub_le_mul_sqrt μ zero_le_one (fun _ => normSq_nonneg _)
    (fun _ => normSq_nonneg _) (fun _ => normSq_nonneg _) lengths]

/-- The acceptance probability, if the basis vector `i` is multiplied by `a (D i) F`. -/
def acceptanceWith (a : (X → Block n) → (X → Block n) → ℝ) (T : Matrix H I ℂ) (D : I → X → Block n) (ψ : Ket I)
    (F : X → Block n) : ℝ :=
  normSq (T *ᵥ fun i => a (D i) F * ψ i)

/-- The same test, with the set of queried points measured first. -/
def measured (T : Matrix H I ℂ) (D : I → X → Block n) : Matrix (Finset X × H) I ℂ :=
  of fun p i => if points (D i) = p.1 then T p.2 i else 0

theorem normSq_measured (v : Ket I) :
    normSq (measured T D *ᵥ v) = ∑ S, normSq (T *ᵥ (proj fun i => points (D i) = S) *ᵥ v) := by
  rw [normSq_eq_sum_fst]
  refine sum_congr rfl fun S _ => congrArg normSq (funext fun h => sum_congr rfl fun i _ => ?_)
  simp [measured, proj_mulVec]

theorem opNorm_measured_le (contracts : T.opNorm ≤ 1) : (measured T D).opNorm ≤ 1 := contracts_iff.2 fun v => by
  rw [normSq_measured, ← sum_outcomeProb v fun i => points (D i)]
  exact sum_le_sum fun S _ => (contracts_iff.1 contracts _).trans (outcomeProb_eq_normSq _ _).ge

theorem ex_normSq_le {Ω : Type} (μ : Law Ω) (unit : IsState ψ) {a : I → Ω → ℝ} {c : ℝ}
    (small : ∀ i, (μ.ex fun ω => a i ω ^ 2) ≤ c) : (μ.ex fun ω => normSq fun i => a i ω * ψ i) ≤ c :=
  calc _ = unit.law.ex fun i => μ.ex fun ω => a i ω ^ 2 := by
        rw [Law.ex_comm]
        simp [unit.ex_law, normSq, mul_pow, mul_comm]
    _ ≤ c := Law.ex_le_const _ small

/-- By the second fact, the measurement does not affect the centred state. -/
theorem ex_centred_measured :
    (Law.pi ν).ex (acceptanceWith (centred ν) (measured T D) D ψ) = (Law.pi ν).ex (acceptanceWith (centred ν) T D ψ) := by
  have expand {H : Type} [Fintype H] (T : Matrix H I ℂ) : acceptanceWith (centred ν) T D ψ = fun F =>
      ∑ i, ∑ j, centred ν (D i) F * centred ν (D j) F * (star (ψ i) * (Tᴴ * T) i j * ψ j).re := funext fun F => by
    rw [acceptanceWith, normSq_eq_re, braket_mulVec_left, mulVec_mulVec]
    simp only [braket_def, mulVec, dotProduct, mul_sum, Complex.re_sum, ← Complex.re_ofReal_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg Complex.re (by simp; ring)
  simp only [expand, Law.ex_sum, Law.ex_mul_const]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  obtain same | differ := eq_or_ne (points (D i)) (points (D j))
  · rw [show ((measured T D)ᴴ * measured T D) i j = (Tᴴ * T) i j by
      simp [measured, Matrix.mul_apply, Fintype.sum_prod_type_right, same]]
  · simp only [ex_centred_mul_centred differ, zero_mul]

variable (contracts : T.opNorm ≤ 1) (unit : IsState ψ) (few : ∀ i, (points (D i)).card ≤ Q)
include contracts unit few

/-- By the first fact, centring hardly changes the acceptance probability. -/
theorem abs_ex_sub_centred_le (small : ∀ x c, |bias (ν x) c| ≤ β) :
    |(Law.pi ν).ex (acceptanceWith character T D ψ) - (Law.pi ν).ex (acceptanceWith (centred ν) T D ψ)| ≤ 2 * √(Q * β ^ 2) := by
  refine (abs_ex_normSq_sub_le contracts _ (ex_normSq_le _ unit fun i => ?_) (ex_normSq_le _ unit fun i => ?_)).trans ?_
  · simp only [character_sq, Law.ex_const, le_rfl]
  · rw [ex_centred_sq]
    exact prod_le_one₀ (fun _ _ => sub_nonneg.2 (bias_sq_le_one _ _)) fun _ _ => sub_le_self _ (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    simpa only [Complex.ofReal_sub, sub_mul, Pi.sub_def] using
      ex_normSq_le _ unit fun i => ex_character_sub_centred_sq_le small (few i)

/-- Any `Q` values of the random function `μ` are within statistical distance `δ` of independent uniform ones. -/
def ClassicallySecure (Q : ℕ) (δ : ℝ) (μ : Law (X → Block n)) : Prop :=
  ∀ S : Finset X, S.card ≤ Q → Close δ (μ.map fun F (x : S) => F x) (unif _)

/-- After the measurement, the outcome depends only on the values at a set of at most `Q` points. -/
theorem ClassicallySecure.fools_measured {μ : Law (X → Block n)} (secure : ClassicallySecure Q δ μ) :
    |μ.ex (acceptanceWith character (measured T D) D ψ) - (unif _).ex (acceptanceWith character (measured T D) D ψ)| ≤ δ := by
  let q (S : Finset X) (F : X → Block n) := normSq (T *ᵥ (proj fun i => points (D i) = S) *ᵥ fun i => character (D i) F * ψ i)
  let weight (S : Finset X) := outcomeProb ψ fun i => points (D i) = S
  have bounded (S F) : q S F ≤ weight S := (contracts_iff.1 contracts _).trans_eq <| by
    simp only [← outcomeProb_eq_normSq, weight, outcomeProb_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, character,
      abs_prod, abs_χ, prod_const_one, one_mul]
  have reads (S F) : q S (fun x => if x ∈ S then F x else 0) = q S F := by
    refine congrArg (fun v => normSq (T *ᵥ v)) (funext fun i => ?_)
    rw [proj_mulVec, proj_mulVec]
    refine if_ctx_congr .rfl (fun same => congrArg (fun a : ℝ => a * ψ i) (prod_congr rfl fun x _ => ?_)) fun _ => rfl
    by_cases h : D i x = 0 <;> simp [← same, points, h]
  have each (S) : |μ.ex (q S) - (unif _).ex (q S)| ≤ weight S * δ := by
    have compare {δ} (close : Close δ (μ.map fun F (x : S) => F x) (unif _)) :
        |μ.ex (q S) - (unif _).ex (q S)| ≤ weight S * δ := by
      rw [← law_restrict Subtype.val_injective] at close
      simpa only [Law.ex_map, ex_law, dite_eq_ite, reads, sub_zero] using close.abs_ex_sub_le_mul
        (φ := fun y => q S fun x => if h : x ∈ S then y ⟨x, h⟩ else 0) (fun _ => normSq_nonneg _) fun _ => bounded _ _
    by_cases small : S.card ≤ Q
    · exact compare (secure S small)
    · have never : weight S = 0 :=
        (outcomeProb_congr ψ fun i _ => iff_false_intro fun same : _ = S => small (same ▸ few i)).trans (outcomeProb_false ψ)
      simpa only [never, zero_mul] using compare (close_one _ _)
  rw [show acceptanceWith character (measured T D) D ψ = fun F => ∑ S, q S F from funext fun _ => normSq_measured _,
    Law.ex_sum, Law.ex_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => each S).trans_eq ?_)
  rw [← sum_mul, sum_outcomeProb, unit, one_mul]

/-- **Step 2.** Measuring the queried points changes the acceptance probability by `O(β √Q)`. -/
theorem abs_ex_sub_measured_le (small : ∀ x c, |bias (ν x) c| ≤ β) :
    |(Law.pi ν).ex (acceptanceWith character T D ψ) - (Law.pi ν).ex (acceptanceWith character (measured T D) D ψ)| ≤
      4 * √(Q * β ^ 2) := by
  have before := abs_ex_sub_centred_le contracts unit few small
  have after := abs_ex_sub_centred_le (opNorm_measured_le (D := D) contracts) unit few small
  rw [ex_centred_measured, abs_sub_comm] at after
  exact (abs_sub_le _ _ _).trans ((add_le_add before after).trans_eq (by ring))

end Phases

/-! ## Non-adaptive standard queries -/

/-- The paper's `D`, for the queries `(xⱼ, cⱼ)`. -/
def combined (q : Fin Q → X × Block n) (x : X) : Block n := ∑ j, if (q j).1 = x then (q j).2 else 0

theorem card_points_combined (q : Fin Q → X × Block n) : (points (combined q)).card ≤ Q := by
  refine (card_le_card (t := univ.image fun j => (q j).1) fun x read => ?_).trans (card_image_le.trans_eq (card_fin Q))
  obtain ⟨j, -, nonzero⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 read).2
  exact mem_image.2 ⟨j, mem_univ j, by_contra fun ne => nonzero (ite_eq_right ne)⟩

/-- In the Hadamard basis, `Q` parallel queries multiply by `χ_D(F)`. -/
theorem parallel_mul_hadamard (F : X → Block n) :
    parallel Q (standardOracle F) * parallel Q ((1 : Op X) ⊗ₖ hadamard n) =
      parallel Q ((1 : Op X) ⊗ₖ hadamard n) * diagonal fun q => (character (combined q) F : ℂ) := by
  have signs (q : Fin Q → X × Block n) : character (combined q) F = ∏ j, χ (q j).2 (F (q j).1) := by
    simp only [character, combined, χ_sum_left]
    rw [prod_comm]
    exact prod_congr rfl fun j _ => (Fintype.prod_eq_single (q j).1 fun x ne => by simp [ne.symm]).trans (by simp)
  simp only [parallel, tensorPi_mul, standardOracle_mul_hadamard]
  ext y q
  simp only [tensorPi_apply, mul_diagonal, prod_mul_distrib, signs, Complex.ofReal_prod]

/-- Given `ω`, let the values of a function be independent, with biases of at most `β`. If the function is `δ`-secure against `Q`
classical non-adaptive queries, then it is `(δ + 4 β √Q)`-secure against `Q` non-adaptive standard queries. -/
theorem ClassicallySecure.secureNonAdaptively {Ω : Type} {ρ : Law Ω} {ν : Ω → X → Law (Block n)}
    (secure : ClassicallySecure Q δ (ρ.bind fun ω => Law.pi (ν ω))) (small : ∀ ω x c, |bias (ν ω x) c| ≤ β) :
    SecureNonAdaptively standardOracle Q (δ + 4 * √(Q * β ^ 2)) (ρ.bind fun ω => Law.pi (ν ω)) := fun A once => by
  obtain none | one := Nat.le_one_iff_eq_zero_or_eq_one.1 once
  · have := (secure ∅ Q.zero_le).nonneg
    simp only [advantage, QueryAlgorithm.acceptance, QueryAlgorithm.prob, none, A.state_zero, Law.ex_const, sub_self, abs_zero]
    positivity
  let W := parallel Q ((1 : Op X) ⊗ₖ hadamard n) ⊗ₖ (1 : Op A.Work)
  let T := (proj fun z => A.output z = true) * A.step 0 * W
  let D (z : (Fin Q → X × Block n) × A.Work) := combined z.1
  have basis : IsUnitary W :=
    ((IsIsometry.kronecker isUnitary_one isUnitary_hadamardTransform).parallel Q).kronecker isUnitary_one
  have unit := basis.conjTranspose.isState_mulVec A.start_isState
  have few (z) : (points (D z)).card ≤ Q := card_points_combined z.1
  have contracts : T.opNorm ≤ 1 := contracts_iff.2 fun v => by
    simp only [T, ← mulVec_mulVec, ← outcomeProb_eq_normSq]
    exact (outcomeProb_le_normSq _ _).trans_eq (by rw [(A.step_isUnitary 0).normSq_mulVec, basis.normSq_mulVec])
  have phases (F) : A.acceptance (parallel Q (standardOracle F)) = acceptanceWith character T D (Wᴴ *ᵥ A.start) F := by
    have kick : parallel Q (standardOracle F) ⊗ₖ (1 : Op A.Work) * W = W * diagonal fun z => (character (D z) F : ℂ) := by
      rw [← mul_kronecker_mul, parallel_mul_hadamard, mul_kronecker_mul]
      exact congrArg (W * ·) (by rw [← diagonal_one, diagonal_kronecker_diagonal]; simp only [mul_one, D])
    rw [acceptanceWith, ← funext (mulVec_diagonal _ _)]
    simp only [T, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc W, ← kick, basis.mul_conjTranspose, Matrix.mul_one]
    simp only [QueryAlgorithm.acceptance, QueryAlgorithm.prob, one, A.state_succ, A.state_zero, outcomeProb_eq_normSq,
      mulVec_mulVec]
  have real := ρ.abs_ex_sub_le_const fun ω => abs_ex_sub_measured_le contracts unit few (small ω)
  have ideal := abs_ex_sub_measured_le (ν := fun _ => unif _) (β := 0) contracts unit few fun _ c => by
    simp +contextual [bias, ex_χ]
  rw [← unif_pi, zero_pow two_ne_zero, mul_zero, Real.sqrt_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at ideal
  simp only [advantage, phases, ideal]
  exact (abs_sub_le _ _ _).trans ((add_le_add real (secure.fools_measured contracts unit few)).trans_eq (add_comm _ _))

end TwoWeak.Examples
