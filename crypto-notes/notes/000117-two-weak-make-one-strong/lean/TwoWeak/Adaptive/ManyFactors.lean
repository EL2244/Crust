import TwoWeak.Adaptive.Hybrid
import TwoWeak.Background.Factors

/-!
# Many factors

This is the proof of Corollary 4.6, for laws with finite support. The paper's identity `Φ_μ^m - Φ_G = (Φ_μ - Φ_G)^m` is used on
observables: each factor shrinks the observable that the distinguisher measures by `2 ε`.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {G X W H : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype H]

/-- The expected value of the observable `M` in the state `ψ`. -/
def observe (M : Op H) (ψ : Ket H) : ℝ := (braket ψ (M *ᵥ ψ)).re

theorem observe_add (M M' : Op H) (ψ : Ket H) : observe (M + M') ψ = observe M ψ + observe M' ψ := by
  simp [observe, add_mulVec, braket_add_right]

theorem observe_sub (M M' : Op H) (ψ : Ket H) : observe (M - M') ψ = observe M ψ - observe M' ψ := by
  simp [observe, sub_mulVec, braket_sub_right]

theorem observe_smul (c : ℝ) (M : Op H) (ψ : Ket H) : observe (c • M) ψ = c * observe M ψ := by
  simp [observe, smul_mulVec, braket]

/-- `M` is an observable of norm at most `c`. -/
structure IsObservable (M : Op H) (c : ℝ) : Prop where
  isHermitian : M.IsHermitian
  bound : ∀ ψ, |observe M ψ| ≤ c * normSq ψ

variable [DecidableEq H]

theorem observe_one (ψ : Ket H) : observe 1 ψ = normSq ψ := by rw [observe, one_mulVec, normSq_eq_re]

/-- The observable that is measured by applying `L g` for a random `g` and then measuring `M`. -/
def twirl (L : UnitaryRep G H) (μ : Law G) (M : Op H) : Op H := ∑ g ∈ μ.support, μ.mass g • ((L g)ᴴ * M * L g)

theorem observe_twirl (L : UnitaryRep G H) (μ : Law G) (M : Op H) (ψ : Ket H) :
    observe (twirl L μ M) ψ = μ.ex fun g => observe M (L g *ᵥ ψ) := by
  rw [twirl, observe, sum_mulVec, braket_sum_right, Complex.re_sum, μ.ex_eq_sum_support]
  exact Finset.sum_congr rfl fun g _ => (observe_smul _ _ ψ).trans (by simp only [observe, ← mulVec_mulVec, ← braket_mulVec_left])

theorem isHermitian_twirl (L : UnitaryRep G H) (μ : Law G) {M : Op H} (h : M.IsHermitian) : (twirl L μ M).IsHermitian :=
  isSelfAdjoint_sum _ fun g _ => (isHermitian_conjTranspose_mul_mul (L g) h).smul (.all _)

variable {μ ν : Law G} {ε c : ℝ} {Q : ℕ}

/-- Security against one query is a bound `2 ε` on the diamond norm of `Φ_μ - Φ_ν`. -/
theorem IsObservable.twirl_sub {τ : UnitaryRep G X} (secure : LooksLike τ 1 ε μ.ex ν.ex) {M : Op (X × W)} (hM : IsObservable M c)
    (nonneg : 0 ≤ c) : IsObservable (twirl (withWorkspace τ W) μ M - twirl (withWorkspace τ W) ν M) (2 * ε * c) := by
  refine ⟨(isHermitian_twirl _ μ hM.isHermitian).sub (isHermitian_twirl _ ν hM.isHermitian), fun ψ => ?_⟩
  obtain zero | long := (normSq_nonneg ψ).eq_or_lt
  · simp [normSq_eq_zero.1 zero.symm, observe]
  rw [observe_sub, observe_twirl, observe_twirl]
  obtain rfl | pos := nonneg.eq_or_lt
  · have vanishes (ψ) : observe M ψ = 0 := by simpa using hM.bound ψ
    simp [vanishes]
  -- The observable is rescaled to an effect, and the state to length one.
  have hermitian := ((isHermitian_one.smul (.all c)).add hM.isHermitian).smul (.all (2 * c)⁻¹)
  have rescaled (χ) : observe ((2 * c)⁻¹ • (c • 1 + M)) χ = (c * normSq χ + observe M χ) / (2 * c) := by
    rw [observe_smul, observe_add, observe_smul, observe_one, inv_mul_eq_div]
  generalize (2 * c)⁻¹ • (c • 1 + M) = P at hermitian rescaled
  have effect : IsEffect P := by
    refine ⟨.of_re_dotProduct_nonneg hermitian fun χ => show 0 ≤ observe P χ from ?_,
      .of_re_dotProduct_nonneg (isHermitian_one.sub hermitian) fun χ => show 0 ≤ observe (1 - P) χ from ?_⟩
    · exact rescaled χ ▸ div_nonneg (by linarith [(abs_le.1 (hM.bound χ)).1]) (by positivity)
    · rw [observe_sub, observe_one, rescaled, sub_nonneg, div_le_iff₀ (by positivity)]
      linarith [(abs_le.1 (hM.bound χ)).2]
  have inv := (inv_pos.2 long).le
  have unit : IsState ((√(normSq ψ)⁻¹ : ℂ) • ψ) := (normSq_sqrt_smul inv ψ).trans (inv_mul_cancel₀ long.ne')
  have := unit.nonempty
  have value (g : G) : observe P (withWorkspace τ W g *ᵥ (√(normSq ψ)⁻¹ : ℂ) • ψ) =
      1 / 2 + observe M (withWorkspace τ W g *ᵥ ψ) / (2 * c * normSq ψ) := by
    have scaled (a : ℝ) (χ) : observe P ((a : ℂ) • χ) = a * a * observe P χ := by
      rw [observe, mulVec_smul, braket_smul_right, braket_smul_left]
      simp [observe, mul_assoc]
    rw [mulVec_smul, scaled, Real.mul_self_sqrt inv, rescaled, (isUnitary_rep _ g).normSq_mulVec]
    field_simp
  have advantage := secure.effect unit (φ := fun g => withWorkspace τ W g *ᵥ (√(normSq ψ)⁻¹ : ℂ) • ψ) rfl effect
  simp only [← observe.eq_1, value, Law.ex_add, Law.ex_const, Law.ex_div_const, add_sub_add_left_eq_sub] at advantage
  have scale : 0 < 2 * c * normSq ψ := by positivity
  rw [← sub_div, abs_div, abs_of_pos scale, div_le_iff₀ scale] at advantage
  linarith

variable {σ : UnitaryRep G X} (design : IsDesign σ (2 * Q) ν) (secure : LooksLike (tensorPower σ Q) 1 ε μ.ex ν.ex)
include design secure

theorem observe_power_le (nonneg : 0 ≤ ε) (m : ℕ) {M : Op ((Fin Q → X) × W)} (hM : IsObservable M c) (hc : 0 ≤ c) (ψ) :
    |((power μ (m + 1)).ex fun g => observe M (withWorkspace (tensorPower σ Q) W g *ᵥ ψ)) -
      ν.ex fun g => observe M (withWorkspace (tensorPower σ Q) W g *ᵥ ψ)| ≤ (2 * ε) ^ (m + 1) * c * normSq ψ := by
  induction m generalizing M c with
  | zero => simpa [ex_power_succ, observe_sub, observe_twirl] using (hM.twirl_sub secure hc).bound ψ
  | succ m ih =>
    have state : StateHasDegree σ Q fun g => withWorkspace (tensorPower σ Q) W g *ᵥ ψ :=
      (StateHasDegree.query (fun i => .const 0 (ψ i)) (hasDegree_parallel σ Q)).mono (Nat.zero_add Q).le
    have degree : HasDegree σ (2 * Q) fun g => observe M (withWorkspace (tensorPower σ Q) W g *ᵥ ψ) :=
      (state.braket (state.gate M)).re
    have shrunk := ih (hM.twirl_sub secure hc) (by positivity)
    simp only [observe_sub, observe_twirl, mulVec_mulVec, ← map_mul, design.mul_right degree, Law.ex_sub, Law.ex_const] at shrunk
    rw [ν.ex_comm μ, Law.ex_comm (power μ (m + 1)) μ] at shrunk
    simp only [design.mul_left degree, Law.ex_const, sub_self, sub_zero] at shrunk
    rw [ex_power_succ]
    exact shrunk.trans_eq (by ring)

/-- Against non-adaptive queries, a product of `m` copies has advantage at most `(2 ε)ᵐ / 2`. -/
theorem power_looksLike (nonneg : 0 ≤ ε) (m : ℕ) :
    LooksLike (tensorPower σ Q) 1 ((2 * ε) ^ (m + 1) / 2) (power μ (m + 1)).ex ν.ex := by
  intro D few
  obtain none | one : D.queries = 0 ∨ D.queries = 1 := by omega
  · simp only [acceptance_of_no_queries D none, Law.ex_const, sub_self, abs_zero]
    positivity
  let A := proj (fun z => D.output z = true) * D.step 0
  have value (χ) : observe (Aᴴ * A - (1 / 2 : ℝ) • 1) χ = outcomeProb (D.step 0 *ᵥ χ) (D.output · = true) - 1 / 2 * normSq χ := by
    rw [observe_sub, observe_smul, observe_one, observe, ← mulVec_mulVec, ← braket_mulVec_left, ← normSq_eq_re,
      outcomeProb_eq_normSq, mulVec_mulVec]
  have observable : IsObservable (Aᴴ * A - (1 / 2 : ℝ) • 1) (1 / 2) := by
    refine ⟨(isHermitian_conjTranspose_mul_self A).sub (isHermitian_one.smul (.all _)), fun χ => ?_⟩
    have upper := (outcomeProb_le_normSq _ (D.output · = true)).trans_eq ((D.step_isUnitary 0).normSq_mulVec χ)
    rw [value, abs_le]
    constructor <;> linarith [outcomeProb_nonneg (D.step 0 *ᵥ χ) (D.output · = true)]
  have accepts (g : G) : outcomeProb (D.step 0 *ᵥ withWorkspace (tensorPower σ Q) D.Work g *ᵥ D.start) (D.output · = true) =
      D.acceptance (tensorPower σ Q g) := by
    rw [QueryAlgorithm.acceptance, QueryAlgorithm.prob, one, D.state_succ, D.state_zero]
    rfl
  have bound := observe_power_le design secure nonneg m observable (by norm_num) D.start
  simp only [value, accepts, (isUnitary_rep _ _).normSq_mulVec, D.start_isState.normSq_eq, Law.ex_sub, Law.ex_const,
    sub_sub_sub_cancel_right] at bound
  exact bound.trans_eq (by ring)

/-- **Corollary 4.6 for laws with finite support.** -/
theorem cascade_power_looksLike [Nonempty X] (hσ : IsSelfContained σ) (m : ℕ) :
    LooksLike (fun g => withInverse (σ g)) Q ((4 * Q + 2) * √(2 * ε) ^ m) (cascade (power μ m) (power μ m)).ex ν.ex := by
  obtain _ | m := m
  · intro D _
    have range (ρ : Law G) : (ρ.ex fun g => D.acceptance (withInverse (σ g))) ∈ Set.Icc 0 1 :=
      ⟨ρ.ex_nonneg _ fun _ => D.prob_nonneg _ _,
        ρ.ex_le_const fun g => D.prob_le_one (IsIsometry.either (isUnitary_rep σ g) (isUnitary_rep σ g).conjTranspose) _⟩
    obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (range ν) (range (cascade (power μ 0) (power μ 0)))
    rw [pow_zero, abs_le]
    constructor <;> linarith [(Q.cast_nonneg : (0 : ℝ) ≤ Q)]
  have nonneg : 0 ≤ ε := (abs_nonneg _).trans <|
    secure ⟨Unit, 0, ket (Classical.arbitrary _), isState_ket _, fun _ => 1, fun _ => isUnitary_one, fun _ => true⟩ (Nat.zero_le 1)
  have product := power_looksLike design secure nonneg m
  have root : √(2 * ((2 * ε) ^ (m + 1) / 2)) = √(2 * ε) ^ (m + 1) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (2 * ε)) (m + 1)), pow_right_comm, Real.sq_sqrt (by positivity)]
    exact congrArg Real.sqrt (by ring)
  exact (cascade_looksLike design hσ product product).mono (le_of_eq (by rw [root]; ring))

end TwoWeak
