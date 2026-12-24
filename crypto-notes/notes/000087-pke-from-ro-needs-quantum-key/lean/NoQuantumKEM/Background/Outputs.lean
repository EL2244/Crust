import NoQuantumKEM.Background.Algorithms

/-! # An output that consists of a string and a state -/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder Kronecker

/-- An unnormalized state is a multiple of a state. -/
theorem exists_normalized {R : Type} [Fintype R] [Nonempty R] {σ : Op R} (h : σ.PosSemidef) :
    ∃ τ, IsDensity τ ∧ σ = σ.trace.re • τ := by
  classical
  by_cases zero : σ.trace.re = 0
  · exact ⟨_, isDensity_maximallyMixed, by rw [zero, zero_smul]; exact eq_zero_of_re_trace h zero⟩
  · exact ⟨_, isDensity_normalize h zero, by rw [smul_smul, mul_inv_cancel₀ zero, one_smul]⟩

theorem prob_smul {Q In Out : Type} [Fintype Q] [DecidableEq Q] [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (A : QueryChannel Q In Out) (O : Op Q) (p : ℝ) (ρ : Op In) (E : Out → Prop) :
    A.prob O (p • ρ) E = p * A.prob O ρ E := by
  simp only [QueryChannel.prob, QueryChannel.run, Matrix.mul_smul, Matrix.smul_mul, traceRight_smul,
    expectation_smul_right]

variable {Q Text State : Type} [Fintype Q] [DecidableEq Q] [Fintype Text] [DecidableEq Text] [Fintype State]
  [DecidableEq State] (A : QueryChannel Q Unit (Text × State)) {O : Op Q}

theorem trace_stateWith (O : Op Q) (s : Text) : (stateWith A O s).trace.re = probOf A O s := by
  rw [probOf, QueryChannel.prob, expectation_proj, Fintype.sum_prod_type,
    Fintype.sum_eq_single s fun _ ne => by simp [ne]]
  simp [stateWith, Matrix.trace, branch_apply]

omit [DecidableEq Text] [DecidableEq State] in
theorem posSemidef_stateWith (hO : IsUnitary O) (s : Text) : (stateWith A O s).PosSemidef :=
  posSemidef_branch ((A.isChannel_run hO).isDensity isDensity_unit).posSemidef s

/-- The state given the string. -/
theorem exists_stateWith_eq [Nonempty State] (hO : IsUnitary O) (s : Text) :
    ∃ τ, IsDensity τ ∧ stateWith A O s = probOf A O s • τ :=
  trace_stateWith A O s ▸ exists_normalized (posSemidef_stateWith A hO s)

theorem probOf_nonneg (hO : IsUnitary O) (s : Text) : 0 ≤ probOf A O s := A.prob_nonneg hO isDensity_unit _

theorem sum_probOf (hO : IsUnitary O) : ∑ s, probOf A O s = 1 :=
  ((isPOVM_proj Prod.fst).sum_expectation _).trans ((A.isChannel_run hO).isDensity isDensity_unit).re_trace

/-- The distribution of the string. -/
def lawOf (hO : IsUnitary O) : Law Text := Law.ofMass (probOf A O) (probOf_nonneg A hO) (sum_probOf A hO)

theorem ex_lawOf (hO : IsUnitary O) (f : Text → ℝ) : (lawOf A hO).ex f = ∑ s, probOf A O s * f s :=
  Law.ex_ofMass ..

theorem mass_lawOf (hO : IsUnitary O) (s : Text) : (lawOf A hO).mass s = probOf A O s := Law.mass_ofMass ..

end NoQuantumKEM
