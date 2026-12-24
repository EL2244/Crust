import Shared.Quantum.Compressed.Stateful
import Shared.Probability.Uniform

/-! # Purified oracles

An oracle that is drawn at random can be replaced by one whose memory holds a superposition of all the choices. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {Q K Out : Type}

/-- The superposition Σ √μ(k) |k⟩. -/
def lawKet (μ : Law K) : Ket K := fun k => (√(μ.mass k) : ℝ)

theorem norm_lawKet_sq (μ : Law K) (k : K) : ‖lawKet μ k‖ ^ 2 = μ.mass k := by
  rw [lawKet, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (μ.mass_nonneg k)]

variable [Fintype K]

theorem isState_lawKet (μ : Law K) : IsState (lawKet μ) := by simp only [IsState, normSq, norm_lawKet_sq, μ.sum_mass]

theorem lawKet_unif [Nonempty K] : lawKet (unif K) = uniformKet K := by
  ext k; rw [lawKet, mass_unif, one_div, Real.sqrt_inv, uniformKet]

variable [DecidableEq K]

/-- The oracle that applies `O k` when its memory holds `k`. The memory starts in the state `σ`. -/
@[reducible] def purifiedOracle (σ : Ket K) (O : K → Op Q) : StatefulOracle Q where
  Memory := K
  start := σ
  call _ := blockDiagonal O

variable [Fintype Q]

theorem blockDiagonal_mulVec_apply (O : K → Op Q) (φ : Ket (Q × K)) (p : Q × K) :
    (blockDiagonal O *ᵥ φ) p = (O p.2 *ᵥ fun q => φ (q, p.2)) p.1 := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

variable [DecidableEq Q]

theorem isValid_purifiedOracle {σ : Ket K} {O : K → Op Q} (hσ : IsState σ) (hO : ∀ k, IsUnitary (O k)) :
    (purifiedOracle σ O).IsValid :=
  ⟨hσ, fun _ => isIsometry_of_normSq fun φ => by
    rw [normSq_eq_sum_snd, normSq_eq_sum_snd φ]
    exact sum_congr rfl fun k _ => by simp only [blockDiagonal_mulVec_apply]; exact (hO k).normSq_mulVec _⟩

namespace QueryAlgorithm
variable (A : QueryAlgorithm Q Out)

/-- The joint state is Σ σ(k) |the state with the oracle `O k`⟩ |k⟩. -/
theorem jointState_purified (σ : Ket K) (O : K → Op Q) (t : ℕ) :
    A.jointState (purifiedOracle σ O) t = fun z => σ z.2 * A.state (O z.2) t z.1 := by
  induction t with
  | zero => ext z; simp [mul_comm]
  | succ t ih =>
    have call (k : K) : (fun r => (onOuter (blockDiagonal O) *ᵥ A.jointState (purifiedOracle σ O) t) (r, k)) =
        σ k • (O k ⊗ₖ (1 : Op A.Work) *ᵥ A.state (O k) t) := by
      ext r
      refine (congrFun (workSlice_onOuter r.2 (blockDiagonal O) _) (r.1, k)).trans ?_
      rw [blockDiagonal_mulVec_apply, ih, ← mulVec_smul, kronecker_one_mulVec]
      rfl
    ext z
    rw [jointState_succ, state_succ, kronecker_one_mulVec]
    exact (congrArg (fun v => (A.step t *ᵥ v) z.1) (call z.2)).trans (congrFun (mulVec_smul _ _ _) z.1)

/-- Measuring the memory together with the algorithm's registers is the same as drawing the oracle first. -/
theorem outcomeProb_purified (μ : Law K) (O : K → Op Q) (t : ℕ) (E : K → Q × A.Work → Prop) :
    outcomeProb (A.jointState (purifiedOracle (lawKet μ) O) t) (fun z => E z.2 z.1) =
      μ.ex fun k => outcomeProb (A.state (O k) t) (E k) := by
  rw [jointState_purified, outcomeProb_eq_sum_snd, μ.ex_eq_sum_mass]
  exact sum_congr rfl fun k _ => (outcomeProb_smul (lawKet μ k) (A.state (O k) t) (E k)).trans (by rw [norm_lawKet_sq])

theorem probAgainst_purified (μ : Law K) (O : K → Op Q) (E : Out → Prop) :
    A.probAgainst (purifiedOracle (lawKet μ) O) E = μ.ex fun k => A.prob (O k) E :=
  A.outcomeProb_purified μ O A.queries fun _ r => E (A.output r)

end QueryAlgorithm

end Shared.Quantum
