import Shared.Probability.Basic
import Shared.Probability.Fourier.ComplexMean
import Shared.Quantum.Algorithms.Gram

/-!
# Keeping a random element in superposition

The paper's `R_μ` regards a function as an element of `L²(μ)`. For a law with finite support, this is `sample μ`.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker
variable {G H K : Type} {μ ν : Law G}

/-- The function `f` as a vector of `L²(μ)`. -/
def sample (μ : Law G) (f : G → ℂ) : Ket μ.support := fun g => (√(μ.mass g) : ℂ) * f g

theorem sample_const_mul (μ : Law G) (c : ℂ) (f : G → ℂ) : (sample μ fun g => c * f g) = c • sample μ f :=
  funext fun _ => mul_left_comm ..

theorem braket_sample (μ : Law G) (f f' : G → ℂ) : braket (sample μ f) (sample μ f') = μ.cex fun g => star (f g) * f' g := by
  rw [braket_def, μ.cex_eq_sum_support, ← Finset.sum_coe_sort μ.support]
  refine Finset.sum_congr rfl fun g _ => ?_
  have root : (√(μ.mass g) : ℂ) * √(μ.mass g) = μ.mass g := by exact_mod_cast Real.mul_self_sqrt (μ.mass_nonneg g)
  have real : star (√(μ.mass g) : ℂ) = √(μ.mass g) := Complex.conj_ofReal _
  rw [sample, sample, star_mul', real, ← root]
  ring

theorem normSq_sample (μ : Law G) (f : G → ℂ) : normSq (sample μ f) = μ.ex fun g => ‖f g‖ ^ 2 := by
  rw [μ.ex_eq_sum_support, ← Finset.sum_coe_sort μ.support]
  exact Finset.sum_congr rfl fun g _ => by simp [sample, mul_pow, Real.sq_sqrt (μ.mass_nonneg g)]

/-- The vector `∑ √μ(g) φ(g) ⊗ V|g⟩`: the state `φ g`, beside a register that holds `g` in the basis `V`. -/
def purify (V : Matrix K μ.support ℂ) (φ : G → Ket H) : Ket (H × K) := fun p => (V *ᵥ sample μ fun g => φ g p.1) p.2

variable (V : Matrix K μ.support ℂ) (φ ψ : G → Ket H)

theorem purify_apply (p : H × K) : purify V φ p = ∑ g : μ.support, V p.2 g * (√(μ.mass g) * φ g p.1) := rfl

theorem purify_sub : purify V φ - purify V ψ = purify V fun g => φ g - ψ g :=
  funext fun p => by simp only [Pi.sub_apply, purify_apply, mul_sub, Finset.sum_sub_distrib]

variable [Fintype H] [Fintype K]

theorem purify_mulVec [DecidableEq K] (M : Op H) : (purify V fun g => M *ᵥ φ g) = M ⊗ₖ (1 : Op K) *ᵥ purify V φ := by
  ext p
  rw [kronecker_one_mulVec]
  simp only [purify_apply, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem braket_purify_purify (V' : Matrix K ν.support ℂ) :
    braket (purify V φ) (purify V' ψ) = ∑ i, braket (sample μ (φ · i)) ((Vᴴ * V') *ᵥ sample ν (ψ · i)) :=
  (braket_eq_sum_fst _ _).trans (Finset.sum_congr rfl fun _ _ => by rw [← mulVec_mulVec, ← braket_mulVec_left]; rfl)

variable [DecidableEq G] {V} (isometry : IsIsometry V)
include isometry

theorem braket_purify : braket (purify V φ) (purify V ψ) = μ.cex fun g => braket (φ g) (ψ g) := by
  simp only [braket_purify_purify, isometry.conjTranspose_mul, one_mulVec, braket_sample]
  simp only [braket_def, Law.cex_sum]

/-- Whoever does not look at the register sees the state `φ g` for a random `g`. -/
theorem outcomeProb_purify (E : H → Prop) : outcomeProb (purify V φ) (fun p => E p.1) = μ.ex fun g => outcomeProb (φ g) E := by
  classical
  simp only [outcomeProb_eq, Fintype.sum_prod_type, μ.ex_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : E i
  · simp only [h, ite_true]
    rw [← normSq_sample, ← isometry.normSq_mulVec]
    rfl
  · simp [h]

theorem normSq_purify : normSq (purify V φ) = μ.ex fun g => normSq (φ g) := by
  simpa only [outcomeProb_true] using outcomeProb_purify φ isometry fun _ => True

end TwoWeak
