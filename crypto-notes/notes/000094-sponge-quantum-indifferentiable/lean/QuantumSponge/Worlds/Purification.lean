import QuantumSponge.Worlds.Hybrid
import Shared.Probability.Uniform

/-! # Purifying a random oracle

Drawing an oracle uniformly is the same as keeping it in a register in uniform superposition. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {Q Kind T W : Type} {R : Kind → Type} [Fintype Q] [∀ κ, Fintype (R κ)]

theorem Distinguisher.probFrom_smul {K : Type} (S : Party K Q) (k : K) (O : ∀ κ, Op (R κ)) (b : Bool) (c : ℂ) [Fintype W]
    (D : Distinguisher Q R W) : ∀ t ψ, D.probFrom S k O b t (c • ψ) = ‖c‖ ^ 2 * D.probFrom S k O b t ψ := by
  have outer {F W M M' : Type} [Fintype F] [Fintype M] (A : Matrix (F × M') (F × M) ℂ) (ψ : Ket ((F × W) × M)) :
      applyOuter A (c • ψ) = c • applyOuter A ψ := funext fun x => congrFun (mulVec_smul A c (workSlice x.1.2 ψ)) _
  induction D with
  | output b' => intro t ψ; simp only [Distinguisher.probFrom, normSq_smul, mul_ite, mul_zero]
  | measure M _ next ih => intro t ψ; simp only [Distinguisher.probFrom, mulVec_smul, ih, mul_sum]
  | call next ih => intro t ψ; simp only [Distinguisher.probFrom, outer, ih]
  | hash κ next ih => intro t ψ; simp only [Distinguisher.probFrom, outer, ih]

variable [Fintype T] [DecidableEq T]

/-- The part of a state in which the purified oracle is `k`. -/
def givenOracle {K M : Type} (e : K × M ≃ T) (k : K) (ψ : Ket (W × T)) : Ket (W × M) := fun x => ψ (x.1, e (k, x.2))

/-- A world that uses a register `k` only as a control is the mixture of the experiments with each `k`. -/
theorem World.prob_eq_sum {K M : Type} [Fintype K] [Fintype M] [DecidableEq M] (w : World Q R T) (e : K × M ≃ T) (start : M)
    (U : K → Op (Q × M)) (O : K → ∀ κ, Op (R κ)) (call : ∀ k ψ, givenOracle e k (w.call *ᵥ ψ) = U k *ᵥ givenOracle e k ψ)
    (hash : ∀ κ k ψ, givenOracle e k (w.hash κ *ᵥ ψ) = O k κ ⊗ₖ (1 : Op M) *ᵥ givenOracle e k ψ) (b : Bool) [Fintype W]
    (D : Distinguisher Q R W) :
    ∀ t ψ, w.prob b D ψ = ∑ k, D.probFrom (.fixed start fun k _ => U k) k (O k) b t (givenOracle e k ψ) := by
  have outer {F W : Type} [Fintype F] {A : Op (F × T)} {B : Op (F × M)} {k : K}
      (h : ∀ ψ, givenOracle e k (A *ᵥ ψ) = B *ᵥ givenOracle e k ψ) (ψ : Ket ((F × W) × T)) :
      givenOracle e k (applyOuter A ψ) = applyOuter B (givenOracle e k ψ) :=
    funext fun x => congrFun (h (workSlice x.1.2 ψ)) (x.1.1, x.2)
  induction D with
  | output b' =>
    intro t ψ
    show (if b' = b then normSq ψ else 0) = ∑ k, if b' = b then normSq (givenOracle e k ψ) else 0
    split_ifs
    · simp only [normSq_eq_sum_snd ψ, normSq_eq_sum_snd (givenOracle e _ ψ)]
      rw [← e.sum_comp, Fintype.sum_prod_type]
      rfl
    · simp
  | measure A _ next ih =>
    intro t ψ
    refine ((sum_congr rfl fun i _ => ih i t _).trans sum_comm).trans (sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_)
    refine congrArg ((next i).probFrom (.fixed start fun k _ => U k) k (O k) b t) (funext fun x => ?_)
    simp only [givenOracle, kronecker_one_mulVec]
  | call next ih => exact fun t ψ => (ih (t + 1) _).trans (sum_congr rfl fun k _ => by rw [outer (call k)]; rfl)
  | hash κ next ih => exact fun t ψ => (ih t _).trans (sum_congr rfl fun k _ => by rw [outer (hash κ k)]; rfl)

theorem World.prob_eq_mean {K M : Type} [Fintype K] [Nonempty K] [Fintype M] [DecidableEq M] (w : World Q R T) (e : K × M ≃ T)
    (start : M) (U : K → Op (Q × M)) (O : K → ∀ κ, Op (R κ))
    (call : ∀ k ψ, givenOracle e k (w.call *ᵥ ψ) = U k *ᵥ givenOracle e k ψ)
    (hash : ∀ κ k ψ, givenOracle e k (w.hash κ *ᵥ ψ) = O k κ ⊗ₖ (1 : Op M) *ᵥ givenOracle e k ψ)
    (ψ : Ket T) (hψ : ∀ k m, ψ (e (k, m)) = uniformKet K k * ket start m) (D : Distinguisher Q R Unit) :
    w.prob true D (fun x => ψ x.2) = (unif K).ex fun k => D.acceptance (.fixed start fun k _ => U k) k (O k) := by
  have initial (k : K) : givenOracle e k (fun x : Unit × T => ψ x.2) = uniformKet K k • ket ((), start) := by
    funext ⟨⟨⟩, m⟩
    simp [givenOracle, hψ, ket_def]
  rw [w.prob_eq_sum e start U O call hash true D 0, ex_unif, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [initial, D.probFrom_smul, norm_uniformKet_sq, inv_mul_eq_div]
  rfl

end QuantumSponge
