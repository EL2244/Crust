import SpnFromLpn.Decoder.Plan
import Shared.Cryptography.Noise.Rates
import Shared.Cryptography.Noise.UniformMatrices
import Shared.Probability.Basic
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.CountingEvents

/-!
# One deck from one batch of samples (Section 7.4)

The reduction ends each shuffle with the cut that its samples predict, and announces the order of its plan. If the samples
are uniform, so is all of this. If they come from LPN, the real cuts undo the predicted ones and leave only the errors,
which the plan cancels.
-/

noncomputable section
namespace SpnFromLpn.Reduction
open Complexity Cryptography Matrix

variable {Γ ρ ι : Type} [Group Γ] {m N t : ℕ} (τ : (ρ → F2) → Γ)

/-- Vectors indexed by `ι`, each with a bit. -/
abbrev Samples (ι : Type) (N : ℕ) : Type := Matrix ι (Fin N) F2 × (ι → F2)

/-- An input of `shuffleAndCut`. -/
abbrev Input (Γ ρ : Type) (N m : ℕ) : Type := Fin m → Γ × Matrix ρ (Fin N) F2

/-- The input with the vectors `X`, in which each of the shuffles `h` ends with the cut given by `c`. -/
def input (h : Fin m → Γ) (X : Matrix (Fin m × ρ) (Fin N) F2) (c : Fin m × ρ → F2) : Input Γ ρ N m :=
  fun j => (h j * τ fun i => c (j, i), of fun i => X (j, i))

/-- The deck that the reduction deals from the samples `s` under the plan `p`. -/
def deal [Fintype ι] (p : Plan Γ ρ ι m) (s : Samples ι N) : Input Γ ρ N m × Γ :=
  (input τ p.shuffles (p.sums * s.1) (p.flips + p.sums *ᵥ s.2), p.announced)

/-- A batch of LPN samples for the secret `σ`. -/
def batch (ι : Type) [Fintype ι] (η : ℝ) (σ : Str N) : Law (Samples ι N) :=
  (bernoulliBits ι η).bind fun e => law fun A : Matrix ι (Fin N) F2 => (A, A *ᵥ σ + e)

variable {τ}

/-- If the predicted cuts are off by `z`, then the key disappears and only `z` remains. -/
theorem shuffleAndCut_input (hτ : IsCut τ) (σ : Str N) (h : Fin m → Γ) (X : Matrix (Fin m × ρ) (Fin N) F2)
    (z : Fin m × ρ → F2) : shuffleAndCut τ N m σ (input τ h X (z + X *ᵥ σ)) = order τ h z := by
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [input, mul_assoc, ← hτ.map_add]
  exact congrArg (h j * τ ·) (funext fun i => CharTwo.add_cancel_right _ _)

variable [Finite Γ] [Fintype ρ] [Fintype ι]

/-- Uniform shuffles hide the predicted cuts. -/
theorem ex_input (c : Matrix (Fin m × ρ) (Fin N) F2 → Fin m × ρ → F2) (φ : Input Γ ρ N m → ℝ) :
    ((unif (Fin m → Γ)).ex fun h => (unif _).ex fun X => φ (input τ h X (c X))) = (unif _).ex φ := by
  let vectors (x : Input Γ ρ N m) : Matrix (Fin m × ρ) (Fin N) F2 := of fun p => (x p.1).2 p.2
  let e : (Fin m → Γ) × Matrix (Fin m × ρ) (Fin N) F2 ≃ Input Γ ρ N m :=
    { toFun y := input τ y.1 y.2 (c y.2)
      invFun x := (fun j => (x j).1 * (τ fun i => c (vectors x) (j, i))⁻¹, vectors x)
      left_inv y := Prod.ext (funext fun j => mul_inv_cancel_right _ _) rfl
      right_inv x := funext fun j => Prod.ext (inv_mul_cancel_right _ _) rfl }
  rw [← ex_unif_equiv e, ex_unif_pair]
  rfl

variable {B : Matrix (Fin m × ρ) ι F2}

/-- Linearly independent sums of uniform bits are uniform. -/
theorem law_sums_bits (onto : Function.Surjective (B *ᵥ ·)) : (law fun b : ι → F2 => B *ᵥ b) = unif _ :=
  Noise.law_additive (mulVec_add B) onto

/-- The same for vectors. -/
theorem law_sums_vectors (onto : Function.Surjective (B *ᵥ ·)) : (law fun A : Matrix ι (Fin N) F2 => B * A) = unif _ := by
  refine Noise.law_additive (Matrix.mul_add B) fun X => ?_
  choose column h using fun k => onto fun i => X i k
  exact ⟨of fun i k => column k i, Matrix.ext fun i k => congrFun (h k) i⟩

variable {plan : Law (Plan Γ ρ ι m)}

/-- **Uniform samples** give a uniform input and an independent order. -/
theorem deal_uniform (good : CancelsNoise τ t plan) : (plan.bind fun p => (unif (Samples ι N)).map (deal τ p)) = unif _ := by
  refine Law.ext' fun φ => ?_
  let ψ (y : (Fin m → Γ) × Γ) : ℝ := (unif _).ex fun c => (unif _).ex fun X => φ (input τ y.1 X c, y.2)
  calc _ = plan.ex fun p => ψ (p.shuffles, p.announced) := plan.ex_congr_support fun p hp => ?_
    _ = (unif _).ex ψ := by rw [← good.uniform]; rfl
    _ = _ := ?_
  · have onto := good.independent p hp
    rw [Law.ex_map, ex_unif_pair, Law.ex_comm]
    refine Eq.trans ?_ (ex_unif_comp ((law_comp (law_sums_bits onto) _).trans (law_add_left p.flips)) _)
    exact Law.ex_congr _ fun b => ex_unif_comp (law_sums_vectors onto) fun X =>
      φ (input τ p.shuffles X (p.flips + p.sums *ᵥ b), p.announced)
  · rw [ex_unif_pair, ex_unif_pair, Law.ex_comm, Law.ex_comm _ (unif Γ)]
    refine Law.ex_congr _ fun a => (Law.ex_comm _ _ _).trans ?_
    exact (Law.ex_congr _ fun c => ex_input (τ := τ) (fun _ => c) fun x => φ (x, a)).trans (Law.ex_const _ _)

/-- **Samples with at most `t` errors** give a uniform input with its exact final order. -/
theorem deal_few_errors (hτ : IsCut τ) (good : CancelsNoise τ t plan) (σ : Str N) {e : ι → F2} (few : hammingNorm e ≤ t) :
    Close (1 / 2 ^ t) (plan.bind fun p => law fun A : Matrix ι (Fin N) F2 => deal τ p (A, A *ᵥ σ + e))
      (law fun x => (x, shuffleAndCut τ N m σ x)) := by
  let addVectors (y : ((Fin m → Γ) × (Fin m × ρ → F2)) × Γ) : Law (Input Γ ρ N m × Γ) :=
    law fun X : Matrix (Fin m × ρ) (Fin N) F2 => (input τ y.1.1 X (y.1.2 + X *ᵥ σ), y.2)
  have real : (plan.bind fun p => law fun A : Matrix ι (Fin N) F2 => deal τ p (A, A *ᵥ σ + e)) =
      plan.bind fun p => addVectors ((p.shuffles, p.flips + p.sums *ᵥ e), p.announced) :=
    plan.bind_congr_support fun p hp => Eq.trans (law_congr fun A => by
      simp only [deal, mulVec_add, mulVec_mulVec, add_comm ((p.sums * A) *ᵥ σ), add_assoc])
      (law_comp (law_sums_vectors (good.independent p hp)) _)
  have ideal : (law fun x => (x, shuffleAndCut τ N m σ x)) = (unif _).bind fun y => addVectors (y, order τ y.1 y.2) :=
    Law.ext' fun φ => by
      rw [Law.ex_bind, ex_unif_pair, Law.ex_comm]
      refine (Law.ex_const (unif (Fin m × ρ → F2)) _).symm.trans (Law.ex_congr _ fun z => ?_)
      rw [ex_law, ← ex_input (τ := τ) fun X => z + X *ᵥ σ]
      simp only [shuffleAndCut_input hτ]
      rfl
  rw [real, ideal]
  exact (good.cancels e few).bind_left addVectors

/-- When half an error is expected, more than `t` are unlikely. -/
theorem pr_many_errors {η : ℝ} (low : Fintype.card ι * η ≤ 1 / 2) (t : ℕ) :
    ((bernoulliBits ι η).pr fun e => t < hammingNorm e) ≤ 1 / 2 ^ t := by
  have mean : ∑ _i : ι, (bernoulliBit η).pr (· ≠ 0) ≤ 1 / 2 := by
    rw [Noise.bernoulliBit_clamp, pr_bernoulliBit_ne_zero (le_max_left ..) (max_le zero_le_one (min_le_left ..)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact max_le (by norm_num) (low.trans' (by gcongr; exact min_le_right ..))
  have nonneg : 0 ≤ ∑ _i : ι, (bernoulliBit η).pr (· ≠ 0) := Finset.sum_nonneg fun _ _ => Law.pr_nonneg ..
  calc _ ≤ (∑ _i : ι, (bernoulliBit η).pr (· ≠ 0)) ^ (t + 1) / (t + 1).factorial :=
        Law.pr_le_card_le_pow_div_factorial (fun _ : ι => bernoulliBit η) .univ (fun _ b => b ≠ 0) (t + 1)
    _ ≤ (1 / 2) ^ (t + 1) / 1 := by gcongr; exact Nat.one_le_cast.2 (Nat.factorial_pos _)
    _ ≤ 1 / 2 ^ t := by rw [div_one, _root_.one_div_pow]; exact one_div_pow_le_one_div_pow_of_le one_le_two t.le_succ

/-- **LPN samples** give a uniform input with its exact final order. -/
theorem deal_batch (hτ : IsCut τ) (good : CancelsNoise τ t plan) (σ : Str N) {η : ℝ} (low : Fintype.card ι * η ≤ 1 / 2) :
    Close (2 / 2 ^ t) (plan.bind fun p => (batch ι η σ).map (deal τ p)) (law fun x => (x, shuffleAndCut τ N m σ x)) := by
  have h := Close.bind_of_bad (bernoulliBits ι η) (bad := fun e => t < hammingNorm e) (by positivity)
    fun e few => deal_few_errors hτ good σ (not_lt.1 few)
  rw [Law.bind_const, Law.bind_comm] at h
  exact h.mono (by linarith [pr_many_errors low t, show (2 : ℝ) / 2 ^ t = 1 / 2 ^ t + 1 / 2 ^ t by ring])

end SpnFromLpn.Reduction
