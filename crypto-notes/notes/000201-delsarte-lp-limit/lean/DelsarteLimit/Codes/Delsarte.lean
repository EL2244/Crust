import DelsarteLimit.Definitions
import Shared.Algebra.Codes.Krawtchouk

/-! # The distance distribution of a code is feasible (Section 1.1) -/

open Finset Polynomial

namespace DelsarteLimit

variable {N : ℕ} {code : Finset (Fin N → Bool)}

theorem hammingDist_le_length (x y : Fin N → Bool) : hammingDist x y ≤ N := by
  simpa using hammingDist_le_card_fintype (x := x) (y := y)

theorem sum_card_pairs_smul {M : Type*} [AddCommMonoid M] (code : Finset (Fin N → Bool)) (f : ℕ → M) :
    ∑ w ∈ range (N + 1), #{pair ∈ code ×ˢ code | hammingDist pair.1 pair.2 = w} • f w =
      ∑ x ∈ code, ∑ y ∈ code, f (hammingDist x y) := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to' (s := code ×ˢ code)
    fun p _ => mem_range_succ_iff.2 (hammingDist_le_length p.1 p.2)]
  simp only [sum_const]

/-- A sum against the distance distribution is a sum over pairs of codewords. -/
theorem sum_distanceDistribution_mul (code : Finset (Fin N → Bool)) (f : ℕ → ℝ) :
    ∑ w ∈ range (N + 1), distanceDistribution code w * f w =
      (∑ x ∈ code, ∑ y ∈ code, f (hammingDist x y)) / #code := by
  rw [← sum_card_pairs_smul, sum_div]
  exact sum_congr rfl fun w _ => by rw [distanceDistribution, nsmul_eq_mul]; ring

theorem distanceDistribution_nonneg (code : Finset (Fin N → Bool)) (w : ℕ) : 0 ≤ distanceDistribution code w := by
  unfold distanceDistribution
  positivity

theorem size_distanceDistribution (code : Finset (Fin N → Bool)) : size N (distanceDistribution code) = #code := by
  simpa [size] using sum_distanceDistribution_mul code fun _ => 1

/-- Delsarte's inequalities: each dual entry of a code is a sum of squares. -/
theorem feasible_distanceDistribution (h : code.Nonempty) : Feasible N (distanceDistribution code) where
  zero := by simp [distanceDistribution, ← diag_eq_filter, h.ne_empty]
  nonneg := distanceDistribution_nonneg code
  dual_nonneg j := by
    rw [dual, size_distanceDistribution, sum_distanceDistribution_mul]
    refine div_nonneg (div_nonneg ?_ (by positivity)) (by positivity)
    -- The shared library proves this for words over `ZMod 2`.
    let bit (b : Bool) : ZMod 2 := if b then 1 else 0
    have inj : Function.Injective bit := by decide
    have inj' : Set.InjOn (fun (x : Fin N → Bool) l => bit (x l)) code :=
      fun x _ y _ e => funext fun l => inj (congrFun e l)
    have := Code.delsarte (code.image fun x l => bit (x l)) j
    simp only [sum_image inj'] at this
    refine this.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
    rw [hammingDist_comp (fun _ => bit) fun _ => inj, Code.krawtchouk_eq_coeff, Fintype.card_fin, mul_comm]

theorem hasDistance_distanceDistribution {d : ℝ} (h : Code.DistanceAtLeast (code : Set (Fin N → Bool)) d) :
    HasDistance (distanceDistribution code) d := by
  intro w pos lt
  rw [distanceDistribution, filter_eq_empty_iff.2, card_empty, Nat.cast_zero, zero_div]
  rintro ⟨x, y⟩ hp rfl
  exact absurd (h x (mem_product.1 hp).1 y (mem_product.1 hp).2 (hammingDist_pos.1 pos)) (not_le.2 lt)

end DelsarteLimit
