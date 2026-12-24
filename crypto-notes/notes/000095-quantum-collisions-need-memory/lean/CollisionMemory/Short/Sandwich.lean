import CollisionMemory.Short.Forms
import CollisionMemory.Short.Rates
import CollisionMemory.Short.Square

/-!
# An invariant norm between two weighted norms

weighted norm ≤ high real rate at `j` ≤ low real rate at `j` ≤ slightly more weighted norm.

The outer inequalities come from the perfect square and the middle one from `rate_comparison`. A query at `j` is unitary for
the norms in the middle.
-/

noncomputable section
namespace CollisionMemory.Short
open Finset ComplexConjugate
variable {X Γ : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] (c : Clusters Γ)

/-- The inner products of the characters, given the exponent for the clusters with one value. -/
def kernel (e : Finset X → Finset X → ℂ) (a' a : X → Γ) : ℂ :=
  c.prior (a' ⊓ a) * Complex.exp (∑ y, c.rate y * e (exposed a' y) (exposed a y))

theorem kernel_le {e e' : Finset X → Finset X → ℂ} (h : IsLogGram e) (b : ℝ)
    (le : IsGram fun A' A => e' A' A + b - e A' A) :
    kernel c e ≼ fun a' a => Real.exp ((∑ y, c.rate y) * b) * kernel c e' a' a := by
  have exponents := (IsLogGram.sum (fun y => h.comp fun a : X → Γ => exposed a y) c.rate_nonneg).exp_le
    (K' := fun a' a => ∑ y, c.rate y * e' (exposed a' y) (exposed a y)) ((∑ y, c.rate y) * b)
    ((IsGram.sum univ fun y _ => (le.comp fun a : X → Γ => exposed a y).smul (c.rate_nonneg y)).congr fun a' a => by
      push_cast
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul])
  exact (c.isGram_prior.mul exponents).congr fun a' a => by simp only [kernel]; ring

theorem invariantAt_realAt (θ : ℂ) (j : X) (r : ℝ) (κ : ℂ) (p : ℝ) : InvariantAt j (kernel c (realAt θ j r κ p)) := by
  intro z a' a
  have only_j (y : Γ) (A : Finset X) : (exposed (Function.update highest j z) y ∪ A).erase j = A.erase j := by
    ext i
    by_cases h : i = j
    · simp [h]
    · simp [exposed, h, not_lt.2 (le_highest y i)]
  simp only [kernel, realAt, exposed_inf, only_j, mem_union, inf_assoc, inf_left_comm a', or_assoc,
    or_left_comm (a := j ∈ exposed a' _)]

theorem kernel_rates (θ : ℂ) (j : X) {r low high : ℝ} (κ : ℂ) (pos : 0 < low) (le : low ≤ high) (le_r : high ≤ r) :
    kernel c (realAt θ j r κ high) ≼ fun a' a => (high / low : ℝ) * kernel c (realAt θ j r κ low) a' a := by
  have compare := rate_comparison
    (fun y => ((isGram_miss₂ θ).comp fun a : X → Γ => (exposed a y).erase j).smul (c.rate_nonneg y))
    (fun a => a j) pos le le_r univ
  have split (p : ℝ) (a' a : X → Γ) : ∑ y, c.rate y * realAt θ j r κ p (exposed a' y) (exposed a y) =
      conj (∑ y, c.rate y * side θ r κ ((exposed a' y).erase j)) + ∑ y, c.rate y * side θ r κ ((exposed a y).erase j) +
        ∑ y, (if y ≤ a' j ∧ y ≤ a j then r else r - p : ℝ) *
          (c.rate y * miss₂ (conj θ) θ ((exposed a' y).erase j) ((exposed a y).erase j)) := by
    have hidden (a : X → Γ) (y : Γ) : j ∉ exposed a y ↔ y ≤ a j := by simp [exposed]
    simp only [map_sum, map_mul, Complex.conj_ofReal, ← sum_add_distrib, realAt_eq, hidden]
    exact sum_congr rfl fun y _ => by ring
  refine ((c.isGram_prior.mul (IsGram.rankOne fun a : X → Γ =>
    Complex.exp (∑ y, c.rate y * side θ r κ ((exposed a y).erase j)))).mul compare).congr fun a' a => ?_
  simp only [kernel, split, Complex.exp_add, Complex.exp_conj]
  ring

theorem Step.sandwich {θ κ κ' : ℂ} {r r' cost : ℝ} (h : Step θ r κ r' κ' cost) (total : ∑ y, c.rate y ≤ 0.1825) :
    ∃ C, 0 ≤ C ∧ C ≤ Real.exp cost ∧ Sandwich (X := X) (kernel c (weighted θ r κ)) (kernel c (weighted θ r' κ')) C := by
  obtain ⟨low, high, pos, le, le_r, gap_pos, gap_neg, r_le, κ_eq, cost_le⟩ := h
  have high_pos := pos.trans_le le
  have le_new : high ≤ newR θ r high := le_r.trans (le_add_of_nonneg_right (by positivity))
  have neg_pos := neg_pos.2 gap_neg
  refine ⟨Real.exp ((∑ y, c.rate y) * (‖drift θ κ high‖ ^ 2 / gap θ r high)) *
    (high / low * Real.exp ((∑ y, c.rate y) * (‖drift θ κ' low‖ ^ 2 / -gap θ r' low))), by positivity, ?_,
    fun j => ⟨_, _, _, invariantAt_realAt c θ j (newR θ r high) (newκ θ r κ high) high, (Real.exp_pos _).le, rfl, ?_, ?_⟩⟩
  · refine le_trans ?_ (Real.exp_le_exp.2 cost_le)
    rw [mul_add, Real.exp_add, Real.exp_add, mul_left_comm]
    have : high / low ≤ Real.exp (high / low - 1) := by linarith [Real.add_one_le_exp (high / low - 1)]
    gcongr
  · refine kernel_le c (isLogGram_weighted θ (by linarith) κ) _
      (((perfect_square θ j gap_pos.ne' κ).smul (inv_pos.2 gap_pos).le).congr fun A' A => ?_)
    have := Complex.ofReal_ne_zero.2 gap_pos.ne'
    push_cast
    field_simp
    ring
  · have last := kernel_le c (e' := weighted θ r' κ') (isLogGram_realAt θ j pos.le (le.trans le_new) (newκ θ r κ high))
      (‖drift θ κ' low‖ ^ 2 / -gap θ r' low)
      ((((perfect_square θ j gap_neg.ne κ').smul (inv_pos.2 neg_pos).le).add
        (realAt_mono θ j r_le (newκ θ r κ high) low)).congr fun A' A => by
          have := Complex.ofReal_ne_zero.2 gap_neg.ne
          rw [κ_eq]
          push_cast
          field_simp
          ring)
    refine (IsGram.add (kernel_rates c θ j (newκ θ r κ high) pos le le_new)
      (IsGram.smul last (div_pos high_pos pos).le)).congr fun a' a => ?_
    simp only [Complex.ofReal_mul]
    ring

end CollisionMemory.Short
