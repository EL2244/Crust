import AnyHardCode.Tactic.Efficient

/-! # Adding two counts

Give each hole `p` a different field element `α p`. If the moments `∑ c p * α p ^ m` of a vector `c` vanish for `m < j - 1`
but not for `m = j - 1`, then `c` has at least `j` nonzero entries. The moments are the coefficients of the rational function
`∑ c p / (ξ - α p)` at infinity, so multiplying two such functions adds the two counts. The product has double poles only
where both vectors are nonzero.

We allow each equation an error term. The errors will carry the alternative of a threshold formula, and take the place of
the dummy poles in the note `key-agreement-from-symmetric-actions`. -/

noncomputable section
namespace AnyHardCode
open Complexity

namespace Moments
open Finset
variable {K P : Type} [Field K] [Fintype K] [Coded K] [Fintype P] [Coded P] {i j : ℕ}

/-- The `m`-th moment of the entries at the holes. -/
@[efficient] def moment {K P : Type} [Field K] [Fintype K] [Coded K] [Fintype P] [Coded P] {j : ℕ} (α : P → K)
    (c : P ⊕ Fin j → K) (m : ℕ) : K := ∑ p, c (.inl p) * α p ^ m

/-- The same with its error term. -/
@[efficient] def corrected (α : P → K) (c : P ⊕ Fin j → K) (m : ℕ) : K :=
  moment α c m + ∑ a : Fin j, if a.1 = m then c (.inr a) else 0

/-- The value at `α p` of the rational function, without its pole there. -/
@[efficient] def regular {K P : Type} [Field K] [Fintype K] [Coded K] [Fintype P] [Coded P] {j : ℕ} (α : P → K)
    (c : P ⊕ Fin j → K) (p : P) : K := ∑ q, c (.inl q) * (α p - α q)⁻¹

/-- `c` is a sharing of `s` for the threshold `j`. -/
def Counts (α : P → K) (s : K) (c : P ⊕ Fin j → K) : Prop := ∀ m < j, corrected α c m = if m + 1 = j then s else 0

variable {α : P → K}

theorem moment_linear (a : K) (c c' : P ⊕ Fin j → K) (m : ℕ) :
    moment α (fun i => a * c i + c' i) m = a * moment α c m + moment α c' m := by
  simp only [moment, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem regular_linear (a : K) (c c' : P ⊕ Fin j → K) (p : P) :
    regular α (fun i => a * c i + c' i) p = a * regular α c p + regular α c' p := by
  simp only [regular, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem corrected_linear (a : K) (c c' : P ⊕ Fin j → K) (m : ℕ) :
    corrected α (fun i => a * c i + c' i) m = a * corrected α c m + corrected α c' m := by
  simp only [corrected, moment_linear, ← sum_filter, sum_add_distrib, ← mul_sum]
  ring

/-- A divided difference of `x^m`. -/
theorem divided_difference [DecidableEq K] (x y : K) (m : ℕ) : ∑ a ∈ range m, x ^ a * y ^ (m - 1 - a) =
    (x - y)⁻¹ * x ^ m + (y - x)⁻¹ * y ^ m + if x = y then m * x ^ (m - 1) else 0 := by
  split_ifs with same
  · simp [same, geom_sum₂_self]
  · rw [← neg_sub x y, inv_neg, ← mul_inv_cancel_right₀ (sub_ne_zero.2 same) (∑ a ∈ _, _), geom_sum₂_mul]
    ring

/-- **Partial fractions.** -/
theorem partial_fractions (injective : Function.Injective α) (c : P ⊕ Fin i → K) (c' : P ⊕ Fin j → K) (m : ℕ) :
    ∑ a ∈ range m, moment α c a * moment α c' (m - 1 - a) =
      ∑ p, (c (.inl p) * regular α c' p + regular α c p * c' (.inl p)) * α p ^ m +
        ∑ p, m * α p ^ (m - 1) * (c (.inl p) * c' (.inl p)) := by
  classical
  calc _ = ∑ p, ∑ q, c (.inl p) * c' (.inl q) * ∑ a ∈ range m, α p ^ a * α q ^ (m - 1 - a) := by
        simp only [moment, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => sum_comm.trans (sum_congr rfl fun q _ => ?_)
        exact (sum_congr rfl fun _ _ => by ring).trans (mul_sum ..).symm
    _ = _ := by
      simp only [divided_difference, mul_add, add_mul, sum_add_distrib, regular, mul_sum, sum_mul, injective.eq_iff]
      congr 1
      · congr 1
        · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        · exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      · exact sum_congr rfl fun _ _ => by simp [mul_comm]

/-- The orders of the zeros at infinity add. -/
theorem Counts.product {s s' : K} {c : P ⊕ Fin i → K} {c' : P ⊕ Fin j → K} (h : Counts α s c) (h' : Counts α s' c') (hi : 0 < i)
    (hj : 0 < j) {m : ℕ} (hm : m < i + j) :
    ∑ a ∈ range m, corrected α c a * corrected α c' (m - 1 - a) = if m + 1 = i + j then s * s' else 0 := by
  have term (a) (ha : a ∈ range m) :
      corrected α c a * corrected α c' (m - 1 - a) = if a = i - 1 then if m + 1 = i + j then s * s' else 0 else 0 := by
    have first := h a
    have second := h' (m - 1 - a)
    grind
  rw [sum_congr rfl term, sum_ite_eq']
  grind

/-- The coefficient that multiplies the error `a` of one factor in the moment `m` of a product. -/
@[efficient] def partner {K : Type} [Field K] [Fintype K] [Coded K] (M : ℕ → K) (a m : ℕ) : K :=
  if a < m then M (m - 1 - a) else 0

theorem errors_mul (ε : Fin j → K) (M : ℕ → K) (m : ℕ) :
    ∑ a ∈ range m, (∑ b : Fin j, if b.1 = a then ε b else 0) * M (m - 1 - a) = ∑ b, ε b * partner M b.1 m := by
  simp only [sum_mul]
  rw [sum_comm]
  simp [partner]

/-- **The product of two sharings is a sharing for the sum of their thresholds.** -/
theorem Counts.mul (injective : Function.Injective α) {s s' : K} {c : P ⊕ Fin i → K} {c' : P ⊕ Fin j → K}
    {c'' : P ⊕ Fin (i + j) → K} (h : Counts α s c) (h' : Counts α s' c') (hi : 0 < i) (hj : 0 < j)
    (holes : ∀ p, c'' (.inl p) = c (.inl p) * regular α c' p + regular α c p * c' (.inl p))
    (errors : ∀ m, c'' (.inr m) = ∑ p, m.1 * α p ^ (m.1 - 1) * (c (.inl p) * c' (.inl p)) +
      (∑ a, c (.inr a) * partner (corrected α c') a.1 m.1 + ∑ b, partner (moment α c) b.1 m.1 * c' (.inr b))) :
    Counts α (s * s') c'' := fun m hm => by
  rw [← h.product h' hi hj hm, corrected, Fintype.sum_eq_single ⟨m, hm⟩ fun a ne => ite_eq_right (Fin.val_ne_of_ne ne), ite_eq_left rfl,
    errors, moment, ← add_assoc]
  simp only [holes, mul_comm _ (c' (.inr _))]
  rw [← partial_fractions injective, ← errors_mul, ← errors_mul,
    ← sum_range_reflect (fun a => (∑ b : Fin j, if b.1 = a then c' (.inr b) else 0) * moment α c (m - 1 - a)),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [show m - 1 - (m - 1 - a) = a by have := mem_range.1 ha; omega, corrected, corrected]
  ring

end Moments

end AnyHardCode
