import RangeAvoidance.Checksums.Translates
import RangeAvoidance.Fields.Field
import Shared.Algebra.Fields.Trace

/-!
# One pseudorandom set of each size

The set of size `4 ^ r` consists of the prefixes of the strings `(ξ, ζ, ζ ξ, ζ ξ², …)`, for `ξ` and `ζ` in the field of `2 ^ r`
elements (Definition 8.6). The paper does not write `ξ` in front. Doing so makes the size exactly `4 ^ r`, and lets us test
membership without dividing.
-/

noncomputable section

namespace RangeAvoidance.Checksum

open Complexity Finset Polynomial

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra F2 F]

theorem sum_bitSign_trace (η : F) :
    ∑ x : F, bitSign (Algebra.trace F2 F (η * x)) = if η = 0 then (Fintype.card F : ℝ) else 0 := by
  split
  · next zero => simp [zero, bitSign_zero]
  · next ne =>
    obtain ⟨b, hb⟩ := FiniteField.exists_trace_mul_eq F2 ne 1
    have shift := Equiv.sum_comp (Equiv.addRight b) fun x => bitSign (Algebra.trace F2 F (η * x))
    simp only [Equiv.coe_addRight, mul_add, map_add, hb, bitSign_add, bitSign_one, ← sum_mul] at shift
    linarith

/-- A linear test of `(ζ, ζ ξ, ζ ξ², …)` has the form `Tr (P(ξ) ζ)`. It is balanced as `ζ` varies, unless `ξ` is one of the few
roots of `P`. -/
theorem powering_sum_le {h : ℕ} (L : ℕ → F →ₗ[F2] F2) (nonzero : ∃ t ≤ h, ∃ x, L t x ≠ 0) :
    |∑ ξ : F, ∑ ζ : F, bitSign (∑ t ∈ range h, L (t + 1) (ζ * ξ ^ t) + L 0 ξ)| ≤ h * Fintype.card F := by
  choose η hη using fun t => FiniteField.exists_forall_eq_trace_mul (L t)
  let P : Polynomial F := ∑ t ∈ range h, C (η (t + 1)) * X ^ t
  have test (ξ ζ : F) : ∑ t ∈ range h, L (t + 1) (ζ * ξ ^ t) = Algebra.trace F2 F (P.eval ξ * ζ) := by
    rw [eval_finsetSum, Finset.sum_mul, map_sum]
    exact sum_congr rfl fun t _ => by rw [hη, eval_mul, eval_C, eval_pow, eval_X, mul_assoc, mul_comm ζ]
  simp only [test, bitSign_add, ← Finset.sum_mul, sum_bitSign_trace]
  by_cases zero : P = 0
  · have ne : η 0 ≠ 0 := by
      obtain ⟨t, le, x, ne⟩ := nonzero
      have ne : η t ≠ 0 := fun eq => ne (by simp [hη, eq])
      cases t with
      | zero => exact ne
      | succ t => exact absurd (by simpa [P, finsetSum_coeff, Nat.lt_of_succ_le le] using congrArg (coeff · t) zero) ne
    simp only [zero, eval_zero, ← Finset.mul_sum, hη, sum_bitSign_trace, ite_eq_right ne, mul_zero, abs_zero]
    positivity
  · have degree : P.natDegree ≤ h :=
      natDegree_sum_le_of_forall_le _ _ fun t ht => (natDegree_C_mul_X_pow_le _ _).trans (mem_range.1 ht).le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_bitSign, mul_one, apply_ite abs, abs_zero, Nat.abs_cast]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
    exact (card_filter_eval_eq_zero_le zero _).trans degree

end Field

variable {h r : ℕ}

/-- The first `h` bits of `(ξ, ζ, ζ ξ, ζ ξ², …)`. -/
def powers (h : ℕ) {f : Modulus r} (ξ ζ : GF f) : Str h :=
  fun i => orZero (Residue.bits (if i.val / r = 0 then ξ else ζ * ξ ^ (i.val / r - 1))) (i.val % r)

/-- The strings of this form. Their first `2 r` bits are `ξ` and `ζ`. -/
def powering (h : ℕ) (f : Modulus r) : Finset (Str h) :=
  {a | powers h (Residue.ofBits f.1 (slot r r a 0)) (Residue.ofBits f.1 (slot r r a 1)) = a}

theorem sum_powering (f : Modulus r) (room : 2 * r ≤ h) (ψ : Str h → ℝ) :
    ∑ a ∈ powering h f, ψ a = ∑ ξ : GF f, ∑ ζ : GF f, ψ (powers h ξ ζ) := by
  have slots (ξ ζ : GF f) (k : ℕ) (hk : r * (k + 1) ≤ h) :
      slot r r (powers h ξ ζ) k = Residue.bits (if k = 0 then ξ else ζ * ξ ^ (k - 1)) :=
    slot_sideBySide (fun t => Residue.bits (if t = 0 then ξ else ζ * ξ ^ (t - 1))) le_rfl hk
  have first (ξ ζ : GF f) := slots ξ ζ 0 (by omega)
  have second (ξ ζ : GF f) := slots ξ ζ 1 (by omega)
  rw [← Fintype.sum_prod_type']
  exact (sum_nbij' (fun x : GF f × GF f => powers h x.1 x.2)
    (fun a => (Residue.ofBits f.1 (slot r r a 0), Residue.ofBits f.1 (slot r r a 1)))
    (by simp [powering, first, second]) (by simp) (by simp [first, second]) (by simp [powering]) fun _ _ => rfl).symm

theorem card_powering (f : Modulus r) (room : 2 * r ≤ h) : (#(powering h f) : ℝ) = 2 ^ (2 * r) := by
  simpa [Residue.card, two_mul, pow_add] using sum_powering f room fun _ => 1

theorem pseudorandom_powering (f : Modulus r) (room : 2 * r ≤ h) : Pseudorandom (h ^ 2) (powering h f) := by
  intro y hy
  -- The part of the test `y` that looks at the field element number `t`.
  let part (t : ℕ) (x : GF f) : F2 := ∑ i : Fin h with i.val / r = t, y i * orZero (Residue.bits x) (i.val % r)
  have additive (t : ℕ) (x x' : GF f) : part t (x + x') = part t x + part t x' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp [orZero, Residue.bits_add, Nat.mod_lt _ f.pos, mul_add]
  have split (ξ ζ : GF f) : y ⬝ᵥ powers h ξ ζ = ∑ t ∈ range (h + 1), part t (if t = 0 then ξ else ζ * ξ ^ (t - 1)) := by
    rw [dotProduct, ← sum_fiberwise_of_maps_to (g := fun i : Fin h => i.val / r) (t := range (h + 1))
      fun i _ => mem_range.2 (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans i.2.le))]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i hi => by rw [powers, (mem_filter.1 hi).2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have nonzero : part (i.val / r) (Residue.ofBits f.1 fun j => if j.val = i.val % r then 1 else 0) = y i := by
    refine (sum_eq_single_of_mem i (by simp) fun j hj ne => ?_).trans (by simp [orZero, Nat.mod_lt _ f.pos])
    have : j.val % r ≠ i.val % r := fun eq => ne (Fin.ext (by
      rw [← Nat.div_add_mod j.val r, (mem_filter.1 hj).2, eq, Nat.div_add_mod]))
    simp [orZero, this]
  have bound := powering_sum_le (h := h) (fun t => F2.linearMap (AddMonoidHom.mk' (part t) (additive t)))
    ⟨i.val / r, (Nat.div_le_self ..).trans i.2.le, _, nonzero.trans_ne hi⟩
  rw [sum_powering f room, card_powering f room, ← sq_abs, pow_mul', ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simpa [split, sum_range_succ', Residue.card, F2.linearMap_apply] using bound

/-- The set at the scale `r`. It has `4 ^ (r + 1)` positions, or all of them. -/
def scale (fields : Moduli (h + 8)) (r : ℕ) : Finset (Str h) :=
  if room : 2 * (r + 1) ≤ h then powering h (fields ⟨r, by omega⟩) else univ

theorem density_scale (fields : Moduli (h + 8)) (r : ℕ) : (#(scale fields r) / 2 ^ h : ℝ) = 1 / 2 ^ (h - 2 * (r + 1)) := by
  rw [div_eq_div_iff (by positivity) (by positivity), scale, one_mul]
  split
  · next room => rw [card_powering _ room, ← pow_add, Nat.add_sub_cancel' room]
  · next full => simp [Nat.sub_eq_zero_of_le (not_le.1 full).le]

theorem pseudorandom_scale (fields : Moduli (h + 8)) (r : ℕ) : Pseudorandom (h ^ 2) (scale fields r) := by
  unfold scale
  split
  · next room => exact pseudorandom_powering _ room
  · exact pseudorandom_univ (by positivity)

theorem scale_last (fields : Moduli (h + 8)) : scale fields h = univ := dite_eq_right (by omega)

theorem pdec_mem_powering {α : Type} {e : α → Tree} {h r : α → ℕ} {f : ∀ p, Modulus (r p)} {a : ∀ p, Str (h p)}
    (hh : PTime e h) (hr : PTime e r) (hf : PTime e f) (ha : PTime e a) : PDec e fun p => a p ∈ powering (h p) (f p) := by
  simp only [powering, mem_filter, mem_univ, true_and]
  unfold powers slot
  ptime <;> exact pmul_residue hf.subtypeVal

theorem pdec_mem_scale {α : Type} {e : α → Tree} {h r : α → ℕ} {fields : ∀ p, Moduli (h p + 8)} {a : ∀ p, Str (h p)}
    (hh : PTime e h) (hfields : PTime e fields) (hr : PTime e r) (ha : PTime e a) :
    PDec e fun p => a p ∈ scale (fields p) (r p) := by
  refine (PDec.dimp (p := fun p => 2 * (r p + 1) ≤ h p) (q := fun p _ => a p ∈ powering (h p) (fields p ⟨r p, by omega⟩))
    (by ptime) (pdec_mem_powering hh.restrict hr.restrict.succ
      (PTime.app (fun p : {p // 2 * (r p + 1) ≤ h p} => fields p.1) (fun p => ⟨r p.1, by have := p.2; omega⟩)
        hfields.restrict hr.restrict) ha.restrict)).congr fun p => ?_
  unfold scale
  split <;> simp [*]

end RangeAvoidance.Checksum
