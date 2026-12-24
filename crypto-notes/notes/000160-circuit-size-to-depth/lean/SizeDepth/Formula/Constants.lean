import SizeDepth.Identity.Field

/-! The matrices of packing and unpacking, and the multiplication table, as explicit bits (equation (8.1)). -/

noncomputable section

namespace SizeDepth

open Complexity Finset

/-- `P[q, i]`, the bit `q` of `e_i`. -/
def packBit (u q i : ℕ) : Bool := if i = 0 then rootBit u q 0 else rootBit u q i ^^ rootBit u q (3 * u - i)

/-- Squaring `c` times multiplies the exponent of `ζ` by this number. -/
def doubling (u c : ℕ) : ℕ := 2 ^ c % (3 * u)

/-- The bit `p` of the term number `c` of the trace `U[i, q]`. -/
def unpackBit (u p i q c : ℕ) : Bool :=
  if i = 0 then rootBit u p (q * doubling u c)
  else rootBit u p ((u - i + q) * doubling u c) ^^ rootBit u p ((3 * u - (u - i) + q) * doubling u c)

/-- The constants of the field are the explicit bits above. -/
structure Packing.Explicit {u : ℕ} [NeZero u] (P : Packing u) : Prop where
  mul : ∀ p q r, P.bit p (P.β q * P.β r) = ofBit (rootBit u p (q + r))
  pack : ∀ q i, P.bit q (P.e i) = ofBit (packBit u q i)
  unpack : ∀ p i q, P.bit p (P.unpack i (P.β q)) = ∑ c ∈ range u, ofBit (unpackBit u p i q c)

theorem Packing.exists_explicit {u : ℕ} [NeZero u] {k : ℕ} (power : u = 3 ^ k) : ∃ P : Packing u, P.Explicit := by
  obtain ⟨E⟩ : Nonempty (TrinomialField u) := power ▸ inferInstance
  have xor : ∀ a b, (ofBit (a ^^ b) : F2) = ofBit a + ofBit b := by decide
  have square (η c) : (E.ζ ^ η) ^ 2 ^ c = E.ζ ^ (η * doubling u c) := by
    rw [doubling, mul_comm, pow_mul, E.pow_mod, pow_right_comm]
  refine ⟨E.packing, fun p q r => ?_, fun q i => ?_, fun p i q => ?_⟩
  · show E.β.repr (E.β q * E.β r) p = _
    rw [E.β_eq, E.β_eq, ← pow_add, E.repr_pow]
  · show E.β.repr (if i.val = 0 then 1 else E.symm i) q = _
    rw [packBit]
    split_ifs
    · rw [← pow_zero E.ζ, E.repr_pow]
    · rw [TrinomialField.symm, E.inv_pow_eq (by omega), map_add, Finsupp.add_apply, E.repr_pow, E.repr_pow, xor]
  · show E.β.coord p (∑ c ∈ range u, ((if i.val = 0 then 1 else E.symm (u - i)) * E.β q) ^ 2 ^ c) = _
    rw [map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [unpackBit, E.β_eq, Module.Basis.coord_apply]
    split_ifs
    · rw [one_mul, square, E.repr_pow]
    · rw [TrinomialField.symm, E.inv_pow_eq (by omega), add_mul, add_pow_char_pow, ← pow_add, ← pow_add, square, square,
        map_add, Finsupp.add_apply, E.repr_pow, E.repr_pow, xor]

end SizeDepth
