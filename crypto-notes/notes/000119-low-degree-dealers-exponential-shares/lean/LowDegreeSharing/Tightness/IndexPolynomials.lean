import LowDegreeSharing.Tightness.Encodings

/-!
# Where the exponents 1/2 and 1/3 come from

Arrange a database as a square (`d = 1`) or a cube (`d = 2`). Take one variable for each row and column of the square, or
for each plane of the cube, so that an index points to `d + 1` of them. We attach a polynomial of degree `d` to each
variable, in such a way that adding `s` to the variables at an index changes the sum of their polynomials by `s` times the
entry there.

This is the identity behind the protocols of Gay, Kerenidis and Wee and of Liu, Vaikuntanathan and Wee.
-/

namespace LowDegreeSharing

open Finset

variable {d : ℕ} {T : Type} [DecidableEq T]

/-- There is a variable for each value of each coordinate. Add `s` to those that the index `i` points to. -/
def shift (i : Fin (d + 1) → T) (s : Bit) (b : Fin (d + 1) × T → Bit) : Fin (d + 1) × T → Bit :=
  fun p => b p + if p.2 = i p.1 then s else 0

theorem shift_shift (i : Fin (d + 1) → T) (s s' : Bit) (b : Fin (d + 1) × T → Bit) :
    shift i s' (shift i (s - s') b) = shift i s b := by
  ext p
  simp only [shift]
  split_ifs <;> ring

/-- Shift the variables, and adjust some masks by an amount that depends on the variables. No information is lost. -/
theorem shift_masks_injective {K : Type} (i : Fin (d + 1) → T) (s : Bit) (adjust : (Fin (d + 1) × T → Bit) → K → Bit) :
    Function.Injective fun r : Fin (d + 1) × T ⊕ K → Bit =>
      Sum.elim (shift i s (r ∘ .inl)) (r ∘ .inr + adjust (r ∘ .inl)) := by
  intro r r' same
  have left : r ∘ .inl = r' ∘ .inl := funext fun p => add_right_cancel (congrFun same (.inl p))
  ext (p | k)
  · exact congrFun left p
  · simpa [left] using congrFun same (.inr k)

/-- Polynomials of degree `d`, one for each value of each coordinate, that detect a shift exactly where `D` is 1. -/
structure IndexPolynomials (D : (Fin (d + 1) → T) → Bit) where
  poly : Fin (d + 1) → T → (Fin (d + 1) × T → Bit) → Bit
  degree : ∀ h j, HasDegreeLE (poly h j) d
  sum_shift : ∀ i s b, ∑ h, poly h (i h) (shift i s b) = ∑ h, poly h (i h) b + s * D i

variable [Fintype T]

theorem sum_mul_shift (c : T → Bit) (i : Fin (d + 1) → T) (s : Bit) (b : Fin (d + 1) × T → Bit) (h : Fin (d + 1)) :
    ∑ k, c k * shift i s b (h, k) = ∑ k, c k * b (h, k) + s * c (i h) := by
  simp [shift, mul_add, sum_add_distrib, mul_comm s]

/-- For a square: the product of a row with the variables of the columns. -/
def IndexPolynomials.linear (D : (Fin 2 → T) → Bit) : IndexPolynomials (d := 1) D where
  poly := ![fun j b => ∑ k, D ![j, k] * b (1, k), fun _ _ => 0]
  degree
    | 0, _ => .sum fun _ _ => (hasDegreeLE_apply _).const_mul _
    | 1, _ => .const 0
  sum_shift i s b := by
    have : ![i 0, i 1] = i := funext fun | 0 | 1 => rfl
    simp [Fin.sum_univ_succ, sum_mul_shift, this]

/-- For a cube: the bilinear form of a plane. Each mixed term occurs in two of the three planes, and so cancels. -/
def IndexPolynomials.quadratic (D : (Fin 3 → T) → Bit) : IndexPolynomials (d := 2) D :=
  let form (M : T → T → Bit) (h h' : Fin 3) (b : Fin 3 × T → Bit) := ∑ k, (∑ l, M k l * b (h', l)) * b (h, k)
  have degree (M h h') : HasDegreeLE (form M h h') 2 :=
    .sum fun _ _ => .mul (d := 1) (.sum fun _ _ => (hasDegreeLE_apply _).const_mul _) (hasDegreeLE_apply _)
  have expand (M h h' i s b) : form M h h' (shift i s b) = form M h h' b + s * ∑ k, M k (i h') * b (h, k) +
      s * (∑ l, M (i h) l * b (h', l) + s * M (i h) (i h')) := by
    simp only [form, sum_mul_shift]
    simp only [add_mul, sum_add_distrib, mul_assoc, mul_sum]
  { poly := ![fun j => form (D ![j, ·, ·]) 1 2, fun j => form (D ![·, j, ·]) 0 2, fun j => form (D ![·, ·, j]) 0 1]
    degree := fun | 0, _ | 1, _ | 2, _ => degree _ _ _
    sum_shift i s b := by
      have : ![i 0, i 1, i 2] = i := funext fun | 0 | 1 | 2 => rfl
      have cancel : ∀ s x y z e : Bit,
        s * y + s * (z + s * e) + (s * x + s * (z + s * e)) + (s * x + s * (y + s * e)) = s * e := by decide
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      show form _ 1 2 _ + form _ 0 2 _ + form _ 0 1 _ = form _ 1 2 _ + form _ 0 2 _ + form _ 0 1 _ + _
      simp only [expand, this]
      linear_combination cancel s (∑ k, D ![k, i 1, i 2] * b (0, k)) (∑ k, D ![i 0, k, i 2] * b (1, k))
        (∑ k, D ![i 0, i 1, k] * b (2, k)) (D i) }

theorem IndexPolynomials.nonempty (hd : d = 1 ∨ d = 2) (D : (Fin (d + 1) → T) → Bit) : Nonempty (IndexPolynomials D) := by
  rcases hd with rfl | rfl
  exacts [⟨.linear D⟩, ⟨.quadratic D⟩]

end LowDegreeSharing
