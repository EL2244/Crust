import RigidMatrices.AlmostLinear.Moderate
import RigidMatrices.Hadamard
import RigidMatrices.Universal.BitSystem

/-!
# One matrix that vanishes exactly for solutions

The differences of the two sides of all constraints are squared, entry by entry, and added. On matrices of zeros and
ones this *error* is small, so it is zero as soon as a high power of `p` divides it.

A description is correct only modulo `p`, but a polynomial applied to each entry makes it correct modulo `p ^ k`. The
paper iterates `3 x² - 2 x³`. We use `1 - (1 - x ^ k) ^ k`, which needs no iteration.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {R : Type} [CommRing R] {p μ ν w : ℕ}

/-- The matrix of all ones. -/
def ones (ν : ℕ) (R : Type) [One R] : Square (2 ^ ν) R := .of fun _ _ => 1

/-! ## The error -/

section

variable (e : BitConstraints μ ν w) (X : Fin w → BitVec μ → Square (2 ^ ν) R) (l : BitVec μ)

/-- The difference of the two sides of the NAND constraint, in member `l` of the stacks. -/
def nandError : Square (2 ^ ν) R :=
  X e.nand l + X e.first l ⊙ (X e.second (l ^^^ e.offset.1)).submatrix (· ^^^ e.offset.2.1) (· ^^^ e.offset.2.2) -
    ones ν R

/-- The same for the product constraint. -/
def productError : Square (2 ^ ν) R := ∑ t : Fin (ν + 1), (2 ^ t.val : R) • X (e.digit t) l - X e.left l * X e.right l

/-- The same for the input constraint. The top matrix of an input is left out, since the verifier unpacks it. -/
def inputError : Square (2 ^ ν) R := keep (fun _ => l ≠ 0) * X e.input l

/-- The sum of the entrywise squares of all differences. -/
def error (s : BitSystem μ ν w) (X : Fin w → BitVec μ → Square (2 ^ ν) R) : Square (2 ^ ν) R :=
  ∑ i, ∑ l : Fin (2 ^ μ), ((nandError (s i) X (.ofNatLT l l.2)).map (· ^ 2) +
    (productError (s i) X (.ofNatLT l l.2)).map (· ^ 2) + (inputError (s i) X (.ofNatLT l l.2)).map (· ^ 2))

end

/-- The oracle can compute the error. -/
@[checkable] theorem polyAccessible_error {Γ : Type} [Context Γ] {μ w : Γ → ℕ}
    {s : ∀ γ, BitSystem (μ γ) (logOrder γ) (w γ)} {X : ∀ γ, Fin (w γ) → BitVec (μ γ) → IntMatrix (logOrder γ)}
    (hs : PolyAccessible s) (hX : PolyAccessible X) (hμ : PolyAccessible μ) (low : Logarithmic μ)
    (hw : PolyAccessible w) (narrow : PolySize w) : PolyAccessible fun γ => error (s γ) (X γ) := by
  checkable [hadamard]

/-- The error is a polynomial in the entries, so it can be computed modulo any number. -/
theorem cast_error (s : BitSystem μ ν w) (X : Fin w → BitVec μ → IntMatrix ν) (u v) :
    ((error s X u v : ℤ) : R) = error s (fun a l => (X a l).map Int.cast) u v := by
  simp only [error, nandError, productError, inputError, keep, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, map_apply, diagonal_mul, hadamard, of_apply, submatrix_apply, ones, smul_eq_mul]
  simp only [Matrix.mul_apply, map_apply]
  push_cast
  rfl

/-! ## The error on zeros and ones -/

/-- Stacks of bits, as integer matrices. -/
def asNumbers (X : Fin w → Stack μ ν) (a : Fin w) (l : BitVec μ) : IntMatrix ν := .of fun u v => (X a (l, u, v)).toNat

section

variable {e : BitConstraints μ ν w} {s : BitSystem μ ν w} {X : Fin w → Stack μ ν} {l : BitVec μ} {u v : Fin (2 ^ ν)}

theorem nandError_eq_zero_iff : nandError e (asNumbers X) l u v = 0 ↔
    X e.nand (l, u, v) = Stack.nand e.offset (X e.first) (X e.second) (l, u, v) := by
  have table (x y z : Bool) : (z.toNat : ℤ) + x.toNat * y.toNat - 1 = 0 ↔ z = !(x && y) := by
    cases x <;> cases y <;> cases z <;> simp
  exact table ..

theorem productError_eq_zero_iff : productError e (asNumbers X) l u v = 0 ↔
    Stack.ofDigits (fun t => X (e.digit t)) (l, u, v) =
      ∑ t, (X e.left (l, u, t)).toNat * (X e.right (l, t, v)).toNat := by
  rw [productError, Matrix.sub_apply, sub_eq_zero, ← Nat.cast_inj (R := ℤ)]
  simp only [Stack.ofDigits, asNumbers, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem inputError_eq_zero_iff : inputError e (asNumbers X) l u v = 0 ↔ (l ≠ 0 → X e.input (l, u, v) = false) := by
  rw [inputError, keep, diagonal_mul]
  split_ifs <;> simp_all [asNumbers]

theorem error_eq_zero_iff {X : Fin w → BitVec μ → IntMatrix ν} : error s X u v = 0 ↔
    ∀ i l, nandError (s i) X l u v = 0 ∧ productError (s i) X l u v = 0 ∧ inputError (s i) X l u v = 0 := by
  have squares {ι κ : Type} [Fintype ι] [Fintype κ] (f g h : ι → κ → ℤ) :
      ∑ i, ∑ l, (f i l ^ 2 + g i l ^ 2 + h i l ^ 2) = 0 ↔ ∀ i l, f i l = 0 ∧ g i l = 0 ∧ h i l = 0 := by
    simp (disch := intros; positivity) [sum_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg, and_assoc]
  simp only [error, Matrix.sum_apply, Matrix.add_apply, map_apply, squares, BitVec.forall_ofNatLT]

theorem eq_single_iff {X : Stack μ ν} {M : BitMatrix ν} :
    X = .single M ↔ (∀ l u v, l ≠ 0 → X (l, u, v) = false) ∧ ∀ u v, X (0, u, v) = M u v := by
  refine ⟨by rintro rfl; simp +contextual [Stack.single], fun ⟨below, top⟩ => funext fun ⟨l, u, v⟩ => ?_⟩
  by_cases zero : l = 0
  · simpa [Stack.single, zero] using top u v
  · rw [below l u v zero, Stack.single, decide_eq_false zero, Bool.false_and]

/-- Bits solve the system exactly if the error vanishes and the top matrices of the inputs are right. -/
theorem holds_iff : (∀ i, (s i).Hold 0 X) ↔
    (∀ u v, error s (asNumbers X) u v = 0) ∧ ∀ i u v, X (s i).input (0, u, v) = (s i).value u v := by
  simp only [error_eq_zero_iff, nandError_eq_zero_iff, productError_eq_zero_iff, inputError_eq_zero_iff]
  refine ⟨fun h => ⟨fun u v i l => ?_, fun i => (eq_single_iff.1 (h i).input).2⟩, fun ⟨zero, top⟩ i => ?_⟩
  · exact ⟨congrFun (h i).nand _, by simpa [Nat.ModEq] using (h i).product l u v, (eq_single_iff.1 (h i).input).1 l u v⟩
  · exact ⟨funext fun x => (zero _ _ i x.1).1, fun l u v => congrArg (· % 0) (zero u v i l).2.1,
      eq_single_iff.2 ⟨fun l u v => (zero u v i l).2.2, top i⟩⟩

end

/-- On zeros and ones, the error has polylog(N) bits. -/
theorem moderate_error {Γ : Type} [Context Γ] {μ w : Γ → ℕ} (s : ∀ γ, BitSystem (μ γ) (logOrder γ) (w γ))
    (X : ∀ γ, Fin (w γ) → Stack (μ γ) (logOrder γ)) (low : Logarithmic μ := by checkable)
    (narrow : PolySize w := by checkable) : Moderate fun γ => error (s γ) (asNumbers (X γ)) := by
  refine .sum (.sum (.add (.add (.power ?_ .const) (.power ?_ .const)) (.power ?_ .const)))
  · exact .sub (.add .of_bits (.hadamard .of_bits .of_bits)) (.of_bits fun _ _ _ => ⟨true, rfl⟩)
  · exact .sub (.sum (.shift .of_bits (by checkable))) (.mul .of_bits .of_bits)
  · refine .mul (.of_bits fun _ u v => ?_) .of_bits
    rw [keep, diagonal_apply]
    split_ifs <;> simp

/-! ## Modulus amplification -/

/-- The entrywise polynomial `1 - (1 - x ^ ((p - 1) k)) ^ k`. -/
def amplified (p k : ℕ) (X : IntMatrix ν) : IntMatrix ν := ones ν ℤ - (ones ν ℤ - X.map (· ^ ((p - 1) * k))).map (· ^ k)

/-- Modulo `p ^ k`, it turns the multiples of `p` into zero and all other entries into one. -/
theorem cast_amplified [Fact p.Prime] (k : ℕ) (M : Square (2 ^ ν) ℕ) (u v) :
    (amplified p k (integers M) u v : ZMod (p ^ k)) = (decide (M u v % p ≠ 0)).toNat := by
  have vanishes (z : ℤ) (h : (z : ZMod p) = 0) : (z : ZMod (p ^ k)) ^ k = 0 := by
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h
    rw [Int.cast_mul, mul_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have residue : (M u v : ZMod p) = 0 ↔ M u v % p = 0 := by rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  show ((1 - (1 - (M u v : ℤ) ^ ((p - 1) * k)) ^ k : ℤ) : ZMod (p ^ k)) = _
  rw [pow_mul]
  by_cases zero : M u v % p = 0
  · have positive : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.Prime.one_lt Fact.out)
    have := vanishes (M u v ^ (p - 1)) (by rw [Int.cast_pow, Int.cast_natCast, residue.2 zero, zero_pow positive])
    push_cast at this
    simp [this, zero]
  · have := vanishes (1 - (M u v ^ (p - 1)) ^ k) (by simp [ZMod.pow_card_sub_one_eq_one (residue.not.2 zero)])
    push_cast at this
    simp [this, zero]

end RigidMatrices.AlmostLinear
