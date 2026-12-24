import RigidMatrices.Universal.Connector

/-!
# Positions in a stack of matrices

A stack of `2 ^ μ` matrices of order `2 ^ ν` is also an array of length `2 ^ (μ + 2 ν)`. Flipping a bit of the index
permutes the matrices, the rows or the columns.
-/

namespace RigidMatrices

theorem BitVec.forall_ofNatLT {n : ℕ} {P : BitVec n → Prop} : (∀ l, P l) ↔ ∀ l : Fin (2 ^ n), P (.ofNatLT l l.2) :=
  ⟨fun h _ => h _, fun h l => h l.toFin⟩

/-- The number of a matrix, a row and a column. -/
abbrev Position (μ ν : ℕ) : Type := BitVec μ × Fin (2 ^ ν) × Fin (2 ^ ν)

namespace Position

variable {μ ν : ℕ}

/-- The index of a position in the array. -/
def number (x : Position μ ν) : ℕ := 2 ^ ν * (2 ^ ν * x.1.toNat + x.2.1) + x.2.2

/-- The position with a given index. -/
def ofNat (c : ℕ) : Position μ ν := (.ofNat μ (c / 2 ^ ν / 2 ^ ν), .ofNat _ (c / 2 ^ ν), .ofNat _ c)

/-- Flip the bits that are set in `c`. -/
def shift (c x : Position μ ν) : Position μ ν := (x.1 ^^^ c.1, x.2.1 ^^^ c.2.1, x.2.2 ^^^ c.2.2)

/-- Flip bit `t`. -/
def flip (t : ℕ) : Position μ ν → Position μ ν := shift (ofNat (2 ^ t))

theorem two_pow_length (μ ν : ℕ) : 2 ^ (μ + 2 * ν) = 2 ^ ν * (2 ^ ν * 2 ^ μ) := by ring

/-- The positions of the first `2 ^ m` matrices come first. -/
theorem number_lt_of_lt {m : ℕ} {x : Position μ ν} (h : x.1.toNat < 2 ^ m) : number x < 2 ^ (m + 2 * ν) := by
  have digit {a b : ℕ} (h : a < b) (u : Fin (2 ^ ν)) : 2 ^ ν * a + u < 2 ^ ν * b :=
    (Nat.add_lt_add_left u.2 _).trans_le (Nat.mul_le_mul_left _ (show a + 1 ≤ b from h))
  exact two_pow_length m ν ▸ digit (digit h x.2.1) x.2.2

theorem number_lt (x : Position μ ν) : number x < 2 ^ (μ + 2 * ν) := number_lt_of_lt x.1.isLt

@[simp] theorem ofNat_number (x : Position μ ν) : ofNat (number x) = x := by
  have high (a : ℕ) (u : Fin (2 ^ ν)) : (2 ^ ν * a + u) / 2 ^ ν = a := by
    rw [Nat.mul_add_div (Nat.two_pow_pos ν), Nat.div_eq_of_lt u.2, Nat.add_zero]
  have low (a : ℕ) (u : Fin (2 ^ ν)) : Fin.ofNat (2 ^ ν) (2 ^ ν * a + u) = u :=
    Fin.ext (by rw [Fin.val_ofNat, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2])
  simp only [ofNat, number, high, low, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem number_ofNat {c : ℕ} (lt : c < 2 ^ (μ + 2 * ν)) : number (ofNat c : Position μ ν) = c := by
  have : c / 2 ^ ν / 2 ^ ν < 2 ^ μ := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (two_pow_length μ ν ▸ lt))
  simp only [number, ofNat, BitVec.toNat_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt this, Nat.div_add_mod]

theorem number_injective : Function.Injective (number : Position μ ν → ℕ) := Function.LeftInverse.injective ofNat_number

/-- Dropping the high bits of an index changes only the number of the matrix. -/
theorem number_mod (m : ℕ) (x : Position μ ν) :
    number x % 2 ^ (m + 2 * ν) = 2 ^ ν * (2 ^ ν * (x.1.toNat % 2 ^ m) + x.2.1) + x.2.2 := by
  have digit (a b : ℕ) (u : Fin (2 ^ ν)) : (2 ^ ν * a + u) % (2 ^ ν * b) = 2 ^ ν * (a % b) + u := by
    rw [Nat.mod_mul, Nat.mul_add_mod, Nat.mul_add_div (Nat.two_pow_pos ν), Nat.mod_eq_of_lt u.2, Nat.div_eq_of_lt u.2,
      Nat.add_zero, Nat.add_comm]
  rw [two_pow_length, number, digit, digit]

theorem ofNat_xor (a c : ℕ) : (ofNat (a ^^^ c) : Position μ ν) = shift (ofNat c) (ofNat a) := by
  have digit (a c : ℕ) : Fin.ofNat (2 ^ ν) (a ^^^ c) = Fin.ofNat (2 ^ ν) a ^^^ Fin.ofNat (2 ^ ν) c :=
    Fin.ext (by simp only [Fin.xor_val_of_two_pow, Fin.val_ofNat, Nat.xor_mod_two_pow])
  simp only [ofNat, shift, Nat.xor_div_two_pow, digit, BitVec.ofNat_xor]

@[simp] theorem shift_zero (x : Position μ ν) : shift (ofNat 0) x = x := by
  rw [← ofNat_number x, ← ofNat_xor, Nat.xor_zero]

theorem number_flip {t : ℕ} (lt : t < μ + 2 * ν) (x : Position μ ν) : number (flip t x) = number x ^^^ 2 ^ t := by
  rw [← number_ofNat (μ := μ) (ν := ν) (Nat.xor_lt_two_pow (number_lt x) (Nat.pow_lt_pow_right (by omega) lt)),
    ofNat_xor, ofNat_number, flip]

/-- Every position is reached from the first one by flips. -/
theorem induction {p : Position μ ν → Prop} (first : p (ofNat 0)) (step : ∀ t < μ + 2 * ν, ∀ x, p x → p (flip t x))
    (x : Position μ ν) : p x := by
  have below : ∀ t ≤ μ + 2 * ν, ∀ c < 2 ^ t, p (ofNat c) := fun t => by
    induction t with
    | zero => exact fun _ c lt => (by omega : 0 = c) ▸ first
    | succ t ih =>
      intro le c lt
      have small {a : ℕ} (h : a / 2 ^ t = 0 / 2 ^ t) : p (ofNat a) := ih (by omega) a (by simpa using h)
      by_cases h : c / 2 ^ t = 0 / 2 ^ t
      · exact small h
      · have := step t le _ (small (xor_two_pow_div (by rw [Nat.div_eq_of_lt lt, Nat.zero_div]) h))
        rwa [flip, ← ofNat_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  exact ofNat_number x ▸ below _ le_rfl _ (number_lt x)

/-- The network on a stack of matrices. -/
theorem connector_iff {α : Type} {X Y : Position μ ν → α} : Connector flip (μ + 2 * ν) X Y ↔ ∀ x, ∃ z, X z = Y x :=
  RigidMatrices.connector_iff
    ⟨fun x => ⟨number x, number_lt x⟩, fun c => ofNat c, ofNat_number, fun c => Fin.ext (number_ofNat c.2)⟩
    fun _ lt x => number_flip lt x

end Position

end RigidMatrices
