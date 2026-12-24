import ShiftConjugacy.Words.Rotations
/-!
# What is needed of the residues

`Unwinding` uses only the properties listed here, and `Residues` constructs a map that has them.
-/
namespace ShiftConjugacy
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `β P k` is a residue modulo k of the closed word P. It is additive, it vanishes on small words, and it detects
the rotation of length k and no other. On an exchange it is a half turn where the obstruction group says so. -/
structure ResidueMap (β : Matrix ι ι 𝒮 → ∀ k, ZMod k) : Prop where
  mul : ∀ {k P Q}, 0 < k → Closed P → Closed Q → β (P * Q) k = β P k + β Q k
  small : ∀ {k}, 0 < k → ∀ᶠ P in light, β P k = 0
  rotation_self : ∀ {i j d}, i ≠ j → 2 ≤ d → β (rotation i j d) d = 1
  rotation_other : ∀ {i j d k}, i ≠ j → 2 ≤ d → 0 < k → k ≠ d → β (rotation i j d) k = 0
  exchange : ∀ {i j l d k}, i ≠ j → i ≠ l → j ≠ l → 1 ≤ d → 0 < k → β (exchange i j l d) k = halfTurns d k

variable {β : Matrix ι ι 𝒮 → ∀ k, ZMod k} {P Q : Matrix ι ι 𝒮} {k : ℕ}

theorem ResidueMap.one (hβ : ResidueMap β) (hk : 0 < k) : β 1 k = 0 := by simpa using hβ.mul hk .one .one

theorem ResidueMap.inv (hβ : ResidueMap β) (hk : 0 < k) (hP : Closed P) : β P⁻¹ k = -β P k :=
  eq_neg_of_add_eq_zero_left (by rw [← hβ.mul hk hP.inv hP, hP.word.inv_mul, hβ.one hk])

theorem ResidueMap.mul_pow (hβ : ResidueMap β) (hk : 0 < k) (hQ : Closed Q) (hP : Closed P) (n : ℕ) :
    β (Q * P ^ n) k = β Q k + n * β P k := by
  induction n with
  | zero => rw [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih => rw [pow_succ, ← mul_assoc, hβ.mul hk (hQ.mul (hP.pow n)) hP, ih, Nat.cast_succ, add_one_mul, add_assoc]

end ShiftConjugacy
