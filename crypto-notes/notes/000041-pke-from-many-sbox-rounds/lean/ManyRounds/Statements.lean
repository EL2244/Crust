import ManyRounds.Definitions.Security

/-! # What is proved

Throughout, r is the number of rounds, D is the width, and an S-box has N = 4^u entries. `∀ᶠ u in atTop` means "for all
large u". The proofs are collected in `ManyRounds.Main`. -/

namespace ManyRounds.Statements
open Filter Complexity

/-! ## The main theorem -/

/-- **Theorem 1.1.** Choose any number of rounds, and then a large enough odd width. If the cipher, with some suitable
matrices, is secure against N^(θD²) known plaintexts, then public-key encryption exists. If it is subexponentially
secure, then so does obfuscation. -/
def EncryptionFromAnyNumberOfRounds : Prop :=
  ∀ r ≥ 2, ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ᶠ D in atTop, Odd D →
    ImpliesPublicKeys fun u Z => ∃ (K : BinaryField u) (M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K),
      (∀ j c s, IsSuitable (M j c s)) ∧ KPA (cipher r M) (plaintexts θ D u) Z

/-- **Theorem 8.2.** The same holds with any Latin squares in place of the shifts, and then the width need not be odd. -/
def EncryptionFromAnyLatinSquares : Prop :=
  ∀ r ≥ 2, ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ᶠ D in atTop,
    ImpliesPublicKeys fun u Z => ∃ C : Design D u, KPA (C.cipher r) (plaintexts θ D u) Z

/-- At an odd width the cipher of the introduction is one of these designs, with its cells renamed. So the statements
below apply to it as well. -/
def ShiftsFormALatinSquare : Prop :=
  ∀ D u, Odd D → ∀ (K : BinaryField u) (M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K),
    (∀ j c s, IsSuitable (M j c s)) → ∃ column latin matrix suitable, ∃ name : Fin D × Fin D ≃ Cell D,
      let C : Design D u := ⟨K, column, latin, matrix, suitable⟩
      ∀ r key x, cipher r M (fun j => key j ∘ name) (x ∘ name) = C.cipher r key x ∘ name

/-! ## The two ingredients -/

/-- **Width makes up for rounds** (Sections 2 and 7). On a block of n = 2uD² bits, every bit of the ciphertext is a sum of
products of k = 2^J factors, each of which reads at most 2n/k bits of the plaintext. For every γ < 1/2, all large
widths and all large u, there are at most 2^(rn/(log D)^γ) products. Any function is a sum of 2^n such products, but here the
width makes the exponent as small a fraction of n as we like. -/
def CipherIsAShortSumOfProducts : Prop :=
  ∀ J ≥ 1, ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ᶠ D : ℕ in atTop, ∀ r ≥ 1, ∀ᶠ u in atTop,
    ∀ (C : Design D u) (o : Idx (State D C.K)),
      let n : ℕ := 2 * u * D ^ 2
      ∃ m ≤ 2 ^ ⌊(r * n : ℕ) / Real.log D ^ γ⌋₊,
        IsSumOfProducts (fun key p => bit o (C.cipher r key p)) m (2 ^ J) (2 * n / 2 ^ J)

/-- **Circular security** (Proposition 8.3). Suppose that the cipher, at a modest width, resists N^(5Dr) pairs and size
2^(F(L + y)) for all u between y/F and y. Then the hint problem with 2^y hidden bits is hard for size 2^L. The constant F is
the loss of the reduction, and L may be any number with F(L + y) ≤ 2^(y/F). -/
def HintProblemIsHard : Prop :=
  ∀ r ≥ 2, ∀ D ≥ 300 * r, ∃ F > 0, ∀ᶠ y in atTop, ∀ L, F * (L + y) ≤ 2 ^ (y / F) →
    (∀ u, y ≤ F * u → u ≤ y → ∃ C : Design D u, KPA (C.cipher r) ((4 ^ u) ^ (5 * D * r)) (2 ^ (F * (L + y)))) →
    HintIsHard y L

/-! ## The assumption -/

/-- A uniform matrix has both properties, except with probability O(2^(-u/2)). -/
def RandomMatricesAreSuitable : Prop :=
  ∀ D, ∃ c : ℝ, ∀ u (K : BinaryField u), (unif (Matrix (Fin D) (Fin D) K)).pr (fun M => ¬IsSuitable M) ≤ c / 2 ^ (u / 2)

/-- **Four rounds or fewer can be broken** (Section 4.1) in polynomial size, for all suitable matrices and Latin squares.
The key may be any function of a uniform seed, so it need not be uniform. -/
def FourRoundsAreBroken : Prop :=
  ∀ r ≤ 4, ∀ θ : ℝ, 0 < θ → ∀ᶠ D in atTop, ∃ J : ℕ, ∀ᶠ u in atTop, ∀ (C : Design D u) (Seed : Type) [Finite Seed]
    [Nonempty Seed] (key : Seed → Fin r → Cell D → Equiv.Perm (Word C.K)),
    ¬KPA (fun s => C.cipher r (key s)) (plaintexts θ D u) ((4 ^ u) ^ J)

/-- **The assumption can only get safer with another round** (Section 5), at a polynomial cost for each pair. -/
def AnotherRoundIsSafer : Prop :=
  ∀ D, ∃ c : ℕ, ∀ u (C : Design D u) r q Z, KPA (C.cipher r) q (Z + q * (4 ^ u) ^ c) → KPA (C.cipher (r + 1)) q Z

/-! ## Checks of the definitions -/

def DesignsExist : Prop := ∀ D, ∀ᶠ u in atTop, Nonempty (Design D u)

def CipherIsAPermutation : Prop := ∀ D u (C : Design D u) r key, Function.Bijective (C.cipher r key)

/-- The assumption holds, against any size, for a single pair. -/
def OnePairRevealsNothing : Prop := ∀ D u (C : Design D u), ∀ r ≥ 1, ∀ Z, KPA (C.cipher r) 1 Z

end ManyRounds.Statements
