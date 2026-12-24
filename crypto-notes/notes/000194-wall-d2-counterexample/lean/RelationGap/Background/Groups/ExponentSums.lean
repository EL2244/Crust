import RelationGap.Definitions.Groups
import Shared.Algebra.Groups.FreeGroup

/-!
# Exponent sums

The exponent sums of a relator are the boundary of its 2-cell in the cellular chain complex of the presentation.
-/

noncomputable section

namespace RelationGap

variable {S J : Type}

/-- The net number of times that each generator occurs in a word. -/
def exponentSum (w : FreeGroup S) : S →₀ ℤ :=
  (FreeGroup.lift (fun s => Multiplicative.ofAdd (Finsupp.single s (1 : ℤ))) w).toAdd

@[simp] theorem exponentSum_of (s : S) : exponentSum (.of s) = Finsupp.single s 1 := by simp [exponentSum]

@[simp] theorem exponentSum_one : exponentSum (1 : FreeGroup S) = 0 := by simp [exponentSum]

@[simp] theorem exponentSum_mul (v w : FreeGroup S) : exponentSum (v * w) = exponentSum v + exponentSum w := by
  simp [exponentSum]

@[simp] theorem exponentSum_inv (w : FreeGroup S) : exponentSum w⁻¹ = -exponentSum w := by simp [exponentSum]

@[simp] theorem exponentSum_pow (w : FreeGroup S) (n : ℕ) : exponentSum (w ^ n) = n • exponentSum w := by
  simp [exponentSum]

/-- In an abelian group, the value of a word depends only on its exponent sums. -/
theorem toAdd_lift_eq_exponentSum {M : Type} [AddCommGroup M] (c : S → Multiplicative M) (w : FreeGroup S) :
    (FreeGroup.lift c w).toAdd = Finsupp.linearCombination ℤ (fun s => (c s).toAdd) (exponentSum w) := by
  induction w using FreeGroup.induction_on <;> simp_all

/-- The exponent sums of the relators are linearly independent modulo every prime p. In other words, the presentation
complex has no nonzero 2-cycle modulo p. This is the condition of Lemma 5.2(a). -/
def IndependentModPrimes (r : J → FreeGroup S) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : J →₀ ℤ,
    (∀ s, (p : ℤ) ∣ Finsupp.linearCombination ℤ (fun j => exponentSum (r j)) m s) → ∀ j, (p : ℤ) ∣ m j

/-- Then there is no nonzero integer 2-cycle either, since its coefficients would be divisible by every prime. -/
theorem IndependentModPrimes.eq_zero {r : J → FreeGroup S} (h : IndependentModPrimes r) {m : J →₀ ℤ}
    (hm : Finsupp.linearCombination ℤ (fun j => exponentSum (r j)) m = 0) : m = 0 := by
  ext j
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes ((m j).natAbs + 1)
  exact Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.1 (h p prime m (by simp [hm]) j)) large)

end RelationGap
