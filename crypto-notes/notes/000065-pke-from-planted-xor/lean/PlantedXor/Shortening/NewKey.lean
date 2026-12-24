import PlantedXor.Lookup.ByShifts

/-!
# The new coefficient vector (Lemma 13.1)

Once a coefficient vector has been masked, it is a public string plus a few lookups, and so is any linear function `Γ` of
it. Up to low rank each lookup is a polynomial of low degree in its address. So the values of the monomials, summed over the
addresses, can serve as the coefficient vector instead. It is the same for every `Γ`.
-/

noncomputable section
namespace PlantedXor.Lookup
open Complexity Finset
open scoped Kronecker

variable {ι T K Z A B : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype K] [Fintype Z] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- The new coefficient vector: the bit 1, and for each monomial the sum of its values at the secret addresses. -/
def newKey (k : ℕ) (π : T → ι → F2) (o : Option {J // J ∈ monomials ι (2 * k)}) : F2 :=
  o.elim 1 fun J => ∑ i, ∏ b ∈ J.1, π i b

/-- The new public list, computed from the old one, the table `H` and the masked coefficient vector. -/
def newList (scale : Z → (ι → F2) × (ι → F2) → (ι → F2) × (ι → F2)) (extension : (ι → F2) → (ι → F2) × (ι → F2) → F2)
    (k : ℕ) (Γ : K → Matrix A B F2) (H : (ι → F2) → K → F2) (masked : K → F2) (o : Option {J // J ∈ monomials ι (2 * k)}) :
    Matrix (A × (ι → F2) × (ι → F2)) (B × (ι → F2) × (ι → F2)) F2 :=
  o.elim ((∑ v, masked v • Γ v) ⊗ₖ (1 : Matrix ((ι → F2) × (ι → F2)) _ F2)) fun J =>
    coefficient scale extension (fun π => ∑ v, H π v • Γ v) k J.1

/-- Each lookup contributes one error of Lemma 11.2(b). -/
theorem rank_sub_newList {scale : Z → _} {extension : (ι → F2) → _} (corrects : SelfCorrects scale extension) {N : ℕ}
    (hA : Fintype.card A ≤ N) (hB : Fintype.card B ≤ N) (k : ℕ) (Γ : K → Matrix A B F2) {H : (ι → F2) → K → F2}
    {key masked : K → F2} {π : T → ι → F2} (decrypts : key = masked + ∑ i, H (π i)) :
    (((∑ v, key v • Γ v) ⊗ₖ (1 : Matrix ((ι → F2) × (ι → F2)) _ F2) -
        ∑ o, newKey k π o • newList scale extension k Γ H masked o).rank : ℝ) ≤
      Fintype.card T *
        (4 * Fintype.card Z * Real.exp (-(k : ℝ) ^ 2 / (2 * Fintype.card ι)) * (N * 4 ^ Fintype.card ι)) := by
  let value (y : K → F2) := (∑ v, y v • Γ v) ⊗ₖ (1 : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) F2)
  let table (π : ι → F2) := ∑ v, H π v • Γ v
  let polynomial (π : ι → F2) := ∑ J ∈ monomials ι (2 * k), (∏ b ∈ J, π b) • coefficient scale extension table k J
  have additive (y y') : value (y + y') = value y + value y' := by
    simp only [value, Pi.add_apply, add_smul, sum_add_distrib, Matrix.add_kronecker]
  have old : value key = value masked + ∑ i, value (H (π i)) := by
    rw [decrypts, additive]
    exact congrArg _ (map_sum (AddMonoidHom.mk' value additive) _ _)
  have new : ∑ o, newKey k π o • newList scale extension k Γ H masked o = value masked + ∑ i, polynomial (π i) := by
    rw [Fintype.sum_option]
    refine congrArg₂ _ (one_smul _ _) ?_
    refine (sum_coe_sort _ fun J => (∑ i, ∏ b ∈ J, π i b) • coefficient scale extension table k J).trans ?_
    simp only [sum_smul]
    exact sum_comm
  show ((value key - _).rank : ℝ) ≤ _
  rw [old, new, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  grw [Matrix.rank_sum_le, Nat.cast_sum]
  refine (sum_le_sum fun i _ => rank_lookup_sub_polynomial table corrects hA hB k (π i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end PlantedXor.Lookup
