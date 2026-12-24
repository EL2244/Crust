import HyperbolicNonsofic.VertexCount.Monomials
import Shared.Algebra.Codes.BCH

/-!
# Section 5: the dimension count at a vertex

The functions of low degree at a vertex take up nearly a quarter of the dimension, so the code angles are nearly right
angles. As in the paper, the monomials are independent, those with low exponents are codewords, and there are many of
these.
-/

namespace HyperbolicNonsofic

open Finset

/-- **Lemma 5.1.** The Reed–Solomon code is its own orthogonal complement. -/
theorem dual_RS : RS.dual = RS := LinearCode.dual_reedSolomon_id (by rw [card_K]; rfl)

/-- The monomials with low exponents are independent codewords. -/
theorem card_lowExponents_le_finrank (v : Vertex) : #(lowExponents v.type) ≤ Module.finrank K (localCode v) := by
  have mem (e) := v.monomial_mem_localCode (e := e)
  generalize lowExponents v.type = low at mem ⊢
  let word (e : low) : localCode v := ⟨v.monomial e.1, mem e.1 e.2⟩
  have independent : LinearIndependent K word :=
    .of_comp (localCode v).subtype (v.linearIndependent_monomial.comp _ Subtype.val_injective)
  exact (Fintype.card_coe _).ge.trans independent.fintype_card_le_finrank

/-- Their number is nearly a quarter of the number of triangles. -/
theorem le_card_lowExponents (v : Vertex) : ρ v.type * #v.triangles ≤ #(lowExponents v.type) := by
  rw [v.card_triangles, lowExponents, card_product]
  generalize v.type = i
  have rows := Exponents.card_below (Q := 2 ^ 8) (fun l : Extra i => power l) (show 2 ^ 15 ≤ 2 ^ 16 by decide)
  have columns := Exponents.card_below (Q := 2 ^ 8) (fun _ : Extra i => 1) (show 2 ^ 15 ≤ 2 ^ 16 by decide)
  have both := Nat.mul_le_mul rows columns
  rw [mul_mul_mul_comm 2 _ 2] at both
  generalize #(Exponents.below (ι := Extra i) ..) * #(Exponents.below (ι := Extra i) ..) = n at both ⊢
  -- The first corner has two extra coordinates, of degrees 1 and 2. The others have one, of degree 1.
  have number : ∀ i, Fintype.card (Extra i) = if i = 0 then 2 else 1 := by decide
  have degrees : ∀ i, ∑ l : Extra i, power l = if i = 0 then 3 else 1 := by decide
  simp only [ρ, sum_const, card_univ, number, degrees] at both ⊢
  have both := (Nat.cast_le (α := ℚ)).2 both
  split_ifs at both ⊢ <;> norm_num at both <;> push_cast <;> linarith only [both]

/-- **Proposition 5.2.** The code at a vertex `v` has dimension at least `ρ |v|`. -/
theorem finrank_localCode (v : Vertex) : ρ v.type * #v.triangles ≤ Module.finrank K (localCode v) :=
  (le_card_lowExponents v).trans (Nat.cast_le.2 (card_lowExponents_le_finrank v))

end HyperbolicNonsofic
