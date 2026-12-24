import AndGates.Background.Fields
import AndGates.Explicit.Shoup

/-!
# Computing in binary fields

For every odd `n` there is a field with `2 ^ n` elements whose operations take time polynomial in `n`. In such a field
one can also compute traces and the powers `x ^ (2 ^ r - 1)`, and find an element whose order is not small.
-/

noncomputable section

namespace AndGates.Shoup

open Complexity Finset Polynomial

/-- An element of a binary field is written as its string of bits. -/
scoped instance {n : ℕ} (L : BinaryField n) : Coded L := .comap L.ofBits.symm L.ofBits.symm.injective

variable {α : Type} {e : α → Tree} {n k : α → ℕ} {L : ∀ a, BinaryField (n a)} {x : ∀ a, L a}

/-- **Fields of odd degree can be constructed in polynomial time.** The conclusion `PField` says that 0, 1, sums,
products and inverses are computed from the parameter `a` and the operands alone. -/
theorem exists_fields (hn : PTime e n) (odd : ∀ a, Odd (n a)) : ∃ L : ∀ a, BinaryField (n a), PField e fun a => L a := by
  obtain ⟨f, hf, h⟩ := exists_irreducible hn odd
  obtain ⟨@⟨F, _, _, _, coded, φ, eq, computed⟩⟩ := ComputedExtension.of_irreducible (e := e)
    (c := fun a (i : Fin (n a)) => (f a).coeff i) (.const 𝔽₂) (by polytime)
    fun a => (monicWith_coeff (monic_of_ne_zero (h a).1.ne_zero) (h a).2).symm ▸ (h a).1
  obtain rfl : coded = fun a => .comap (φ a) (φ a).injective := funext fun a => by
    have := funext (eq a)
    generalize coded a = code at this
    cases code
    congr
  exact ⟨fun a => { carrier := F a, ofBits := (φ a).symm }, computed⟩

@[ptime] theorem ptime_bits (hx : PTime e x) : PTime e fun a => (L a).ofBits.symm (x a) := hx

@[ptime] theorem ptime_ofBits {v : ∀ a, Vec (n a)} (hv : PTime e v) : PTime e fun a => (L a).ofBits (v a) :=
  hv.congr (g := fun a => (L a).ofBits.symm ((L a).ofBits (v a))) fun _ => LinearEquiv.symm_apply_apply ..

/-- The trace is the sum of the conjugates. -/
theorem ptime_trace (hL : PField e fun a => L a) (hx : PTime e x) : PTime e fun a => Algebra.trace 𝔽₂ (L a) (x a) := by
  classical
  have ⟨_, _, _, _⟩ := hL
  have hn := PTime.of_listed_fin (ptime_bits hx).listed
  refine PTime.congr (f := fun a => if ∑ i ∈ range (n a), x a ^ 2 ^ i = 0 then 0 else 1)
    (by polytime [ptime_pow_two_pow]) fun a => ?_
  have sum := FiniteField.algebraMap_trace_eq_sum_pow 𝔽₂ (L a) (x a)
  rw [(L a).finrank_eq, Nat.card_zmod] at sum
  rcases F2.eq_zero_or_one (Algebra.trace 𝔽₂ (L a) (x a)) with h | h <;> simp [← sum, h]

/-- The power `x ^ (2 ^ k - 1)` is a product of `k` conjugates. -/
theorem ptime_pow_two_pow_sub_one (hL : PField e fun a => L a) (hx : PTime e x) (hk : PTime e k) :
    PTime e fun a => x a ^ (2 ^ k a - 1) :=
  have := hL.mul
  PTime.congr (f := fun a => ∏ i ∈ range (k a), x a ^ 2 ^ i) (by polytime [ptime_pow_two_pow]) fun a => by
    simp [prod_pow_eq_pow_sum, Nat.geomSum_eq]

/-- At most `k²` elements have an order below `k`. So if `k² < n`, one of the `n` basis vectors has order at least `k`. -/
theorem exists_large_order (hL : PField e fun a => L a) (hk : PTime e k) (large : ∀ a, k a ^ 2 < n a) :
    ∃ θ : ∀ a, L a, PTime e θ ∧ ∀ a, k a ≤ orderOf (θ a) := by
  classical
  have := hL.mul
  have hn := PTime.of_listed_fin (ptime_bits hL.mul.one).listed
  let b (a) (i : Fin (n a)) : L a := (L a).ofBits (Pi.single i 1)
  have some (a) : ∃ i, ∀ d ∈ Ico 1 (k a), b a i ^ d ≠ 1 := by
    by_contra! small
    have injective : (b a).Injective := fun i j h => by
      simpa [Pi.single_apply] using congrFun ((L a).ofBits.injective h).symm i
    have cover : univ.image (b a) ⊆ (Ico 1 (k a)).biUnion fun d => {y | y ^ d = 1} :=
      image_subset_iff.2 fun i _ => by simpa using small i
    have few := (card_le_card cover).trans <| card_biUnion_le_card_mul _ _ (k a) fun d hd =>
      (card_le_natDegree_of_eval_eq_zero (X_pow_sub_C_ne_zero (mem_Ico.1 hd).1 1) (by simp +contextual)).trans
        (natDegree_X_pow_sub_C.trans_le (mem_Ico.1 hd).2.le)
    rw [card_image_of_injective _ injective, card_univ, Fintype.card_fin, Nat.card_Ico] at few
    exact (large a).not_ge (few.trans (sq (k a) ▸ Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  obtain ⟨i, hi, h⟩ := PDec.exists_ptime (.fin hn) (by polytime) some
  refine ⟨fun a => b a (i a), by polytime, fun a => not_lt.1 fun lt => h a _ (mem_Ico.2 ⟨?_, lt⟩) (pow_orderOf_eq_one _)⟩
  exact (orderOf_pos (Units.mk0 (b a (i a)) (by simp [b]))).trans_eq orderOf_units.symm

end AndGates.Shoup
