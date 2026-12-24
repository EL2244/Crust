import Standards.Sp800186Second
import Theorems.BinaryField.Selection

/-! The first text states the rule of 3.1.3 as a property of the listed polynomials. The search of the second text finds
the polynomial with that property. -/
namespace Standards.Sp800186Second.Agree
open Polynomial

private theorem findSome {α : Type} {a b k : ℕ} (h : a ≤ k ∧ k ≤ b) (f : {i // a ≤ i ∧ i ≤ b} → Option α)
    (before : ∀ j, j.val < k → f j = none) {x} (e : f ⟨k, h⟩ = some x) : (between a b).findSome? f = some x := by
  have split := (List.take_append_drop (k - a) (between a b)).symm
  rw [List.drop_eq_getElem_cons (by simp [between]; omega)] at split
  refine List.findSome?_eq_some_iff.2 ⟨_, _, _, split, ?_, fun j hj => before j ?_⟩
  · simpa [between, h.1] using e
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    simp [between] at hi ⊢; omega

private theorem polynomial_terms (l : List ℕ) : polynomialOfNat (terms l) = (l.map (X ^ ·)).sum := by
  rw [terms, ← zero_add (List.sum _), ← polynomialOfNat_zero]
  generalize 0 = c
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, polynomialOfNat_xor, ← Nat.one_shiftLeft, polynomialOfNat_shiftLeft, polynomialOfNat_one]
    simp [add_assoc]

variable {irreducible : ℕ → Bool} (test : ∀ f, irreducible f ↔ Irreducible (polynomialOfNat f)) {m k a b c : ℕ}
include test

private theorem three : irreducible (terms [m, k, 0]) ↔ Irreducible (X ^ m + X ^ k + 1 : (ZMod 2)[X]) := by
  rw [test, polynomial_terms]; simp [add_assoc]

private theorem five :
    irreducible (terms [m, a, b, c, 0]) ↔ Irreducible (X ^ m + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) := by
  rw [test, polynomial_terms]; simp [add_assoc]

theorem fieldPolynomial_trinomial (h : 0 < k ∧ k < m) (least : LeastTrinomial m k) :
    fieldPolynomial irreducible m = some (terms [m, k, 0]) := by
  rw [Sp800186Second.fieldPolynomial, Option.orElse_eq_orElse, Option.orElse_eq_or, List.find?_map, ← List.findSome?_guard, List.map_findSome?,
    findSome (k := k) (by omega) _ (fun j hj => ?_) (x := terms [m, k, 0]) ?_, Option.some_or]
  · simpa [three test] using least.1
  · simpa [← three test] using least.2 j j.2.1 hj

theorem fieldPolynomial_pentanomial (h : 0 < c ∧ c < b ∧ b < a ∧ a < m) (least : LeastPentanomial m a b c) :
    fieldPolynomial irreducible m = some (terms [m, a, b, c, 0]) := by
  have no (a' b' c' : ℕ) (h' : 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < m) (lt : a' < a ∨ a' = a ∧ (b' < b ∨ b' = b ∧ c' < c)) :
      ¬irreducible (terms [m, a', b', c', 0]) :=
    mt (five test).1 (least.2.2 a' b' c' h'.1 h'.2.1 h'.2.2.1 (by simpa [Prod.Lex.toLex_lt_toLex] using lt))
  rw [Sp800186Second.fieldPolynomial, Option.orElse_eq_orElse, Option.orElse_eq_or, List.find?_eq_none.2, Option.none_or, List.find?_flatMap]
  · refine findSome (k := a) (by omega) _ (fun a' ha => ?_) ?_
    · simp only [List.find?_eq_none, List.mem_flatMap, List.mem_map]
      rintro _ ⟨b', -, c', -, rfl⟩
      have := a'.2; have := b'.2; have := c'.2; exact no _ _ _ (by omega) (.inl ha)
    rw [List.find?_flatMap]
    refine findSome (k := b) (by dsimp only; omega) _ (fun b' hb => ?_) ?_
    · simp only [List.find?_eq_none, List.mem_map]
      rintro _ ⟨c', -, rfl⟩
      have := b'.2; have := c'.2; exact no _ _ _ (by dsimp only at *; omega) (.inr ⟨rfl, .inl hb⟩)
    rw [List.find?_map, ← List.findSome?_guard, List.map_findSome?]
    refine findSome (k := c) (by dsimp only; omega) _ (fun c' hc => ?_) ?_
    · have := c'.2; simpa using no a b c' (by dsimp only at *; omega) (.inr ⟨rfl, .inr ⟨rfl, hc⟩⟩)
    · simpa [five test] using least.2.1
  · simp only [List.mem_map]
    rintro _ ⟨k, -, rfl⟩
    have := k.2; exact mt (three test).1 (least.1 k (by omega) (by omega))

set_option exponentiation.threshold 600 in
theorem fieldPolynomial : fieldPolynomial irreducible 233 = some (2 ^ 233 + f233.toNat) ∧
    fieldPolynomial irreducible 283 = some (2 ^ 283 + f283.toNat) ∧
    fieldPolynomial irreducible 409 = some (2 ^ 409 + f409.toNat) ∧
    fieldPolynomial irreducible 571 = some (2 ^ 571 + f571.toNat) :=
  ⟨(fieldPolynomial_trinomial test (by omega) least233).trans (by decide +kernel),
    (fieldPolynomial_pentanomial test (by omega) least283).trans (by decide +kernel),
    (fieldPolynomial_trinomial test (by omega) least409).trans (by decide +kernel),
    (fieldPolynomial_pentanomial test (by omega) least571).trans (by decide +kernel)⟩

end Standards.Sp800186Second.Agree
