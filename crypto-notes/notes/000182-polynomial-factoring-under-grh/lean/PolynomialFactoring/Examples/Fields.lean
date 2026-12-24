import PolynomialFactoring.Arithmetic.Polynomials
import Shared.Complexity.Machines.Basic

/-!
# The writing loses nothing, and the time counts

Every finite field can be given, and a polynomial can be read back from the way it is written. A bound on the time must
grow like a power of the degree.
-/

namespace PolynomialFactoring

open Complexity Polynomial

/-- Every finite field can be given in this way, and `p ^ h.natDegree` is the number of its elements. -/
theorem exists_presentation (F : Type) [Field F] [Finite F] : ∃ (p : ℕ) (h : (ZMod p)[X]),
    p.Prime ∧ h.Monic ∧ Irreducible h ∧ Nonempty (AdjoinRoot h ≃+* F) ∧ Nat.card F = p ^ h.natDegree := by
  obtain ⟨p, char⟩ := CharP.exists F
  have := Fact.mk (CharP.char_is_prime F p)
  let := ZMod.algebra F p
  let basis := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
  refine ⟨p, minpoly (ZMod p) basis.gen, Fact.out, minpoly.monic basis.isIntegral_gen,
    minpoly.irreducible basis.isIntegral_gen,
    ⟨(AdjoinRoot.equiv' _ basis ?_ (minpoly.aeval _ _)).toRingEquiv⟩, ?_⟩
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · rw [basis.natDegree_minpoly, ← basis.finrank, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem writePolynomial_faithful {p : ℕ} (prime : p.Prime) {h : (ZMod p)[X]} (monic : h.Monic) :
    Function.Injective (writePolynomial monic) :=
  have : NeZero p := ⟨prime.ne_zero⟩
  have modP : Function.Injective (writeModP (p := p)) :=
    (List.map_injective_iff.2 fun _ _ e => ZMod.val_injective p (Complexity.Binary.mk.inj e)).comp coeffList_injective
  (List.map_injective_iff.2 (modP.comp (AdjoinRoot.mk_leftInverse monic).injective)).comp coeffList_injective

theorem writeModP_example : writeModP (X ^ 2 + C 2 : (ZMod 3)[X]) = [⟨1⟩, ⟨0⟩, ⟨2⟩] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [writeModP, coeffList, degree_X_pow_add_C two_pos]
  simp [List.range_succ, coeff_X_pow, coeff_C]
  decide

theorem length_le_codeLength {β : Type} [Coded β] (l : List β) : l.length ≤ codeLength l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change _ ≤ (true :: (encode a ++ encode l)).length
    simp only [List.length_cons, List.length_append]
    exact Nat.succ_le_succ (ih.trans (Nat.le_add_left ..))

theorem sum_length_le_codeLength {β : Type} [Coded β] (L : List (List β)) : (L.map List.length).sum ≤ codeLength L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons l L ih =>
    change _ ≤ (true :: (encode l ++ encode L)).length
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]
    exact Nat.le_succ_of_le (Nat.add_le_add (length_le_codeLength l) ih)

/-- The factors of `X ^ n` have at least `n` coefficients, and each takes a step to write. -/
theorem FactorsInTime.degree_le {T : ℕ → ℝ} (fast : FactorsInTime T) : ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n → n ≤ T n ^ c := by
  obtain ⟨M, c, runs⟩ := fast
  have := Fact.mk (irreducible_X (R := ZMod 2))
  refine ⟨c, fun n three => ?_⟩
  obtain ⟨factors, t, outputs, irreducible, product, time⟩ :=
    runs 2 X monic_X (X ^ n) Nat.prime_two irreducible_X (three.trans (natDegree_X_pow n).ge)
  have degrees : n ≤ (factors.map natDegree).sum := by simpa [product] using natDegree_list_prod_le factors
  have written : (factors.map natDegree).sum ≤ ((factors.map (writePolynomial monic_X)).map List.length).sum := by
    rw [List.map_map]
    exact List.sum_le_sum fun g hg => by simp [writePolynomial, length_coeffList_eq_ite, (irreducible g hg).ne_zero]
  have : n ≤ t := (degrees.trans written).trans ((sum_length_le_codeLength _).trans outputs.length_le)
  exact (Nat.cast_le.2 this).trans (by simpa using time)

theorem not_factorsInTime_const (k : ℝ) : ¬ FactorsInTime fun _ => k := fun fast => by
  obtain ⟨c, le⟩ := fast.degree_le
  obtain ⟨n, lt⟩ := exists_nat_gt (k ^ c)
  have := le (n + 3) (by omega)
  push_cast at this
  linarith

end PolynomialFactoring
