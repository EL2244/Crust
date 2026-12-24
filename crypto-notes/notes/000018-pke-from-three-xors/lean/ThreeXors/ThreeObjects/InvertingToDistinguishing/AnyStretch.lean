import Mathlib
import ThreeXors.Statements.InFull
import ThreeXors.ThreeObjects.InvertingToDistinguishing.GeneratorAndHintProblem

/-! # Any polynomial number of outputs

Remark 15.16. The reduction from inverting to distinguishing needs only that there are enough outputs, and that all of
them can be read. So one-wayness at any polynomial stretch makes Goldreich's function pseudorandom for a larger
predicate, and whatever follows from pseudorandomness follows from one-wayness. -/

namespace ThreeXors.InFull
open AnyPredicate

/-- Corollary 15.5(a) with `m u` outputs on a key of 2^u bits, for any polynomial stretch. If a balanced predicate is
one-way, then some predicate is pseudorandom at some stretch 1 + 1/d, with every constant advantage. -/
theorem pseudorandom_of_one_way {k : ℕ} {P : ThreeXors.Bits (Fin k) → Fin 2} {m : ℕ → ℕ}
    (balanced : IsBalanced P) (stretch : PolynomialStretch m) :
    ∃ (k' d : ℕ) (P' : ThreeXors.Bits (Fin k') → Fin 2), 0 < d ∧ ∀ e, 0 < e →
      ((∀ j, GoldreichIsOneWay P m (polynomialSize j)) → ∀ j, GoldreichPseudorandom P' d e (polynomialSize j)) ∧
      ∀ s, 0 < s → GoldreichIsOneWay P m (subexponentialSize s) →
        GoldreichPseudorandom P' d e (subexponentialSize (2 * s)) := by
  obtain ⟨d, α, N₀, hd, stretch⟩ := stretch
  obtain ⟨C, reduction⟩ := sums_pseudorandom
    (hidden_key_gives_pseudorandom_sums bias_bounds votes_recover_key candidate_has_small_circuit) sorting_by_blocks α
  obtain ⟨P', onePredicate⟩ := sum_is_one_predicate k (60 * d) P
  refine ⟨_, 4 * d, P', by omega, fun e he => ?_⟩
  obtain ⟨N₁, reduction⟩ := reduction k d e hd he
  -- A distinguisher of size 2^j gives an inverter of size 2^(j + C u), for a key that is longer by a constant factor.
  refine impliesInBothCases_of_polynomial_loss (T := GoldreichIsOneWay P m) C fun L L' ⟨N₂, absorbs⟩ ⟨N₃, oneWay⟩ => ?_
  refine pseudorandom_to_strings _ _ e P' L' ⟨N₀ + N₁ + N₂ + N₃, fun u large j allowed => onePredicate _ _ _ _ ?_⟩
  obtain ⟨many, few⟩ := stretch (u + (e + 5)) (by omega)
  have hardToInvert := oneWay (u + (e + 5)) (by omega) _ (absorbs u (by omega) j allowed _ (by omega))
  exact reduction u (by omega) P j _ (balanced_from_counting k P balanced) many few
    (one_way_from_strings_at hardToInvert)

/-- How Theorems 11.1 and 11.2 follow from Theorem 11.3(b). If pseudorandomness with any predicate gives the conclusion
A in the polynomial case and X in the subexponential case, then so does one-wayness with a balanced predicate, at any
polynomial stretch. -/
theorem one_wayness_suffices {A X : Prop}
    (general : ∀ k d, 0 < d → ∃ e, 0 < e ∧
      ∀ P : ThreeXors.Bits (Fin k) → Fin 2, InBothCases A X (GoldreichPseudorandom P d e))
    (k : ℕ) (P : ThreeXors.Bits (Fin k) → Fin 2) (m : ℕ → ℕ) (balanced : IsBalanced P) (stretch : PolynomialStretch m) :
    InBothCases A X (GoldreichIsOneWay P m) := by
  obtain ⟨k', d, P', hd, pseudorandom⟩ := pseudorandom_of_one_way balanced stretch
  obtain ⟨e, he, general⟩ := general k' d hd
  exact ⟨fun oneWay => (general P').1 ((pseudorandom e he).1 oneWay),
    fun s hs oneWay => (general P').2 (2 * s) (by omega) ((pseudorandom e he).2 s hs oneWay)⟩

end ThreeXors.InFull
