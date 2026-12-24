import OneWayActions.Vectors.Permutations
import OneWayActions.Vectors.Homomorphic
import OneWayActions.Actions.Separation
import OneWayActions.ZeroKnowledge.Orbits
import OneWayActions.Models.NoPublicKeys
import OneWayActions.BlackBox.Relativizes

/-!
# A one-way group action is not enough for key agreement

The oracle hides binary vectors behind random encodings. On request it runs a program on short linear hashes of the vectors,
and reports the outputs on which many hash functions agree (`Votes/Oracle`). The proof has four steps.

1. **The sample predicts the vote** (`Towers/`). The short hashes that can be computed from one longer hash are a fair
   sample of all short hashes, and they elect no vector by accident.
2. So **a small algorithm cannot tell the oracle from its quotient** by that one hash (`Votes/QuotientLemma`).
3. **What cannot be done in the quotient is hard** (`Votes/Games`), such as decoding a vector or telling orbits apart.
4. **Every protocol is broken** (`Eve/`). To a program that is given the hashes, the quotient is a table of random strings.
   It runs the attack of Impagliazzo and Rudich (`Attack/`) and votes for the key.

Each conclusion holds in *almost all worlds* (`OneOracle/Strings`), so there is one oracle for which they all hold. The same
steps, with other hashes, give the theorems on matrix groups (`LinearGroups/`).
-/

namespace OneWayActions
open Filter Vectors

/-- **Theorem 1.1.** -/
theorem main : Statements.Main := by
  have noKeyAgreement := Hashing.eventually_breaks towers.predictable
  obtain ⟨w, breaks, action, function⟩ :=
    (noKeyAgreement.and (eventually_hasHardAction.and eventually_hasHomomorphicOneWayFunction)).exists
  refine ⟨w.oracle, breaks, 1 / 300, by norm_num, ?_⟩
  simp only [one_div_mul_eq_div]
  exact ⟨action, function, action.hasHardLanguage⟩

/-- Machines can be written out as lists of gates, so the eavesdropper of Theorem 1.1 breaks their protocols too. -/
theorem no_relativizing_proof : Statements.NoRelativizingProof := fun proof =>
  let ⟨O, breaks, allThree⟩ := main
  (proof O allThree).elim breaks.not_hasKeyAgreement breaks.not_hasEncryption

/-- A fully black-box construction would relativize. -/
theorem no_black_box_construction : Statements.NoBlackBoxConstruction := by
  obtain ⟨O, breaks, c, pos, action, function, language⟩ := main
  have none : ¬(O.HasKeyAgreement ∨ O.HasEncryption) := not_or.2 ⟨breaks.not_hasKeyAgreement, breaks.not_hasEncryption⟩
  exact ⟨fun construction => none (construction.relativizes pos action),
    fun construction => none (construction.relativizes pos function),
    fun construction => none (construction.relativizes pos language)⟩

/-- **Theorems 5.1 and 6.1(a).** -/
theorem symmetric_groups : Statements.SymmetricGroups := fun r range => (symmetric r).separation <| by
  filter_upwards [eventually_oneWay r, eventually_pseudorandom r] with w oneWay pseudorandom
  filter_upwards [oneWay, pseudorandom, eventually_ge_atTop 2] with n oneWay pseudorandom large
  exact ⟨(symmetric r).free w n, orbitMass_symmetric (range n large).2 w, oneWay, pseudorandom⟩

/-- **Corollaries 7.4 and 7.5.** The oracle of Theorem 6.1(a), with its free action and its given function, can have the
homomorphic function and the hard language too. -/
theorem corollaries : Statements.Separation (fun n => Equiv.Perm (Fin n)) fun O A =>
    let S (n : ℕ) : ℝ := 2 ^ (n / 300 : ℝ)
    (∀ᶠ n in atTop, (A n).Free ∧ (A n).OneWay O (S n) ∧ (A n).Pseudorandom O (S n) ∧ ∀ x, (A n).orbitMass x ≤ 1 / S n) ∧
      O.HasHomomorphicOneWayFunction S ∧ O.HasHardLanguage S := (symmetric (· / 10)).separation <| by
  filter_upwards [eventually_oneWay (· / 10), eventually_pseudorandom (· / 10), eventually_hasHomomorphicOneWayFunction,
    eventually_hasHardAction] with w oneWay pseudorandom function action
  exact ⟨(Eventually.of_forall ((symmetric _).free w)).and (oneWay.and (pseudorandom.and (eventually_orbitMass_le w))),
    function, action.hasHardLanguage⟩

end OneWayActions
