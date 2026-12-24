import Mathlib
import ThreeXors.AnyPredicate.DistinctPositions.ReductionToNoisyParities
import ThreeXors.AnyPredicate.NoisyParities.EncryptionAndObfuscation
import ThreeXors.Statements.AnyPredicate

/-! # Any predicate, and sparse LPN

Everything passes through one assumption: that parities of a constant number of key bits, with noise of a constant rate,
are pseudorandom. This is the decision form of sparse LPN. It gives public keys, and every one-way random local function
of polynomial stretch implies it, for some choice of the constants.

The paper's theorems do not need this file. It serves the companion notes, above all `pke-from-noisy-3xor`. -/
open scoped Classical

namespace ThreeXors

/-! ## Noisy parities give public keys

At a constant rate the errors are too many to be listed. So the proof first combines the outputs of many keys, under one
hypergraph, into a short pseudorandom string that is almost always a function of the noiseless outputs. Its rare errors
can be listed, one product for each, and this gives pads. Noisy parities also give a shallow weak pseudorandom function
and a hard hint problem, and the general theorem does the rest. See `AnyPredicate/NoisyParities`. -/

/-- This covers noisy parities, and any noisy local generator together with a hard hint problem. -/
theorem parities_give_schemes : NoisyParity.GivesSchemes := NoisyParity.machines

/-- The same assumptions give obfuscators that are families of circuits. -/
theorem parities_give_circuit_families : NoisyParity.GivesCircuitFamilies := NoisyParity.families

/-! ## Every predicate contains a noisy parity

See `AnyPredicate/ToParities` and `AnyPredicate/DistinctPositions`. -/

section
open NoisyPredicate

/-- A predicate with non-constant mean is correlated with the parity of some minimal set of its inputs (`fourSt`).
Samples whose other positions lie in a set on which the key is balanced become noisy parities when those positions are
omitted (`projSt`). A distinguisher for sums of these parities gives a short list of candidates for the key (`listSt`),
from which further samples select the right one (`pickSt`). -/
theorem predicate_gives_parities : PredicateGivesParities :=
  predicate_gives_parities_of_steps fourSt
    (hidden_key_gives_sums listSt (list_decoder_gives_key projSt pickSt)) sums_are_parities testSt

/-- In particular, solving sparse LPN reduces to distinguishing it, with other parameters. -/
theorem search_gives_decision : SearchGivesDecision :=
  search_gives_decision_of_steps (hidden_key_gives_sums listSt (list_decoder_gives_key projSt pickSt)) sums_are_parities

/-- So whatever follows from noisy parities follows from any predicate. -/
theorem parities_suffice : NoisyPredicate.ParitiesSuffice :=
  parities_suffice_of_steps fourSt
    (hidden_key_gives_sums listSt (list_decoder_gives_key projSt pickSt)) sums_are_parities testSt

end

/-- Samples with distinct positions can simulate noisy parities with independent positions, so the same holds for
them. -/
theorem parities_suffice_for_distinct_positions : DistinctPositions.ParitiesSuffice :=
  DistinctPositions.reduces_to_noisy_parities

/-! ## The theorems -/

/-- **Any predicate, with or without noise, gives the conclusions of the main theorem,** if its function is hard. -/
theorem any_predicate_gives_schemes : NoisyPredicate.GivesSchemes :=
  parities_suffice _ _ parities_give_schemes.1

/-- It also gives obfuscators that are families of circuits. -/
theorem any_predicate_gives_circuit_families : NoisyPredicate.GivesCircuitFamilies :=
  parities_suffice _ _ parities_give_circuit_families.1

/-- **The same with distinct positions**, any polynomial stretch, and inverters that fail with probability only n^-c. -/
theorem distinct_positions_give_schemes : DistinctPositions.GivesSchemes :=
  parities_suffice_for_distinct_positions _ _ parities_give_schemes.1

/-- These assumptions, too, give obfuscators that are families of circuits. -/
theorem distinct_positions_give_circuit_families : DistinctPositions.GivesCircuitFamilies :=
  parities_suffice_for_distinct_positions _ _ parities_give_circuit_families.1

end ThreeXors
