import NoQuantumKEM.Sanity.Circuits
import NoQuantumKEM.Sanity.Commitment.Decoding
import NoQuantumKEM.Sanity.Commitment.Rewinding
import NoQuantumKEM.Sanity.Eavesdroppers
import NoQuantumKEM.Sanity.GoldreichLevin
import NoQuantumKEM.Sanity.InTheClear
import NoQuantumKEM.Sanity.Probabilities
import NoQuantumKEM.Sanity.SignState

/-!
# Tests of the definitions

No result of the paper depends on these files. Each answers a doubt about the model.

- `Probabilities`: the values of the experiments lie between 0 and 1, and an adversary has no advantage against a
  ciphertext that does not depend on the plaintext. The permutations with which she wins form a measurable set. (That
  `randomPermutation` is a probability measure, and gives a permutation almost surely, is proved in
  `BlackBox/RandomPermutation`.)
- `Eavesdroppers`: Eve cannot cheat. Without queries she can only guess the key of the silly scheme of Section 4.1, in
  each of the experiments, and without the bound on the keys Theorem 1.1 is false.
- `SignState`: the secret key can be a superposition, such as the sign state of Section 2.
- `Circuits`: every quantum circuit with oracle gates is an algorithm of the model, or a reduction if it also has gates
  for an adversary, be it a channel or a unitary with its inverse.
- `InTheClear`: the hypotheses of Corollary 11.2(a), and both definitions of a black-box construction (from the
  identity function), can be met.
- `GoldreichLevin`: a reduction can learn from its adversary over many rounds, and a rewinding reduction can run its
  adversary in superposition, forwards and backwards.
- `Commitment`: the scheme that hides a bit behind the Goldreich–Levin predicate is efficient and has a reduction of
  each kind, for all functions and all adversaries. It fails Definition 11.1 only because it cannot decrypt.
-/
