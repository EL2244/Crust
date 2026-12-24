# Lean for the proof warden

These modules prove the algebra behind [the interactive warden](../../../notes/zero-knowledge/proof-warden.md): that its interactive oracle proof (IOP) leaves the prover no choice of messages and hides the witness (Section B). The random oracle, the Merkle trees and the protocols are outside the model.

The field has 2^κ elements, with κ a power of two. The names below are in the namespace `WardenIop`. The relation also allows `ng` linear constraints on the wires, and the page uses the case `ng = 0`. The theorems on hiding assume that at most b points are opened, that none of them is zero, and that the b top coefficients have consecutive degrees.

| Module | Theorems | What they say |
| --- | --- | --- |
| `Zerocheck` | `zc_id`, `last_id`, `r_sound`, `zc_sound` | The identities and error bounds of the padded zerocheck. |
| `LogRingSwitch` | `switch_complete`, `switch_sound` | The padded ring switch is complete. Provided that the claim is true or its error differs from the first offset, the switch catches a false claim, a wrong message or a nonzero offset except with probability 2/2^κ per round. In `sound_form`, the challenge η sees to that proviso. |
| `IopEndToEnd` | `complete0`, `sound_form`, `invalid_passes` | Lemma 2 for a fixed committed pair, with the sum of the rounds' errors in place of a bad set for each round. An invalid pair can pass with probability 1/2^κ. |
| `PerfectZeroKnowledge` | `complete`, `valid_add_coin`, `coset_iff`, `pzk`, `pwi` | Honest proofs are accepted, the valid pairs with given wires form a coset, and at good challenges and distinct points every accepting view comes from the same number of pairs (Lemma 3). With repeated points, each view comes from as many pairs for one witness as for another. |
| `AdaptiveZeroKnowledge` | `run_unique`, `zk_adaptive`, `wi_all`, `seen_accepts`, `bad_challenge_leaks` | Against a verifier that picks its challenges adaptively and opens its points after q, and with a prover that stops at a challenge that is not good, every view is as likely for one witness as for another (Lemmas 3 and 4 together). A prover that went on would send an unmasked value. |
| `SealedOracleSoundness` | `mca_fold_soundness`, `avgJ_subset` | For an arbitrary committed table, and given Lemma 1(b), the verifier rarely accepts unless the polynomial q comes from a valid member of the table's list, with canonical messages, that equals the table wherever q agrees with it. |
| `SignerParameters` | `list_bound`, `list_member`, `table_soundness` | Lemma 1, and the same soundness with no hypothesis on the code beyond an arithmetic certificate. |
| `SignerParameters` | `signer_soundness`, `signer_instance` | At the P1 signer parameters the error is at most 2^−129. The hypotheses here and in `wi_all` hold together, for a circuit with two witnesses and a word that is not one. |

`SignerParameters` takes the exceptional challenges and the Johnson bound from [the folder on mutual correlated agreement](../../short-proofs/johnson-correlated-agreement/). The list holds the pairs that agree with the table at 661 of the 2,048 points, and has at most 21 members.

`TernarySplit` extends the ring switch alone to κ = 3·2^n, such as 384, in `TernarySwitch.switch_complete` and `TernarySwitch.switch_sound`, with the same proviso on the first offset.
