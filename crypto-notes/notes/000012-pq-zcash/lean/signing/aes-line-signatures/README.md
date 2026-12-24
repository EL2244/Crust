# Lean for line signatures

These files go with [the page on line signatures](../../../notes/signing/aes-line-signatures.md). They define the verifiers V and V′ as functions of the hash, and prove them complete and knowledge sound against classical queries to a random oracle. The statements to read are in `Verifier.lean`, `Soundness.lean` and `Completeness.lean`. Names without a prefix are in the namespace `AesLineSignature`.

| On the page | In Lean |
|-|-|
| The fields K and E, the embedding of bytes, the basis and the bits of a word | `env`, `word`, `fK_irreducible`, `Env.cont_bij` |
| The cipher and key schedule are those of FIPS 197 in [note 000014](../../../../000014-standards), and equal the rounds on the field of bytes | `aes`, `ks`, `aes_ks`, `aes_eq_fast`, `ks_eq_fast` |
| The example of FIPS 197, and a zero-free pair | `fips`, `zero_free` |
| $\mathcal{N}$ is a bijection and $\mathcal{N}\circ\mathcal{L}=\mathcal{M}$ | `N_bij`, `NL_eq_M` |
| The verifiers depend on the hash only at the points that they list, 165 and 171 in the trees and chains | `Env.V`, `Env.V'`, `Env.V_congr`, `Env.V'_congr`, `Env.calls` |
| The first chain call holds the public key and the message | `Env.first_call` |
| Honest signatures and hints are accepted, for good counters | `Env.sign_accepted`, `Env.hint_accepted`, `Env.valid_slope` |
| Lemma 2: valid witnesses are exactly the traces of zero-free preimages, and one round state gives the preimage, from the round keys | `valid_aes`, `unround_sin` |
| Lemma 3: merging lines, and the identity along a line, which fixes the announced coefficients | `Line.Par.merge_B`, `Line.Par.merge_M`, `Line.Par.Dx_inj`, `Line.Par.Z_line`, `Line.Par.A_unique` |
| Lemma 4: the algebra of the fold | `Z_fold`, `Hs_deg`, `Hs_sum`, `Hc_honest` |
| Lemma 5: the errors of the five rounds, with lists | `Line.Par.round1`, `Line.Par.round2`, `Line.Par.round3`, `Env.host4`, `Env.host5` |
| Lemma 6: the algebra of zero knowledge, for all challenges | `Line.Par.wire_bij`, `Env.views`, `Line.salt_bij`, `Line.salt_hidden` |
| Lemma 7: undoing a link | `OracleChains.Tr.undo_link`, `OracleChains.Tr.step_class_size` |
| Lemma 8: the tail bound | `OracleChains.tail` |
| Theorem 9 | `Env.list_binding`, and `OracleChains.Proto.list_binding` for any protocol whose first message is the trees and that has the three properties listed after the proof, given thresholds for the tail bound |
| Accepted runs that are not Ext, over any set of earlier tree entries, counted if these and the log have no Triple | `Env.sound_log` |
| Without Triple the extractor has at most 2^39 candidates, and under the key data of an AES key and an image, Ext puts a preimage among them | `Env.cands`, `Env.cands_card`, `Env.ext_preimage` |
| Knowledge soundness, under a table of AES keys and images | `line_sound` |

## The model

The hash is a uniform function on twelve words and the addresses of set 0. The attacker is any function from its log to its next query. It wins `line_sound` if the log holds all the calls of an accepted run of V or V′, and the extractor misses. The extractor reads the list of that run's commitment from the log, and undoes one round of AES from the state $s^1$ of each slope. It misses if this gives more than $2^{39}$ candidates, or no preimage.

An arbitrary table, independent of the hash, gives an AES key and an image for every value of the public key, and the extractor reads them there. So the theorem does not cover key data that an owner chooses after querying the hash, or that come from no AES key. The three calls that compute the public key are outside the model; the page fixes them first, which turns honest keys into such a table. The seed is outside too: the signer takes its randomness and its counters as inputs. Most theorems hold for any words and fields with the properties in `Env`, and `env` is the instance of the page.

`list_binding` differs from Theorem 9 in its bookkeeping. Transcripts need not have the verifier's padding or address salts, and a commitment that is Bad in round 1 or 2 counts as lost even if it is Ext, both of which enlarge the event. Calls at level 5 are tree entries whatever their last two words, and Long counts collisions at all addresses outside the trees. `Env.triple192` and `Env.long256` bound these wider events as the page bounds the narrower ones.

There is no signing oracle. The step to unforgeability, the quantum bound and the results on faults are proved on the page only.

## Witnesses and tests

`Witness.lean` shows that the statements are not empty.

- An attacker that fixes a signature with $x\ne 0$ and runs V on it wins each game with probability at least $2^{-140}$, under any key and message (`Env.guess_missed`, `Env.guess_forged`, `Env.guess_lost`). For such a signature and any claims $o'$ and $o$, some hash makes the log of the points that V′ reads meet `Env.Forged` with no earlier tree entries (`fold_forged`). That is the event of `Env.sound_log` apart from its condition on Triples.
- A verifier that does not compare $x$ with the third challenge accepts that attacker's signature with probability at least $2^{-19}$ (`Env.freeX_loses`). The bound of `line_sound` for its 165 queries is below $2^{-120}$ (`bound_165`).
- The hypotheses of completeness hold together (`honest_run`), and two leaves of an honest tree give Ext (`Env.honest_ext`).
- The verifier does not test that the key data come from an AES key. Under data that no AES key and image give, V accepts the signatures of a fixed slope, for every hash and good counters (`free_key_data`).
- The parameters, relation and protocol of `env` meet the hypotheses of Lemmas 3 and 6 and of rounds 1 to 3 in Lemma 5 (`par0_rel0`, `line_good`). Round 3 and Theorem 9 bound events that happen (`points_bad`, `proto0_bounds`).
- The bound of `line_sound` is below 0.65 at $2^{127}$ queries (`bound_127`).

`Vectors.lean` runs the Lean verifiers, instantiated with the BLAKE3 compression function, on the two signatures that [the Rust signer](../../../code/shared/cell-prototype/sigrows/line_vectors.txt) made for our set and on [the hints of its circuit](../../../code/shared/cell-prototype/sigrows/line_hints.txt). Each verifier accepts, each refuses a changed message, and V′ also refuses a changed hint. The program evaluates an equivalent form of the verifiers, with `runV_iff` and `runV'_iff` proving the equivalence. It finishes in around four minutes when started from the folder `lean`:

    V=../code/shared/cell-prototype/sigrows
    python3 build.py --exe signing/aes-line-signatures/Vectors.lean $V/line_vectors.txt $V/line_hints.txt
