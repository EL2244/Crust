# Theorems of this folder

Design or topic: The crate rotatable-vrf: keys, labels, direct proofs and rotations.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`verifies`](Main.lean#L11) | [`ForAll`](Statement.lean#L110) | On all byte strings, public keys parse, and key proofs and direct proofs are accepted, exactly as in the byte-level model. | 6304 |
| [`refuses`](Main.lean#L12) | [`ForAll`](Statement.lean#L110) | A key proof or a direct proof parsed for the other size of key is refused. | 5315 |
| [`audits`](Main.lean#L13) | [`ForAll`](Statement.lean#L110) | On all keys, lists of labels and byte strings, the auditor accepts a rotation exactly as the model does. | 9157 |
| [`evaluates`](Main.lean#L14) | [`ForAll`](Statement.lean#L110) | Key generation, the encodings of secret keys, labels and relabelling are the model's. | 3097 |
| [`proves`](Main.lean#L15) | [`ForAll`](Statement.lean#L110) | The key proof and the direct proof are the model's bytes, at the coins that the generator gives. | 7438 |
| [`rotates`](Main.lean#L16) | [`ForAll`](Statement.lean#L110) | On true rows, the rotation proof is the model's, also when the working memory is used again. | 13247 |
| [`stops`](Main.lean#L17) | [`ForAll`](Statement.lean#L110) | A generator that returns an error at a length that the crate asks for gives no key and no proof. | 12882 |
| [`total`](Main.lean#L18) | [`ForAll`](Statement.lean#L110) | On all lists of labels the rotation prover returns, and keys of two sizes, lists that fit no shard and proofs parsed for another shape are refused. | 13990 |
| [`provesBy`](Main.lean#L19) | [`ProvesBy`](Statement/Total.lean#L19) | The prover with free messages is the model's when it is given the model's messages. | 1111 |
| [`values`](Main.lean#L20) | [`ForAll`](Statement.lean#L110) | A proof that a prover returns is read back from its bytes, and keys and proofs that are read are written as they came. | 13642 |
| [`clones`](Main.lean#L21) | [`Clones`](Statement/Values.lean#L32) | Clones of labels, public keys and proofs are equal to their sources. | 180 |
| [`served`](Main.lean#L10) | [`Served`](Statement/Calls.lean#L56) | Every table is computed by some outside calls. | 118 |
| [`joined`](Main/Games.lean#L9) | [`Joined`](Statement/Joined.lean#L13) | The claims hold with the crate's own hash functions, on SHAKE. | 17348 |
| [`complete`](Main/Games.lean#L10) | [`ForAll`](Statement.lean#L110) | For all keys, inputs and coins, the code gives a proof unless the table stalls, and accepts it with the model's labels. | 14177 |
| [`honest`](Main/Games.lean#L12) | [`ForAll`](Statement.lean#L110) | In the games on honest keys no proof of the code fails, and none is missing unless the table stalls. | 11137 |
| [`seldom_all`](Proof/Games/Stalls.lean#L27) | [`Seldom`](Statement/Games.lean#L71) | The share of tables that stall at some digest is at most 2^256 (1 - p)^(2^32), where p is the chance that a counter passes. | 242 |
| [`figure`](Proof/Games/Figure.lean#L89) | [`Figure`](Statement/Games.lean#L72) | That share is at most 2^-128. | 206 |
| [`knows`](Main/Games.lean#L14) | [`InRom`](Statement/Games.lean#L144) | With a random oracle, proofs that the code accepts yield keys that bear their claims out, up to 3N/2^128 + 7N²/2^256. | 10062 |
| [`unique`](Main/Games.lean#L15) | [`InRom`](Statement/Games.lean#L144) | At one size of key, a fork costs that error and the chance of a named program that finds two keys for one hashed seed. | 12311 |
| [`apart`](Main/Games.lean#L16) | [`InRom`](Statement/Games.lean#L144) | So do two names with one label under one key, beside (q + 2)²/2^321. | 12311 |
| [`moves`](Main/Games.lean#L17) | [`InRom`](Statement/Games.lean#L144) | So does an audited row that holds one of a name's two labels without the other. | 12314 |
| [`games`](Main/Games.lean#L18) | [`Games`](Statement/Games.lean#L188) | All claims of Statement/Games.lean, with the facts that give them content. | 17709 |
| [`hidden`](Main/Games.lean#L20) | [`InRom`](Statement/Games.lean#L144) | With fresh coins and true rows, the code's proofs are simulated without the keys, unless a query holds them. | 14437 |
| [`privacy`](Main/Games.lean#L21) | [`InRom`](Statement/Games.lean#L144) | Theorem 2 holds for a directory whose keys, labels and proofs the code makes, at a named reduction to the weak PRF. | 14781 |
| [`constants`](Proof/Constants.lean#L41) | [`Constants`](Statement/Constants.lean#L18) | Labels and public keys have 40 and 56 bytes, the limits on labels and shards are 2^16, 2^15 and 2^20, a public key tells its size and parity, and a clone is the value itself. | 236 |
| [`draws`](Witness.lean#L22) | [`Draws`](Statement.lean#L37) | A generator that reads a tape meets Draws. | 80 |
| [`reads`](Witness.lean#L25) | [`Reads`](Statement.lean#L35) | Slices of bytes meet Reads. | 7 |
| [`keys_exist`](Witness.lean#L29) |  | Each table has keys of each size and parity that meet IsSecret and IsPub. | 449 |
| [`honest_key`](Witness.lean#L41) |  | A proof of knowledge that the code writes is accepted by the code. | 6854 |
| [`honest_labels`](Witness.lean#L52) |  | A direct proof that the code writes is accepted, and the verifier returns the labels of the inputs. | 7550 |
| [`honest_rotation`](Witness.lean#L64) |  | A rotation proof that the code writes for the labels of the rotator is accepted. | 13345 |
| [`writes_any`](Witness.lean#L85) |  | Where the first counter passes, the code writes a rotation proof for any two lists of 2^15 labels. | 12565 |
| [`accepted`](Witness.lean#L125) |  | On some table the code writes a proof of knowledge and accepts it. | 4760 |
| [`verify_eq`](Witness/Mutant.lean#L64) |  | The verifier is the replay followed by the comparison of the challenge and the check of the work. | 3247 |
| [`mutant_fails`](Witness.lean#L132) | [`ForAll`](Statement.lean#L110) | Without the comparison of the challenge, the verifier fails its claim. | 5596 |
| [`short_draws`](Witness/Failures.lean#L11) | [`Draws`](Statement.lean#L37) | A tape that returns an error at its end meets Draws. | 83 |
| [`short_fails`](Witness/Failures.lean#L15) | [`Fails`](Statement/Failures.lean#L7) | It meets Fails exactly when it is asked for more than it has. | 81 |
| [`stopped`](Witness/Failures.lean#L23) |  | A tape that ends after the key gives no key pair, and a tape of 223 bytes gives no proof. | 5930 |
| [`unencoded`](Witness/Values.lean#L18) |  | The values that the provers return are accepted without an encoding. | 13204 |
| [`misshapen`](Witness/Values.lean#L49) | [`Reread`](Statement/Values.lean#L11) | Control: a value with a string too many or too few is not read back. | 828 |
| [`mean_pin`](Witness/Games.lean#L13) | [`Mean`](Statement/Games.lean#L20) | A game that is always won has no mean below 1. | 26 |
| [`runs`](Witness/Games.lean#L15) |  | Some tables do not stall. | 233 |
| [`sizes`](Witness/Games.lean#L21) |  | The error of extraction alone is below 2^-62 at 2^64 calls, and below 2^-26 at 2^100. | 6 |
| [`looks`](Witness/Games.lean#L26) |  | On tables that do not stall, a lookup is accepted. | 8770 |
| [`needs_keys`](Witness/Games.lean#L38) |  | Control: with no key extracted, the test of the game on extraction is met. | 9002 |
| [`needs_audit`](Witness/Games.lean#L46) |  | Control: without the audit, a row holds one label without the other. | 11028 |
| [`together`](Witness/Games.lean#L60) |  | An honest rotation and two honest lookups are accepted together. | 11028 |
| [`recovers_none`](Witness/Hiding.lean#L27) |  | A client that orders one proof of knowledge and tests the reply recovers nothing. | 1528 |
| [`appended`](Witness/Hiding.lean#L110) |  | Control: a server that appends the secret key to its proofs is told apart. | 14417 |
| [`overwritten`](Witness/Hiding.lean#L117) |  | Control: so is a server that writes the key over the salt, which keeps the length. | 14417 |
| [`appended_any`](Witness/Orders.lean#L72) |  | Control: for each order within the limits, of any kind, a server that appends anything to its proofs is told apart. | 14419 |
| [`keygen_pin`](Witness/Pins.lean#L10) |  | For all outside calls, the key pair of the games is the one that generate and to_bytes return. | 10770 |
| [`eval_pin`](Witness/Pins.lean#L15) |  | The label of the games is the one that label returns. | 10770 |
| [`prove_pin`](Witness/Pins.lean#L17) |  | The proof of the games is the one that prove and to_bytes return, and an error gives none. | 10770 |
| [`verify_pin`](Witness/Pins.lean#L24) |  | The output of the games' verifier is the label at the input's place in the crate's verdict. | 10770 |
| [`verdict_pin`](Witness/Pins.lean#L29) |  | The verdict is that of the crate's parsers and verifiers. | 8497 |
| [`proof_pin`](Witness/Pins.lean#L39) |  | The server's proof is the bytes that the crate's provers write. | 12847 |
| [`parts_pin`](Witness/Privacy.lean#L12) |  | For all outside calls, the keys and labels of the directory's back are those that the crate returns. | 1213 |
| [`back_pin`](Witness/Privacy.lean#L20) |  | The back replies with these values, and orders the proof that the statement names. | 1286 |
| [`back_met`](Witness/Privacy.lean#L44) |  | On each table the back makes a key of the right parity, and shows its public key and its labels. | 1583 |
| [`directory_pin`](Witness/Privacy.lean#L57) |  | The privacy game runs the crate, and the challenge's label is that of the name that the bit picks. | 13101 |
| [`key_tells`](Witness/Privacy.lean#L68) |  | Control: the key tells two names apart, unless they share a hash. | 1287 |
| [`blur_size`](Witness/Privacy.lean#L78) |  | With 12 generations, 2^40 proofs, 2^64 calls and 2^22 counters, the error beside the weak PRF is below 2^-57. | 9 |
| [`refusal_pin`](Witness/Pins.lean#L51) |  | An error of a parser is a refusal, and the audit is the crate's three calls. | 8497 |
| [`silence_pin`](Witness/Pins.lean#L63) |  | An error of a parser or a prover gives no proof, and so do false rows. | 12847 |
| [`serving_pin`](Witness/Pins.lean#L78) |  | For all clients, the server passes hash calls on, refuses large orders, and answers the others with that proof at uniform coins. | 12898 |
| [`pins_met`](Witness/Met.lean#L12) |  | The premises of the pins on keys, labels and proofs are met on tables that do not stall. | 6755 |
| [`proofs_met`](Witness/Met.lean#L65) |  | So are those of the pins on verdicts and on the server's proofs. | 14038 |
| [`serving_met`](Witness/Met.lean#L129) |  | Each order within the limits is answered at all coins, and there are orders of both kinds. | 12916 |
| [`refusals_met`](Witness/Met.lean#L140) |  | The parsers refuse the empty string. | 1352 |
| [`error_met`](Witness/Met.lean#L191) |  | On some table the prover returns an error. | 6327 |
| [`kinds_read`](Witness/Reads.lean#L13) |  | The claims range over all tables, families of outside calls and sizes, and over the crate's own hash functions. | 2255 |
| [`games_read`](Witness/Reads.lean#L18) |  | For all families of outside calls, each claim bounds the game of the code's scheme, verdict or server. | 15619 |
| [`code_reads`](Witness/Reads.lean#L41) |  | The tests of the games read the crate's verdict. | 11233 |
| [`large_iff`](Witness/Terms.lean#L10) | [`large`](Statement/Hiding.lean#L17) | The server takes at most D names a proof and 2^20 rows a shard. | 9 |
| [`leak_size`](Witness/Terms.lean#L13) |  | The error of hiding is below 2^-62 at 2^64 calls and 2^30 orders. | 6 |
| [`binds_one`](Witness/Terms.lean#L19) |  | One key named twice does not break binding. | 188 |
| [`holds_read`](Witness/Terms.lean#L25) |  | An accepted claim means that keys of the set open the public keys and give the labels. | 342 |
| [`hiding_read`](Witness/Terms.lean#L35) |  | The two terms of hiding are the model's ideal game and its guess. | 1529 |
| [`within_iff`](Witness/Terms.lean#L39) | [`Within`](Statement/Games.lean#L134) | The budget bounds all calls, the number of proofs and the names in each. | 48 |
| [`within_met`](Witness/Terms.lean#L42) |  | An attacker with one call and one proof is within the budget 1, 1, and within no smaller one. | 55 |
| [`keeps`](Witness/Terms.lean#L49) | [`Keeps`](Statement.lean#L100) | A rotator keeps itself and may change its working memory, but not its key. | 96 |
| [`order_read`](Witness/Terms.lean#L52) |  | The simulator is told public keys, hashed names and labels. | 352 |
| [`asker_read`](Witness/Terms.lean#L65) |  | Hash calls are passed on, and an order within the limits asks the model's prover once. | 369 |
