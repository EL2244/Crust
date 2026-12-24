# Theorems of this folder

Design or topic: Key transparency with private labels and key rotation.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`Lists.complete`](Main/List.lean#L113) | [`Complete`](Statement/ListProof.lean#L191) | The honest prover of the list proof meets every requirement, on all pads and challenges. | 231 |
| [`sound`](Main/List.lean#L63) | [`Sound`](Statement/ListProof.lean#L194) | Round by round, a false list stays doomed for all but two values of each challenge, for any point as witness. | 190 |
| [`quadratic`](Main/List.lean#L158) | [`Quadratic`](Statement/ListProof.lean#L196) | If the key bits are affine, the sumcheck's requirements have degree 2 in the witness and the pads. | 171 |
| [`bitwise`](Main/List.lean#L175) | [`Bitwise`](Statement/ListProof.lean#L200) | If the key constraints force bits, so do the list proof's. | 166 |
| [`count`](Main/List.lean#L228) | [`Count`](Statement/ListProof.lean#L204) | The prover sends 2ν + 2⌈log₂ G⌉ + 3 elements a depth, each with a pad of its own. | 26 |
| [`passLoop`](Main/List.lean#L178) | [`PassLoop`](Statement/ListProof.lean#L32) | The weights after step 1 are those of the code's loop, last gate first. | 37 |
| [`graded`](Witness/List.lean#L48) | [`Graded`](../Vole/Statement/Rel.lean#L30) | Witness: the premises on degrees and bits hold for a small family. | 198 |
| [`Witness.honest`](Witness/List.lean#L55) | [`Holds`](../Vole/Statement/Rel.lean#L39) | Witness: an honest run passes. | 253 |
| [`refused`](Witness/List.lean#L58) | [`False`](../Vole/Statement/Rel.lean#L55) | Witness: a list with a false row dooms every point. | 234 |
| [`long_list`](Witness/List.lean#L62) | [`Holds`](../Vole/Statement/Rel.lean#L39) | Broken: rows beyond 2^ν are not checked. | 255 |
| [`no_last`](Witness/List.lean#L71) | [`Passes`](Witness/List.lean#L67) | Broken: without the last claim any list passes. | 171 |
| [`no_product`](Witness/List.lean#L106) | [`Passes`](Witness/List.lean#L67) | Broken: without A·B = p′ a false row passes. | 215 |
| [`padded`](Proof/Wrapper.lean#L45) | [`Padded`](Statement/Wrapper.lean#L12) | At each list of challenges the honest messages are the simulator's at shifted pads. | 222 |
| [`joins`](Main/Joined.lean#L34) | [`Joins`](Statement/Joined.lean#L55) | Systems for several shapes of statement join, and their errors add up, for extraction against programs that read no guesses. | 256 |
| [`paddedSized`](Main/AsconSystem.lean#L13) | [`PaddedSized`](Statement/AsconSystem.lean#L40) | ref.py's two parameter sets meet the page's sizes. | 292 |
| [`asconRounds`](Main/AsconSystem.lean#L31) | [`AsconRounds`](Statement/AsconSystem.lean#L137) | Bounds on the rounds of the rotation, anchor and carry proofs. | 689 |
| [`asconExact`](Proof/AsconKeys.lean#L52) | [`AsconExact`](Statement/AsconKeys.lean#L41) | Ascon's key check and call check are exact on bits and of degree 9, for both key sizes. | 213 |
| [`exact`](Proof/AesKeys.lean#L245) | [`Exact`](Statement/AesKeys.lean#L93) | AES's key check and call check are exact on bits and of degree 15. | 350 |
| [`live`](Proof/AesKeys.lean#L288) | [`Live`](Statement/AesKeys.lean#L95) | No honest string of an AES key is zero. | 335 |
| [`Transparency.theorem1`](Main/Directory.lean#L9) | [`Theorem1`](Statement/Wrapper.lean#L66) | Theorem 1: extraction fails with chance at most 3N/2^128 + 7N²/2^256, where N counts all calls. | 865 |
| [`joinsComplete`](Main/Joined.lean#L52) | [`JoinsComplete`](Statement/Joined.lean#L64) | The joined system is complete on the listed shapes. | 175 |
| [`Transparency.serves`](Main/Directory.lean#L21) | [`Serves`](Statement/Directory.lean#L35) | The directory's system has fresh coins, keeps its counts and extracts both keys. | 1045 |
| [`completes`](Main/Directory.lean#L38) | [`Completes`](Statement/Directory.lean#L46) | It is complete on the listed shapes unless no counter passes. | 1003 |
| [`auditAscon`](Main/AsconSystem.lean#L57) | [`AuditAscon`](Statement/AsconSystem.lean#L172) | The audit of section 2 for the Ascon directory. | 1778 |
| [`theorem3Ascon`](Main/AsconSystem.lean#L68) | [`Theorem3Ascon`](Statement/AsconSystem.lean#L186) | Theorem 3 for the anchored directory at ref.py's parameters. | 1999 |
| [`auditAes`](Main/AesSystem.lean#L29) | [`AuditAes`](Statement/AesSystem.lean#L39) | The audit of section 2 for the AES directory. | 1890 |
| [`fits`](Witness/Systems.lean#L7) | [`Exact`](Statement/Keyed.lean#L20) | Witness: the constraints fit the two parameter sets. | 763 |
| [`Witness.served`](Witness/Systems.lean#L12) |  | Witness: each job has true statements that are served. | 787 |
| [`Witness.figure`](Witness/Systems.lean#L25) |  | Witness: the error of extraction is small at the page's sizes. | 265 |
| [`stuck`](Main/Directory.lean#L37) | [`Stuck`](Statement/Directory.lean#L53) | The simulator gives up only if all counters fail. | 329 |
| [`theorem1Quantum`](Main/Quantum.lean#L7) | [`Theorem1Quantum`](Statement/Wrapper.lean#L71) | With a hash for each round, a false list is accepted against quantum queries with chance at most W/2^129 plus the bound for digests at the share 3/2^128. | 901 |
| [`hides`](Main/Hiding.lean#L6) | [`Hiding`](Statement/Wrapper.lean#L82) | Hiding: a simulator with no witness fails on a right guess or with chance tq/2^128 plus salt, counter and collision terms. | 893 |
| [`Transparency.conceals`](Main/Hiding.lean#L7) | [`Conceals`](Statement/Directory.lean#L42) | The directory's system hides up to a guess at both keys. | 1060 |
| [`theorem2Ascon`](Main/Hiding.lean#L8) | [`Theorem2Ascon`](Statement/AsconSystem.lean#L160) | Theorem 2 for the Ascon directory at ref.py's parameters, for both key sizes. | 1867 |
| [`theorem2Aes`](Main/Hiding.lean#L9) | [`Theorem2Aes`](Statement/AesSystem.lean#L26) | Theorem 2 for the AES directory at ref.py's parameters. | 1969 |
| [`theorem3KnownAscon`](Main/AsconSystem.lean#L80) | [`Theorem3KnownAscon`](Statement/AsconSystem.lean#L198) | Theorem 3 for the anchored directory with both keys extracted before the challenge. | 2008 |
| [`theorem4Ascon`](Main/Hiding.lean#L10) | [`Theorem4Ascon`](Statement/AsconSystem.lean#L213) | Theorem 4 for the anchored directory at ref.py's parameters. | 2143 |
| [`theorem4ManyAscon`](Main/Hiding.lean#L11) | [`Theorem4ManyAscon`](Statement/AsconSystem.lean#L229) | The same with one step under many keys. | 2146 |
| [`quantumFigure`](Main/Quantum.lean#L30) | [`QuantumFigure`](Statement/Wrapper.lean#L77) | For a rotation of 2^18 Ascon labels that bound is at most 1/2 up to the work 2^117, and 4W/2^128 up to 2^100. | 6 |
| [`onBits`](Proof/Wrapper.lean#L49) | [`OnBits`](Statement/Wrapper.lean#L14) | On keys made of bits, the relation of the list proof says that the constraints on the keys hold and the Boolean circuit accepts every row. | 55 |
| [`theorem1Running`](Main/Running.lean#L9) | [`Theorem1Running`](Statement/Running.lean#L18) | On a running transcript a false list is accepted against quantum queries with chance at most 3W/2^128, with no term for digests. | 903 |
| [`runningComplete`](Main/Running.lean#L26) | [`RunningComplete`](Statement/Running.lean#L23) | On a running transcript an honest list proof fails only if no counter passes. | 835 |
| [`running`](Witness/Running.lean#L25) |  | Witness: at ref.py's sizes transcripts can be written, the premises hold, and the family has true and false lists. | 533 |
| [`hiddenCounts`](Main/HiddenCounts.lean#L259) | [`HiddenCounts`](Statement/HiddenCounts.lean#L22) | The proofs and entries of the server, and the calls of Theorem 4's distinguishers to each family of oracles, by the attacker's counts. | 567 |
| [`makes`](Witness/Correct.lean#L86) | [`Makes`](Statement/HiddenCounts.lean#L16) | Pin: those counts take each kind of call and each family of oracles apart. | 88 |
| [`Anchored.correct`](Main/Correct.lean#L203) | [`Correct`](Statement/Correct.lean#L82) | For any attacker and tables the anchored server proves true statements, and if all proofs are made and epochs are in order it passes the audits once no anchor check is due, and gives true histories, which are accepted unless labels collide. | 501 |
| [`Agreement.correct`](Main/Rotatable.lean#L125) | [`Correct`](Statement/Correct.lean#L128) | For any attacker and tables the rotatable directory proves true statements, and if all proofs are made and hashed inputs differ it passes the audit, and its lookups are accepted and show the true leaf. | 256 |
| [`Transparency.onTables`](Proof/Correct/Along.lean#L188) | [`OnTables`](Statement/Correct.lean#L25) | Each run on random oracles is a run on some tables. | 53 |
| [`Anchored.onTables`](Main/Correct.lean#L218) | [`OnTables`](Statement/Correct.lean#L101) | Each run on the oracles of Theorem 4 is a run on tables of the form that correctness takes. | 93 |
| [`Anchored.Small.correct_run`](Witness/Correct.lean#L58) |  | Witness and control: a run through a rotation meets the premises of correctness, and with two entries of a name in one epoch the lookup is refused. | 480 |
| [`vacant`](Witness/Correct.lean#L80) |  | Pin: an accepted lookup ends at a vacant label, so the exception for collisions is exact. | 75 |
| [`Agreement.Small.correct_run`](Witness/Correct.lean#L97) |  | Witness: a run of insertion, lookup, rotation and lookup meets the premises of correctness. | 215 |
| [`lemma1`](Main/Labels.lean#L64) | [`Lemma1`](Statement/Labels.lean#L60) | An alternating rotation, in either direction, accepts exactly the pairs of labels of one input. | 28 |
| [`lemma1_block`](Main/Labels.lean#L65) | [`Lemma1Block`](Statement/Labels.lean#L64) | The same for the AES form. | 18 |
| [`presence`](Main/Labels.lean#L66) | [`Presence`](Statement/Labels.lean#L81) | An audited alternating rotation gives each name the same entry or none. | 34 |
| [`presence_block`](Main/Labels.lean#L68) | [`PresenceBlock`](Statement/Labels.lean#L85) | The same for the AES form. | 24 |
| [`distinct`](Main/Labels.lean#L70) | [`Distinct`](Statement/Labels.lean#L89) | Labels collide only if the hashed or padded inputs do. | 19 |
| [`mustMove`](Main/Move.lean#L40) | [`MustMove`](Statement/Move.lean#L21) | With at most 2^κ private keys, M of N uniform entries stay with probability at most 2^κ C(N, M) ε^M ≤ 2^κ (eNε/M)^M. | 14 |
| [`mustMove_figure`](Main/Move.lean#L72) | [`MustMoveFigure`](Statement/Move.lean#L27) | With 2^256 keys that each keep a share 2^-40, more than 50 of 10^11 entries stay with probability at most 2^-128. | 14 |
| [`lemma2`](Main/Simulator.lean#L32) | [`Lemma2`](Statement/Simulator.lean#L64) | A simulator that programs only the hash passes with probability at most 1/2 plus half the chance of the finder of two keys. | 81 |
| [`realPasses`](Main/Simulator.lean#L80) | [`RealPasses`](Statement/Simulator.lean#L134) | The real servers of both designs pass, except when two inputs have one hash. | 139 |
| [`rotation_ok`](Main/AsconNets.lean#L47) | [`Rotation`](Statement/AsconNets.lean#L132) | The Ascon rotation circuit accepts exactly the rows of Lemma 1, with 24 depths of 320 AND gates and 1,368 messages, for both key sizes. | 298 |
| [`anchor_ok`](Main/AsconNets.lean#L84) | [`Anchor`](Statement/AsconNets.lean#L138) | The anchor circuit accepts exactly the rows of the anchor check, with 15,360 AND gates and 2,076 messages. | 310 |
| [`carry_ok`](Main/AsconNets.lean#L175) | [`Carry`](Statement/AsconNets.lean#L145) | The carry circuit accepts exactly the rows of the carry check, with 35,200 AND gates and 2,108 messages. | 337 |
| [`short`](Main/AsconNets.lean#L178) | [`Short`](Statement/AsconNets.lean#L150) | With 128-bit keys E is d-symmetric's function. | 126 |
| [`aesRotation_ok`](Main/AesNet.lean#L176) | [`AesRotation`](Statement/AesNet.lean#L83) | AES-128 is a permutation, and its rotation circuit accepts exactly the rows of Lemma 1, with 11,520 AND gates in 40 depths and 2,240 messages. | 360 |
| [`Transparency.privacy`](Main/Privacy.lean#L15) | [`Privacy`](Statement/Privacy.lean#L224) | Theorem 2 for any labelling and any proof system with fresh coins that hides up to a guess. | 375 |
| [`Transparency.counts`](Main/Counts.lean#L96) | [`Counts`](Statement/Counts.lean#L9) | The distinguisher's queries for proofs, labels, input hashes and guesses, by the calls of any front. | 226 |
| [`passes`](Main/Counts.lean#L124) | [`Passes`](Statement/Counts.lean#L21) | Its calls to the oracles of key generation and all calls passed on, for the front of the game. | 274 |
| [`fresh_alternating`](Main/Fresh.lean#L5) | [`Fresh`](Statement/Rotatable.lean#L63) | One generation of the alternating VRF is exactly the weak PRF game at the named reduction. | 188 |
| [`fresh_block`](Main/Fresh.lean#L6) | [`Fresh`](Statement/Rotatable.lean#L111) | One generation of the AES form is exactly the PRP game at the named reduction. | 178 |
| [`fresh_anchored`](Main/Fresh.lean#L7) | [`Fresh`](Statement/Even.lean#L32) | One generation of the anchored directory is exactly the weak PRF game at the named reduction. | 217 |
| [`ideal_binding`](Main/Ideal.lean#L6) | [`Binding`](Statement/Ideal.lean#L44) | For an ideal permutation two keys that agree at a point are found with chance at most (q + 2)²/2^320, or (q + 2)²/2^312 with 136-bit keys. | 55 |
| [`ideal_few`](Main/Ideal.lean#L7) | [`Few`](Statement/Ideal.lean#L55) | All but a share 2^-326 of the permutations, or 2^-286 with 136-bit keys, give no public key more than four keys. | 23 |
| [`ideal_sums`](Main/Ideal.lean#L8) | [`Sums`](Statement/Ideal.lean#L62) | Almost all permutations meet the assumption on sums with 2^-159, for all sets of at most 2^40 links at once. | 26 |
| [`inverse_sums`](Main/Ideal.lean#L9) | [`InverseSums`](Statement/Ideal.lean#L71) | Inverses of a uniform affine image sum to zero with chance below 2^-134. | 10 |
| [`ascon_sized`](Main/Ideal.lean#L5) | [`AsconSized`](Statement/Ideal.lean#L37) | Ascon's maps for keys of 128 and 136 bits have the sizes that these bounds ask for. | 122 |
| [`Toy.premises`](Witness/Privacy.lean#L79) | [`Premises`](Witness/PrivacySpec.lean#L52) | Witness: the premises of Theorem 2 hold together on a toy, and an honest run of insertion, lookup, rotation and lookup is served. | 330 |
| [`allowed`](Witness/Privacy.lean#L61) | [`Allowed`](Witness/PrivacySpec.lean#L70) | Pin: the thefts, lookups and rotations that the game allows are served. | 231 |
| [`Toy.broken`](Witness/Privacy.lean#L40) | [`Broken`](Witness/PrivacySpec.lean#L110) | Control: nine attacks gain nothing in the game and win for certain once one bar is lifted, labels stay on the first key, or a proof shows the new key. | 273 |
| [`Toy.budget`](Witness/Privacy.lean#L90) | [`Budget`](Witness/PrivacySpec.lean#L122) | Pin: the counts of queries and proofs are met exactly by a listed run. | 41 |
| [`oneGeneration`](Witness/Privacy.lean#L92) | [`OneGeneration`](Witness/PrivacySpec.lean#L129) | Pin: the game of one generation and the bound on stray keys take listed values on the toy. | 137 |
| [`Toy.inhabited`](Witness/Privacy.lean#L100) |  | The types of the privacy game have members. | 93 |
| [`aes_vector`](Witness/AesVector.lean#L7) |  | The AES under the rotation circuit gives the vector of FIPS 197, appendix C.1. | 163 |
| [`keyless_loses`](Witness/Fresh.lean#L14) |  | Control: a cipher that ignores its key loses one generation, and so the weak PRF game. | 171 |
| [`ideal_cipher`](Witness/Fresh.lean#L28) |  | Witness: with a uniform permutation as the cipher, one generation of the AES form is perfect. | 144 |
| [`reserved_loses`](Witness/Fresh.lean#L34) |  | Control: a padding that hits a reserved block loses, whatever the cipher. | 144 |
| [`page_padding`](Witness/Fresh.lean#L52) |  | Witness: inputs of 96 bits, padded with zeros to blocks of 128 bits, miss two reserved blocks. | 6 |
| [`false_parity`](Witness/Labels.lean#L16) |  | Control: if a row is read from a generation that is not odd, an accepted row does not keep the input. | 17 |
| [`tight`](Witness/Labels.lean#L32) | [`Private`](Statement/Move.lean#L13) | Witness: the bound on labels that stay is met by one key that keeps half of the inputs. | 9 |
| [`not_private`](Witness/Labels.lean#L40) |  | Control: a key that is not private keeps all entries. | 7 |
| [`large_keys`](Witness/Labels.lean#L43) |  | Control: keys as large as the directory keep all entries. | 9 |
| [`half`](Witness/Labels.lean#L74) | [`Blind`](Statement/Simulator.lean#L36) | Witness: with binding keys a simulator passes with chance 1/2, so Lemma 2 is tight. | 77 |
| [`unbound`](Witness/Labels.lean#L77) | [`Blind`](Statement/Simulator.lean#L36) | Control: without binding a simulator always passes. | 77 |
| [`ascon_rows`](Witness/Nets.lean#L10) | [`Accepts`](Statement/Circuit.lean#L41) | Witness: the Ascon circuit accepts the labels of two inputs exactly when the inputs are equal. | 285 |
| [`aes_rows`](Witness/Nets.lean#L16) | [`Accepts`](Statement/Circuit.lean#L41) | Witness: the AES circuit accepts the labels of two inputs exactly when the inputs are equal. | 348 |
| [`anchor_rows`](Witness/Nets.lean#L22) | [`anchorOk`](Statement/Anchored.lean#L31) | Witness: each key, name and points give exactly one anchor that passes. | 12 |
| [`field`](Witness/Ideal.lean#L10) |  | Witness: a field of the size that the bounds for an ideal permutation take exists. | 5 |
| [`bare_output_loses`](Witness/Ideal.lean#L36) |  | Control: with no key on the output side the weak PRF is lost. | 56 |
| [`keyless_unbound`](Witness/Ideal.lean#L52) |  | Control: with no key in the cipher binding is lost. | 44 |
| [`keyless_many`](Witness/Ideal.lean#L61) | [`Few`](Statement/Anchored.lean#L49) | Control: with no key in the cipher all keys open a public key. | 10 |
| [`empty_share`](Witness/Ideal.lean#L66) | [`Sums`](Statement/Anchored.lean#L46) | Control: with empty shares the assumption on sums fails. | 18 |
| [`affine_cancels`](Witness/Ideal.lean#L71) |  | Control: without the inversion an affine map of links cancels. | 0 |
| [`lemma3`](Main/Histories.lean#L4) | [`Lemma3`](Statement/Histories.lean#L40) | Given the keys, an accepted lookup in an audited generation starts at the label of the hashed name, unless a listed break holds. | 145 |
| [`Anchored.lemma4`](Main/Histories.lean#L5) | [`Lemma4`](Statement/Histories.lean#L48) | Given the keys, an accepted rotation pairs old and new anchors by walks through updates, unless the challenge is bad or binding breaks. | 136 |
| [`Anchored.grows`](Main/Histories.lean#L6) | [`Grows`](Statement/Histories.lean#L80) | Given the keys, the earlier history is the part of the later one up to its epoch, or an end of it for a client that stops early, unless a challenge is bad or a listed break holds. | 199 |
| [`current`](Main/Histories.lean#L7) | [`Current`](Statement/Histories.lean#L87) | Where the histories agree, a lookup of the current key alone opens a record, and it is the last one of the full history up to its epoch. | 130 |
| [`Anchored.theorem3`](Main/Histories.lean#L8) | [`Theorem3`](Statement/Histories.lean#L111) | A server forks with at most the error of extraction, the error on sums and the chance of a named finder, whose calls are counted. | 382 |
| [`Rooted.grows`](Main/Histories.lean#L9) | [`Grows`](Statement/Rooted.lean#L39) | Given the keys, histories grow for clients that see only roots and paths, unless a challenge is bad or a listed break holds. | 251 |
| [`Rooted.theorem3`](Main/Histories.lean#L10) | [`Theorem3`](Statement/Rooted.lean#L44) | The game of Theorem 3 for such clients. | 433 |
| [`Anchored.theorem3_known`](Main/Histories.lean#L11) | [`Theorem3Known`](Statement/Known.lean#L52) | With both keys extracted before the challenge, the error on sums counts once for each challenge. | 392 |
| [`Rooted.theorem3_known`](Main/Histories.lean#L12) | [`Theorem3Known`](Statement/Known.lean#L56) | The same for clients that see only roots and paths. | 445 |
| [`one_root`](Main/Trees.lean#L4) | [`OneRoot`](Statement/Merkle.lean#L65) | Two accepted paths for one label under one root show the same leaf and key, unless the hash breaks at a listed point. | 30 |
| [`Merkle.complete`](Main/Trees.lean#L5) | [`Complete`](Statement/Merkle.lean#L69) | The true path is accepted and shows what the tree holds. | 38 |
| [`binds`](Main/Trees.lean#L6) | [`Binds`](Statement/Merkle.lean#L72) | An accepted path shows the leaf or vacancy of the audited tree, unless the hash breaks at a listed point. | 53 |
| [`one_answer`](Main/Trees.lean#L7) | [`OneAnswer`](Statement/Agreement.lean#L36) | Two lookups of one input against one root, with no audit, give one answer, up to the error of extraction and the chance of a named finder. | 213 |
| [`Agreement.stays`](Main/Trees.lean#L8) | [`Stays`](Statement/Agreement.lean#L73) | Entries stay across audited epochs and rotations of a one-to-one labelling, up to the same terms. | 255 |
| [`one_to_one`](Main/Trees.lean#L9) | [`OneToOne`](Statement/Agreement.lean#L81) | Both rotatable permutations label one to one. | 98 |
| [`Pointers.snapshot`](Main/Trees.lean#L10) | [`Snapshot`](Statement/Pointers.lean#L41) | With a snapshot, a later lookup in the generation extends an earlier one, unless a hash breaks at a listed point. | 76 |
| [`labelled`](Main/Trees.lean#L11) | [`Labelled`](Statement/Pointers.lean#L58) | With any VRF for the first label, the same up to a fork of the VRF and the chance of a named finder. | 120 |
| [`Anchored.lax_nothing`](Witness/Anchored.lean#L31) | [`Lax`](Witness/Anchored.lean#L25) | Pin: the audit with no check left out is that of Theorem 3. | 138 |
| [`count_implied`](Witness/Anchored.lean#L51) |  | The count of anchors follows from the other checks. | 122 |
| [`Anchored.Small.honest`](Witness/Anchored.lean#L200) | [`Stands`](Witness/Anchored.lean#L166) | Witness: an honest directory with a rotation passes, with histories of two and three records. | 242 |
| [`honest_part`](Witness/Anchored.lean#L210) | [`Stands`](Witness/Anchored.lean#L166) | Witness: a client that stops early gets the last record. | 222 |
| [`honest_rooted`](Witness/Anchored.lean#L270) |  | Witness: the same directory passes with roots and paths. | 284 |
| [`honest_knows`](Witness/Anchored.lean#L207) | [`Knows`](Statement/Known.lean#L38) | Witness: its proofs include the proofs of knowledge. | 125 |
| [`few`](Witness/Anchored.lean#L120) | [`Few`](Statement/Anchored.lean#L49) | Witness: one key opens each public key of the small cipher. | 22 |
| [`late_links`](Witness/Anchored.lean#L221) | [`Stands`](Witness/Anchored.lean#L166) | Control: with a closing label chosen after the challenge a fork passes. | 226 |
| [`without_vacancy`](Witness/Anchored.lean#L232) | [`Stands`](Witness/Anchored.lean#L166) | Control: without the vacancy of closing labels a fork passes. | 240 |
| [`without_parity`](Witness/Anchored.lean#L241) | [`Stands`](Witness/Anchored.lean#L166) | Control: without the parity check a fork passes. | 204 |
| [`Anchored.Small.game_won`](Witness/Anchored.lean#L253) |  | Control: with a constant digest the game is won. | 280 |
| [`sums_inv`](Witness/Sums.lean#L53) | [`Sums`](Statement/Anchored.lean#L46) | Witness: inversion meets the assumption on sums with 3n over the size of the field. | 13 |
| [`zero_needed`](Witness/Toy.lean#L57) |  | Control: a point that hashes to the empty value must count as a break. | 25 |
| [`apart_bits`](Witness/Toy.lean#L47) | [`Apart`](Statement/Merkle.lean#L28) | Witness: the bits of a label tell labels apart. | 6 |
| [`sent_extracts`](Witness/Toy.lean#L87) | [`Extracts`](../Nizk/Statement.lean#L164) | Witness: proofs that send the witness extract with no error. | 128 |
| [`sent_lawful`](Witness/Toy.lean#L77) | [`Lawful`](../Nizk/Statement.lean#L131) | Witness: they keep their counts, with no call of any oracle. | 57 |
| [`wins_one`](Witness/Toy.lean#L89) |  | Pin: a server that always wins has chance 1. | 76 |
| [`wins_zero`](Witness/Toy.lean#L100) |  | Pin: a server that never wins has chance 0. | 65 |
| [`Agreement.Small.honest`](Witness/Trees.lean#L33) |  | Witness: an honest rotation passes and keeps the entry. | 160 |
| [`key_changed`](Witness/Trees.lean#L42) |  | Control: a key that changes with no rotation loses the entry. | 152 |
| [`Agreement.Small.game_won`](Witness/Trees.lean#L53) |  | Control: with a constant hash the game on one root is won. | 172 |
| [`Pointers.Small.honest`](Witness/Trees.lean#L73) |  | Witness: a chain grows from one record to two. | 65 |
| [`two_labels`](Witness/Trees.lean#L79) |  | Control: two first labels give two chains. | 73 |
| [`Pointers.Small.game_won`](Witness/Trees.lean#L84) |  | Control: with a verifier that is not unique the game is won. | 97 |
| [`theorem4`](Main/Hidden.lean#L8) | [`Theorem4`](Statement/Hidden.lean#L211) | Theorem 4: hidden names' registrations and updates, with one weak-PRF step for each hidden entry. | 619 |
| [`theorem4Many`](Main/Hidden.lean#L21) | [`Theorem4Many`](Statement/HiddenMany.lean#L30) | Theorem 4 with one step against the weak PRF under many keys. | 614 |
| [`sealerCalls`](Main/Hidden.lean#L34) | [`SealerCalls`](Statement/HiddenMany.lean#L48) | The distinguishers for hidden entries take four pairs, or m times four pairs. | 307 |
| [`Anchored.served`](Witness/Hidden.lean#L98) | [`Served`](Witness/HiddenSpec.lean#L59) | On any fixed keys and hashes without collisions, a run of the server through a rotation passes the audit, and its lookups are accepted. | 359 |
| [`apart`](Witness/Hidden.lean#L127) | [`Apart`](Witness/HiddenSpec.lean#L72) | The labels of that run differ on a small directory. | 47 |
| [`Anchored.Small.broken`](Witness/Hidden.lean#L128) | [`Broken`](Witness/HiddenSpec.lean#L97) | Three attacks gain nothing, and win with a lookup of a hidden name, a theft of the first late key, or no masks on shares. | 313 |
| [`Small.premises`](Witness/Hidden.lean#L175) | [`Premises`](Witness/HiddenSpec.lean#L101) | The premises of Theorem 4 hold together, with one hidden entry sealed. | 438 |
| [`Small.budget`](Witness/Hidden.lean#L173) | [`Budget`](Witness/HiddenSpec.lean#L108) | The attacker's budget counts registrations, updates and queries to points, and nothing else. | 87 |
| [`Small.inhabited`](Witness/Hidden.lean#L182) |  | The types of attackers, ciphers, systems and servers are inhabited. | 142 |
| [`many_from_one`](Main/Many.lean#L4) | [`ManyFromOne`](Statement/Many.lean#L27) | The advantage under n keys is the sum of n advantages against the weak PRF, at the named reduction. | 76 |
| [`cipher_binding`](Main/IdealCipher.lean#L4) | [`Binding`](Statement/IdealCipher.lean#L18) | For an ideal cipher two keys that open one public key of the AES form are found with chance at most 1.01(q + 2)²/2^256. | 100 |
| [`cipher_prp`](Main/IdealCipher.lean#L5) | [`Prp`](Statement/IdealCipher.lean#L26) | An ideal cipher is a pseudorandom permutation up to q over the number of keys. | 55 |
| [`stray_figures`](Main/IdealCipher.lean#L6) | [`StrayFigures`](Statement/IdealCipher.lean#L34) | Some key opens an ideal public key with chance at most 1/(2^128 − 1) for AES, and 2^-192 or 2^-184 for Ascon. | 136 |
| [`constant_loses`](Witness/Many.lean#L13) |  | Broken: a family that ignores its argument loses the game with many keys. | 46 |
| [`no_alpha_loses`](Witness/Many.lean#L31) |  | Broken: without α, planted labels and one call to P win. | 67 |
| [`paddingBits`](Witness/Many.lean#L58) |  | Witness: blocks of 128 bits have a padding with two reserved blocks. | 3 |
| [`keyless_cipher`](Witness/Many.lean#L62) |  | Broken: a cipher that ignores the key does not bind. | 61 |
| [`one_key_loses`](Witness/Many.lean#L66) |  | Broken: with a single key one call to the ideal cipher wins. | 50 |
| [`sweep_bound`](Witness/Many.lean#L48) |  | Witness: with α the same attacker is held below 2^-61. | 78 |
| [`tight_weakPrf`](Main/Tight.lean#L7) | [`TightWeakPrf`](Statement/Tight.lean#L30) | For an ideal permutation the mode is a weak PRF with the bound by loads: 1.001q/2^128 up to 2^90 pairs and 2.01q/2^128 up to 2^126, plus n²/2^318. | 78 |
| [`tight_many`](Main/Tight.lean#L8) | [`TightMany`](Statement/Tight.lean#L37) | The same bound holds for pairs under any number of keys. | 80 |
| [`tight_planted`](Main/Tight.lean#L9) | [`TightPlanted`](Statement/Tight.lean#L44) | The same bound holds with D planted values among N points, which add 2qDN over the size of the field. | 95 |
| [`tight_generation`](Main/Tight.lean#L10) | [`TightGeneration`](Statement/Tight.lean#L51) | One generation of the alternating VRF and of the anchored directory has this bound, with one point for each input and one more. | 215 |
| [`tight_planted_generation`](Main/Tight.lean#L11) | [`TightPlantedGeneration`](Statement/Tight.lean#L64) | One generation with d values planted early has this bound at 2m + 1 points, plus h over the number of seeds and m² over the size of the field, and hashes made before its start do not count as planted. | 263 |
| [`planted_count`](Main/Tight.lean#L12) | [`PlantedCount`](Statement/Tight.lean#L77) | The distinguishers of Theorem 2 name a planted value only where the run names or labels one. | 213 |
| [`search_wins`](Witness/Tight.lean#L31) |  | Witness: a search through q keys has an advantage of about q over the number of keys, so the first term is met. | 59 |
| [`search_calls`](Witness/Tight.lean#L25) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | Witness: the search makes at most q calls and takes at most one pair. | 25 |
| [`planted_together`](Witness/Tight.lean#L64) |  | Broken: planted values from a subfield fall into one class together, so they cannot be counted as uniform points. | 8 |
| [`Tight.premises`](Witness/Tight.lean#L76) |  | Witness: a distinguisher that hashes, plants, labels and calls the permutation meets the premises of the planted generation. | 54 |
| [`reach`](Witness/Tight.lean#L51) |  | Pin: with as many pairs as calls the bound is near 1/2 at 2^126. | 11 |
| [`Cascade.stays`](Main/Cascade.lean#L6) | [`Stays`](Statement/Cascade.lean#L62) | The cascade keeps presence and absence across audited epochs and rotations, up to one fork of the VRF and a collision. | 149 |
| [`Cascade.privacy`](Main/Cascade.lean#L7) | [`Privacy`](Statement/CascadePrivacy.lean#L102) | The game of Theorem 2 for the cascade: at most 2N predictors with h guesses, gaps, q²γ for collisions and equal keys. | 277 |
| [`Cascade.counts`](Main/Cascade.lean#L8) | [`Counts`](Statement/CascadePrivacy.lean#L111) | The run makes at most h + 2nN labels and hashes, 4nN requests to the keys and no oracle call of its own. | 178 |
| [`simulatorCounts`](Main/Cascade.lean#L10) | [`SimulatorCounts`](Statement/CascadeSimulator.lean#L102) | The simulator makes no oracle call of its own and at most 6nN requests to the keys. | 185 |
| [`simulated`](Main/Salted.lean#L4) | [`Simulated`](Statement/Salted.lean#L75) | A simulator that is told of a name only at its first update since a lookup, or at its first record in a snapshot, errs by at most q over the number of salts. | 109 |
| [`Salted.privacy`](Main/Salted.lean#L5) | [`Privacy`](Statement/Salted.lean#L93) | Two sequences of updates under pointers or a snapshot are told apart with advantage at most q/2^127. | 90 |
| [`Cascade.Small.honest`](Witness/Cascade.lean#L32) |  | Witness: an honest rotation of the cascade passes and keeps the entry. | 95 |
| [`fork_wins`](Witness/Cascade.lean#L47) |  | Control: with two values for one input the entry is lost. | 117 |
| [`collision_wins`](Witness/Cascade.lean#L52) |  | Control: with a collision an absent name becomes present. | 117 |
| [`Cascade.Small.broken`](Witness/Cascade.lean#L156) |  | Control: public values and gaps each lose the game by 15/16. | 240 |
| [`rules`](Witness/Cascade.lean#L196) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: after a challenge its names and key are refused, and other names are answered. | 151 |
| [`theft`](Witness/Cascade.lean#L203) |  | Witness: the simulator passes the check after a theft that Lemma 2 uses. | 211 |
| [`leak`](Witness/Salted.lean#L26) |  | Control: the first update after a lookup is recognised, and the game refuses to hide it. | 88 |
| [`salt`](Witness/Salted.lean#L43) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | Control: one call gains 15/16 over the number of salts. | 91 |
| [`Small.snapshot`](Witness/Salted.lean#L61) |  | Pin: a first record of the snapshot sits at its public position. | 81 |
| [`simulation`](Main/Cascade.lean#L9) | [`Simulated`](Statement/CascadeSimulator.lean#L93) | A simulator with real keys that programs the hash when it learns a name, also at a theft, errs by at most N chances of a right guess in time, a birthday term and equal keys. | 353 |
| [`foretellerCounts`](Main/Cascade.lean#L11) | [`ForetellerCounts`](Statement/CascadeSimulator.lean#L109) | The predictor makes at most h guesses, 6nN requests and the attacker's thefts, and beside the attacker's oracle calls those of N keys and 6nN requests. | 248 |
| [`ideal`](Witness/Cascade.lean#L130) |  | Witness: for a uniform table as VRF the privacy bound holds with 1/&#124;V&#124; for each guess. | 208 |
| [`keyed_hard`](Witness/Foretold.lean#L51) |  | Witness: a value read from a uniform function at a secret key is guessed in time with chance at most m/&#124;K&#124; + h/&#124;V&#124;, also with theft. | 148 |
| [`linear`](Witness/Foretold.lean#L141) |  | Witness: for that VRF the simulator errs by at most N(m + 6nN)/&#124;K&#124; + Nh/&#124;V&#124; and the birthday term, which is linear in the search for keys. | 259 |
| [`inTime`](Witness/Foretold.lean#L168) |  | Pin: a public value loses by 15/16 and the predictor wins before a theft, while a guess after a lookup or a theft does not count. | 332 |
| [`Changed.lemma4`](Main/Changes.lean#L7) | [`Lemma4`](Statement/Marks.lean#L29) | With updates left out and any test on the rows, an accepted rotation pairs old and new anchors by walks through updates left in, unless the challenge is bad or binding breaks. | 167 |
| [`confines`](Main/Changes.lean#L8) | [`Confines`](Statement/Marks.lean#L43) | Whatever updates the old tree holds, a server with both keys passes the carry check, and marks only names whose walk meets something other than a well-formed successor. | 140 |
| [`Changed.grows`](Main/Changes.lean#L9) | [`Grows`](Statement/Marks.lean#L83) | Given the keys, good challenges and no listed break, histories grow unless a later mark shows, marks stay and are seen, and a name with no update left out at the last epoch gets no mark. | 231 |
| [`Changed.theorem3`](Main/Changes.lean#L10) | [`Theorem3`](Statement/Marks.lean#L137) | The same as a game, with trees or with roots and paths, for any sound test, with its error once for each challenge. | 485 |
| [`sums_serve`](Main/Changes.lean#L11) | [`SumsServe`](Statement/Marks.lean#L143) | For any function G of the challenge, the assumption on sums makes the test by sums sound. | 20 |
| [`no_sums`](Main/Changes.lean#L12) | [`Inverse`](Statement/Marks.lean#L155) | The row check for inverses of an affine image is sound up to (3n - 2 + n/2)/&#124;W&#124;, and Theorem 3 holds with 2^-134 and no assumption on sums. | 497 |
| [`same_client`](Main/Changes.lean#L15) | [`SameClient`](Statement/Extract.lean#L57) | Pin: on a fixed hash the client that calls the tree's hash is that of the prefix tree. | 48 |
| [`extracts`](Main/Changes.lean#L16) | [`Extracts`](Statement/Extract.lean#L103) | Each accepted lookup under a root agrees with the directory extracted from the root, the proof of knowledge and the hash queries, up to extraction, binding and collisions. | 249 |
| [`alternating`](Main/Changes.lean#L17) | [`Alternating`](Statement/Extract.lean#L107) | The same for the alternating VRF, with 1/&#124;F&#124; for each pair of a later name and a leaf. | 279 |
| [`block`](Main/Changes.lean#L18) | [`Block`](Statement/Extract.lean#L112) | The same for the AES form, with no term for names. | 280 |
| [`unchanged`](Witness/Changes.lean#L30) |  | Pin: with no mark, nothing left out and the page's G, the relation, the carry check and the client are those of Theorem 3. | 185 |
| [`Changed.lax_nothing`](Witness/Changes.lean#L85) | [`Lax`](Witness/Changes.lean#L78) | Pin: the changed audit with no check left out is that of the theorem. | 146 |
| [`malformed`](Witness/Changes.lean#L215) | [`Stands`](Witness/Changes.lean#L151) | Witness: a rotation passes with a malformed update left out, and the history shows the mark. | 273 |
| [`malformed_rooted`](Witness/Changes.lean#L242) |  | Witness: the same run passes with roots and paths. | 310 |
| [`confined`](Witness/Changes.lean#L221) |  | Witness: that old tree meets the premises under which a server passes. | 85 |
| [`spared`](Witness/Changes.lean#L226) | [`Stands`](Witness/Changes.lean#L151) | Witness: the other name gets no mark and keeps its records. | 246 |
| [`dropped`](Witness/Changes.lean#L254) | [`Stands`](Witness/Changes.lean#L151) | Witness: a well-formed update can be dropped behind a mark. | 264 |
| [`without_marks`](Witness/Changes.lean#L257) | [`Stands`](Witness/Changes.lean#L151) | Control: without the check on marks a fork passes. | 276 |
| [`without_apart`](Witness/Changes.lean#L264) | [`Stands`](Witness/Changes.lean#L151) | Control: with a closing label at an update left in a fork passes. | 277 |
| [`late_choice`](Witness/Changes.lean#L276) |  | Control: for every challenge some choice of updates forks, though each choice passes for two challenges of eight at most. | 295 |
| [`unhashed_won`](Witness/Changes.lean#L294) |  | Control: if the challenge does not hash the choice, the game is won with chance 1. | 349 |
| [`Changed.Small.game_won`](Witness/Changes.lean#L280) |  | Control: against a test that accepts everything the game is won. | 324 |
| [`zero_image`](Witness/Changes.lean#L330) | [`Fooled`](Statement/Changed.lean#L25) | Control: a row with two zero images fools the test though the inverses on the odd links do not sum to zero. | 15 |
| [`inverse_sizes`](Witness/Changes.lean#L343) |  | Witness: fields of 2^320 and 2^176 elements meet the premises. | 2 |
| [`reads`](Witness/Extract.lean#L9) |  | Witness: a tree of two leaves is read from the queries, and the hashed name is found. | 20 |
| [`outcomes`](Witness/Extract.lean#L34) |  | Witness and control: an honest lookup agrees, and it differs if the name or the tree was not hashed before the root. | 219 |
| [`planting_block`](Main/Planted.lean#L47) | [`Planting`](Statement/Intruder.lean#L145) | Theorem 2 for the AES form, where every block but the two reserved ones is an input, and so every label but those of the public key may be planted. | 414 |
| [`planting_alternating`](Main/Planted.lean#L13) | [`Planting`](Statement/Intruder.lean#L122) | Theorem 2 for the alternating VRF when an intruder with the current key plants labels, by named reductions to the game with planted labels. | 498 |
| [`fresh_planted`](Main/Planted.lean#L9) | [`FreshPlanted`](Statement/Intruder.lean#L112) | One generation with values planted before it begins is the game with planted labels, up to h over the number of seeds and m² over the size of the field. | 231 |
| [`Planting.served`](Witness/Planted.lean#L62) |  | Witness: a label planted under a stolen key is carried through a rotation, within the counts. | 280 |
| [`unstolen_loses`](Witness/Planted.lean#L77) |  | Broken: if planting needs no key, a cipher that commutes with a shift loses. | 271 |
| [`shifts`](Witness/Planted.lean#L82) |  | Witness: some family commutes with shifts. | 0 |
| [`known_loses`](Witness/Planted.lean#L84) |  | Broken: if the hash of a named input may be planted, every cipher loses. | 274 |
| [`early_pin`](Witness/Planted.lean#L89) | [`Early`](Statement/Intruder.lean#L48) | Pin: values named before the public key are early, and later ones and known hashes are not. | 44 |
| [`Planting.inhabited`](Witness/Planted.lean#L97) |  | Witness: the types of the game have elements. | 35 |
| [`givingUp`](Main/Figures.lean#L32) | [`GivingUp`](Statement/Figures.lean#L13) | From 2^20 counters on, the simulator gives up with a chance below 2^-160 for Ascon and 2^-240 for AES, and so does a prover at each digest. | 546 |
| [`later`](Witness/PinsPrivacy.lean#L32) | [`Later`](Witness/PinsPrivacy.lean#L25) | Pin: lookups, insertions, challenges and proofs are served after the first challenge and in later generations. | 240 |
| [`noSearch`](Witness/PinsPrivacy.lean#L38) | [`NoSearch`](Witness/PinsPrivacy.lean#L29) | Pin: the test tries only keys read from queries. | 330 |
| [`chance_run`](Witness/PinsHidden.lean#L7) |  | Pin: the witnesses play the run of Theorem 4. | 259 |
| [`Small.serves`](Witness/PinsHidden.lean#L31) | [`Serves`](Witness/PinsHidden.lean#L30) | Pin: lookups and thefts are served before the first hidden generation, different names from it on, and audits in the attacker's order. | 306 |
| [`gate_serves`](Witness/PinsPlanted.lean#L34) |  | Pin: only the current key plants, in any generation and beside named inputs, and the other calls pass the gate. | 286 |
| [`rooted_agrees`](Witness/PinsSound.lean#L11) | [`Agrees`](Statement/Rooted.lean#L24) | Pin: under the audited keys, agreement with paths is agreement without. | 71 |
| [`stale_passes`](Witness/PinsSound.lean#L27) | [`Passes`](Statement/Rooted.lean#L18) | Broken: with a constant hash in the tree, a stale answer passes across a rotation. | 223 |
| [`rooted_won`](Witness/PinsSound.lean#L38) |  | Broken: with a constant hash in the tree, the game with paths is won. | 336 |
| [`part_empty`](Witness/PinsSound.lean#L48) | [`Accepts`](Statement/Anchored.lean#L156) | Pin: a client that stops early refuses an answer with no record. | 106 |
| [`run_won`](Witness/PinsSound.lean#L59) |  | Broken: with a constant hash the audited game is won by losing, adding or changing an entry. | 226 |
| [`not_prefix`](Witness/PinsSound.lean#L68) |  | Pin: a later chain that does not extend the earlier one disagrees. | 67 |
| [`own_leaf`](Witness/PinsSound.lean#L75) |  | Broken: a path that ends at the label's own leaf climbs to the true root, so the client must compare the labels. | 25 |
| [`served_anchored`](Witness/Served.lean#L6) |  | Witness: each job of the anchored directory has a true statement that is not refused. | 886 |
| [`served_aes`](Witness/Served.lean#L21) |  | Witness: each job of the AES directory has a true statement that is not refused. | 897 |
| [`returns`](Witness/PinsCascade.lean#L10) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: a theft bars challenges until the next rotation only, and so does a lookup. | 151 |
| [`untold`](Witness/PinsCascade.lean#L17) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | Pin: after a rotation the simulator hears no name that was looked up or stolen before. | 70 |
| [`growth`](Witness/PinsCascade.lean#L23) |  | Witness: an epoch that adds a leaf passes the audit. | 87 |
| [`last_key_only`](Witness/PinsCascade.lean#L34) |  | Broken: with the last key alone in the root, one name is present and absent under it. | 95 |
| [`others`](Witness/PinsCascade.lean#L48) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: after two different updates a third name is still answered. | 42 |
| [`absent_wins`](Witness/PinsExtract.lean#L12) |  | Pin: a false absence wins the game of extraction. | 218 |
| [`keeps_pin`](Witness/PinsExtract.lean#L25) | [`Keeps`](Statement/Marks.lean#L64) | Pin: each clause of what a later history keeps refuses something. | 147 |
| [`separates`](Main/Bytes.lean#L10) | [`Separates`](Statement/Bytes/Text.lean#L82) | Distinct uses of the hash, and distinct arguments, reach SHAKE as distinct strings. | 69 |
| [`keys_exact`](Main/Bytes.lean#L11) | [`KeysExact`](Statement/Bytes/Scheme.lean#L55) | The constraints of keys and calls on bytes are exact, of degree 9, for both sizes of key. | 278 |
| [`builds`](Main/Bytes.lean#L12) | [`Builds`](Statement/Bytes/Builder.lean#L134) | The circuit that the code builds has 320 outputs and 24 depths of 320 AND gates, and accepts exactly the rows of Lemma 1, for both sizes of key. | 262 |
| [`Bytes.theorem1`](Main/Bytes.lean#L13) | [`Extracts`](Statement/Bytes/Claims.lean#L122) | Theorem 1 on the crate's hashes: all shapes at once extract with 3N/2^128 + 7N²/2^256. | 1484 |
| [`Bytes.counts`](Main/Bytes.lean#L14) | [`Lawful`](Statement/Bytes/Claims.lean#L125) | The byte-level system has fresh coins and keeps its counts of calls and guesses. | 1414 |
| [`isCrate`](Main/Bytes.lean#L15) | [`Crate`](Statement/Bytes/Claims.lean#L132) | After the check of the hashes in the keys, its verifier of keys and rotations is that of the crate, it accepts all labels that the crate accepts, and on all tables its prover is that of the crate. | 1482 |
| [`same`](Main/Bytes.lean#L16) | [`SameMeans`](Statement/Bytes/Claims.lean#L150) | Among statements within the limits whose keys hold their hashes, only a rotation and its reverse count as the same. | 1398 |
| [`Bytes.conceals`](Main/Bytes.lean#L17) | [`Hides`](Statement/Bytes/Claims.lean#L128) | The byte-level system hides with tN/2^128 + C(n,t+1)/2^(128t) + n·stuck + N²/2^256, all shapes at once. | 1511 |
| [`Bytes.complete`](Main/Bytes.lean#L18) | [`Complete`](Statement/Bytes/Claims.lean#L154) | On all tables a proof that the prover returns for a true statement whose keys hold their hashes is accepted. | 1400 |
| [`givesUp`](Main/Bytes.lean#L19) | [`GivesUp`](Statement/Bytes/Claims.lean#L157) | From 2^20 counters on, the simulator gives up with a chance below 2^-160. | 888 |
| [`theorem2`](Main/Bytes.lean#L23) | [`Theorem2`](Statement/Bytes/Claims.lean#L173) | Theorem 2 with proofs on the hash calls of the crate, and ideal hashes of keys and inputs. | 1711 |
| [`published`](Main/Bytes.lean#L35) | [`Agree`](Statement/Published.lean#L34) | One root gives one answer and entries stay, for any hashes of the published keys chosen after the run, up to extraction and a named finder. | 265 |
| [`audit`](Main/Bytes.lean#L36) | [`Audit`](Statement/Bytes/Claims.lean#L184) | The audit of section 2 with proofs on the hash calls of the crate, and roots that hash the 56 bytes of a public key. | 1627 |
| [`pin`](Witness/Published.lean#L20) |  | Pin: a win under any fixed hashes of keys is a win, and the finders print only two keys for one public key or a break of the tree. | 229 |
| [`idle`](Witness/Published.lean#L27) |  | A server that gives no proof leaves both finders with nothing, unless the tree's hash breaks at the points of its paths. | 185 |
| [`pairs_pin`](Witness/Published.lean#L37) |  | Pin: the finders pair only public keys in the statements with extracted keys. | 13 |
| [`small`](Witness/Published.lean#L46) |  | Control: with a constant hash the game on one root is won, and with a free hash the toy has no break. | 185 |
| [`lookup_counts`](Witness/Published.lean#L55) |  | A lookup under a key that passes the check of its hashes, against a root over its 56 bytes, counts as accepted. | 110 |
| [`rel_pin`](Witness/PinsBytes.lean#L7) | [`rel`](Statement/Bytes/Claims.lean#L64) | What each byte-level claim says. | 328 |
| [`live_pin`](Witness/PinsBytes.lean#L18) |  | Only one value of the seed's hash is refused. | 270 |
| [`simulates`](Witness/PinsBytes.lean#L45) |  | The simulator serves what the prover serves. | 1392 |
| [`Bytes.figure`](Witness/PinsBytes.lean#L50) |  | The extraction error at 2^64 queries and 2^40 proofs is below 2^-59. | 2 |
| [`figure_hides`](Witness/PinsBytes.lean#L53) |  | The hiding term at 2^64 queries, 2^40 proofs, lookups of 3 labels and 2^20 counters is below 2^-62. | 888 |
| [`accepts`](Main/Verdicts.lean#L36) | [`Accepts`](Statement/Verdicts.lean#L20) | On all tables, each proof that the directory's prover returns for a true statement is accepted. | 951 |
| [`Agreement.verdicts`](Main/Verdicts.lean#L45) | [`Verdicts`](Statement/Verdicts.lean#L24) | In any run of the honest Ascon or AES directory at ref.py's parameters, all proofs that were made are accepted. | 2073 |
| [`Anchored.verdicts`](Main/Verdicts.lean#L53) | [`Verdicts`](Statement/Verdicts.lean#L36) | The same for the anchored directory. | 1926 |
| [`proven_pin`](Witness/PinsCorrect.lean#L8) | [`Proven`](Statement/Correct.lean#L19) | Pin: a proof that the prover does not return does not count as made. | 51 |
| [`verified_pin`](Witness/PinsCorrect.lean#L11) |  | Witness and control: the small system accepts its proofs, and with a verifier that refuses they are made and not accepted. | 60 |
| [`audit_clears`](Witness/PinsCorrect.lean#L18) |  | Pin: an audit clears the anchor checks that are due, in any generation. | 74 |
| [`shared_epoch`](Witness/PinsCorrect.lean#L23) | [`Timely`](Statement/Correct.lean#L66) | Pin: different names may share an epoch. | 17 |
| [`finder_holds`](Witness/PinsFinder.lean#L15) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: the finder prints only a break that holds. | 96 |
| [`earlyFinder_holds`](Witness/PinsFinder.lean#L17) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: so does the finder that extracts before the challenge. | 103 |
| [`agreement_holds`](Witness/PinsFinder.lean#L20) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: so do the finders for the rotatable directories. | 172 |
| [`anchored_holds`](Witness/PinsFinder.lean#L25) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: so do the finders for the anchored directory. | 267 |
| [`cascade_holds`](Witness/PinsFinder.lean#L31) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: so does the finder for the cascade, whose collisions have two different points. | 76 |
| [`pointers_holds`](Witness/PinsFinder.lean#L34) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: so does the finder for pointers. | 71 |
| [`extract_holds`](Witness/PinsFinder.lean#L36) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: the finder for extraction prints two different keys that open one public key. | 171 |
| [`twoKeys_zero`](Witness/PinsFinder.lean#L44) |  | Pin: where keys bind, the finder of Lemma 2 has chance 0. | 25 |
| [`fixing_pin`](Witness/PinsIdeal.lean#L7) |  | Pin: the ideal cipher is called under the named key, in both directions. | 24 |
| [`noSimulator`](Main/NoSimulator.lean#L40) | [`NoSimulator`](Statement/NoSimulator.lean#L23) | For an ideal permutation a simulator with q calls, those at the theft counted twice, passes with probability at most 1/2 + (q + 2)²/2^321, or 2^313 with 136-bit keys. | 117 |
| [`noSimulatorBlock`](Main/NoSimulator.lean#L54) | [`NoSimulatorBlock`](Statement/NoSimulator.lean#L29) | For an ideal cipher it passes with probability at most 1/2 + 1.01(q + 2)²/2^257. | 106 |
| [`caller_passes`](Witness/NoSimulator.lean#L16) | [`Simulates`](Statement/NoSimulator.lean#L19) | Witness and control: on an ideal permutation a simulator passes with chance 1/2, and a server that sees the input always passes. | 115 |
| [`asker_passes`](Witness/NoSimulator.lean#L33) | [`Simulates`](Statement/NoSimulator.lean#L19) | Witness and control: the same on an ideal cipher. | 108 |
| [`hidingFigure`](Main/Totals.lean#L18) | [`HidingFigure`](Statement/Figures.lean#L17) | The terms for hiding in Theorem 2 for Ascon lie between 260q/2^128 + 2^-59 and 260q/2^128 + 1.07/2^59 + 520(q + 2^62)²/2^256. | 543 |
| [`bytesFigure`](Main/Totals.lean#L27) | [`BytesFigure`](Statement/Figures.lean#L20) | On bytes they lie between 52q/2^128 + 2^-62 and 52q/2^128 + 0.57/2^61 + 26(q + 2^61)²/2^256. | 894 |
| [`theorem3Figure`](Main/Totals.lean#L37) | [`Theorem3Figure`](Statement/Figures.lean#L24) | Theorem 3 gives N/2^123 with few keys, and with early extraction at most 1.2M/2^107 for M calls and proofs, and at least 2^-107 for each query for a challenge. | 277 |
| [`idealValue_holds`](Main/Totals.lean#L60) | [`IdealValue`](Statement/Figures.lean#L34) | The value of ε_c in the totals is the bound for an ideal permutation. | 22 |
| [`theorem2Figure`](Main/Totals.lean#L63) | [`Theorem2Figure`](Statement/Figures.lean#L37) | At that value Theorem 2 for Ascon totals at most 1.01(p + q)/2^118 + 1.06/2^57 for p calls to P and q hashes, and at least q/2^118 + 2^-57. | 549 |
| [`theorem4Figure`](Main/Totals.lean#L80) | [`Theorem4Figure`](Statement/Figures.lean#L44) | At that value Theorem 4 totals at most N/2^119 under many keys, and N/2^94 with one step for each of 6.2·10^9 entries, where N bounds each count of calls. | 554 |
| [`total_four`](Witness/Totals.lean#L6) |  | Witness: from 2^72 to 2^117 calls the premises of the total for Theorem 4 hold, and it lies between 0.99q/2^119 and 1.001q/2^119. | 543 |
| [`bounds_pin`](Witness/PinsTotals.lean#L11) |  | Pin: the named right sides of Theorems 2 to 4 and the ideal value, term by term. | 554 |
| [`ranges`](Witness/PinsTotals.lean#L21) |  | Pin: the totals for Theorems 2 and 3 hold at the ends of their ranges. | 550 |
| [`values`](Witness/PinsTotals.lean#L30) |  | Pin: the values for an ideal permutation that the totals take, up to 2^126 pairs and up to 2^90. | 19 |
| [`total_two`](Witness/PinsTotals.lean#L35) |  | Pin: Theorem 2 for Ascon holds for any cut into shards, and its distinguishers try the guesses that the total counts. | 1855 |
| [`total_aes`](Witness/PinsTotals.lean#L57) |  | The terms beside the cipher in Theorem 2 for AES are at most 260q/2^128 + 1.07/2^59 + 520(q + 2^62)²/2^256. | 1948 |
| [`total_audit`](Witness/PinsTotals.lean#L90) | [`Exact`](Statement/Keyed.lean#L20) | The audits for Ascon and AES err by at most (q + 2^17 p)/2^124 beside the finder, for q queries and p proofs with q + 2^17 p up to 2^120, with lookups of 3 labels and beside any oracles. | 2134 |
| [`crate_counters`](Witness/PinsTotals.lean#L107) |  | With the 2^32 counters of the crate's prover the constant of the terms for hiding on bytes is about 2^-50. | 891 |
| [`stays_oracles`](Witness/PinsOracles.lean#L12) |  | Pin: the soundness of the cascade and of pointers holds for a verifier that calls an oracle. | 175 |
| [`privacy_oracles`](Witness/PinsOracles.lean#L19) |  | Pin: so does the privacy of the cascade. | 267 |
| [`finderCosts_pin`](Witness/PinsOracles.lean#L27) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | Pin: the finder's counts of calls. | 65 |
| [`hiddenCounts_pin`](Witness/PinsOracles.lean#L34) |  | Pin: the calls of Theorem 4's distinguisher under many keys, family by family. | 420 |
| [`salted_hashes`](Witness/PinsOracles.lean#L46) |  | Pin: on tables the salted server publishes the record and the label that the client of pointers computes. | 47 |
| [`noSimulator_figure`](Witness/PinsOracles.lean#L55) |  | With 2^126 calls before and at the theft a simulator passes with probability at most 1/2 + 2^-56. | 111 |
| [`against_pin`](Witness/PinsSearch.lean#L11) |  | Pin: a suspect in the tree names only points on a client's path or on the true path. | 37 |
| [`suspects_pin`](Witness/PinsSearch.lean#L16) |  | Pin: the list for rotatable directories names only extracted keys and such points. | 49 |
| [`twice_pin`](Witness/PinsSearch.lean#L24) |  | Pin: the list for one root. | 148 |
| [`cascade_suspects`](Witness/PinsSearch.lean#L28) |  | Pin: the list for the cascade names only claimed points. | 63 |
| [`pointers_suspects`](Witness/PinsSearch.lean#L37) |  | Pin: the list for pointers names only records that were sent. | 48 |
| [`rooted_suspects`](Witness/PinsSearch.lean#L46) |  | Pin: the lists for clients with paths add only points of paths. | 145 |
| [`points_length`](Witness/PinsSearch.lean#L55) |  | Pin: a path has one point for each level, the root, and at most two at the bottom. | 17 |
| [`anchored_suspects`](Witness/PinsSearch.lean#L64) |  | Pin: the anchored list names only extracted keys, the clients' keys and entries, and audited entries. | 29 |
| [`finder_none`](Witness/PinsSearch.lean#L77) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: with nothing listed the finders print nothing, whatever breaks exist. | 113 |
| [`finders_pin`](Witness/PinsSearch.lean#L82) |  | Pin: the finders for the cascade and for pointers read their lists alone. | 87 |
| [`wrappers_pin`](Witness/PinsSearch.lean#L86) |  | Pin: so do the finders for the anchored directory. | 262 |
| [`extract_keys`](Witness/PinsSearch.lean#L95) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: the game of extraction hands the finder at most four keys. | 116 |
| [`changed_rooted_agrees`](Witness/PinsSearch.lean#L106) | [`Agrees`](Statement/Marks.lean#L100) | Pin: under the audited keys, agreement with paths is agreement without, also with marks. | 76 |
| [`changed_bound`](Witness/PinsSearch.lean#L111) |  | Pin: the bound with marks, written out for proofs that call an oracle. | 292 |
| [`extract_bound`](Witness/PinsSearch.lean#L124) |  | Pin: the bound for extraction, written out for proofs that call an oracle. | 243 |
| [`long_keyed`](Witness/PinsLong.lean#L8) |  | With 136-bit keys E is the keyed permutation at the maps of the bounds for an ideal permutation. | 129 |
| [`planted_ascon`](Witness/PinsInstances.lean#L13) |  | Theorem 2 with planted labels for the Ascon directory at ref.py's parameters. | 1925 |
| [`ideal_oracles`](Witness/PinsInstances.lean#L39) |  | Pin: the bounds for ideal primitives hold beside an oracle. | 282 |
| [`total_three`](Witness/PinsInstances.lean#L64) |  | Theorem 3 for Ascon gives N/2^123 beside the finder, with few keys, sums at 2^-128 and beside an oracle. | 1981 |
| [`total_hidden`](Witness/PinsInstances.lean#L79) |  | Pin: Theorem 4 for Ascon holds for any cut into shards, in both forms. | 2154 |
| [`run_finder`](Witness/PinsClose.lean#L14) |  | Pin: the finder of the audited run reads its list alone, which names only the public keys of audited epochs. | 168 |
| [`anchored_places`](Witness/PinsClose.lean#L23) |  | Pin: the anchored list names only audited public keys and places of rebuilt entries, and is the same with marks. | 70 |
| [`rebuilt_keys`](Witness/PinsClose.lean#L35) |  | Pin: a client rebuilds one entry for each opening that it was sent, with marks and without. | 47 |
| [`cascade_claims`](Witness/PinsClose.lean#L47) |  | Pin: a cascade verifies the proofs of the two lookups and of the rows and no others, and the reduction prints two of them. | 34 |
| [`pointers_proofs`](Witness/PinsClose.lean#L71) |  | Pin: for pointers the reduction prints the server's two proofs, and the list names the two records of one version. | 63 |
| [`extract_finder`](Witness/PinsClose.lean#L82) |  | Pin: the finder for extraction prints the published key with two extracted keys. | 171 |
| [`anchored_oracles`](Witness/PinsClose.lean#L91) |  | Pin: the bound for one generation of the anchored directory holds beside an oracle. | 187 |
| [`planted_aes`](Witness/PinsClose.lean#L104) |  | Theorem 2 with planted labels for the AES directory at ref.py's parameters. | 1958 |
| [`ascon_listed`](Witness/PinsHead.lean#L22) |  | Pin: but for one value of a seed's hash, the Ascon directories serve all lookups of at most D labels and all full shards. | 943 |
| [`aes_listed`](Witness/PinsHead.lean#L45) |  | Pin: the AES directory serves them under all public keys. | 900 |
| [`front_serves`](Witness/PinsHead.lean#L58) |  | Pin: with any number of generations, the game of Theorem 2 serves each call that its rules allow. | 72 |
| [`server_serves`](Witness/PinsHead.lean#L78) |  | Pin: with any number of generations, the game of Theorem 4 serves each theft and lookup that its rules allow. | 188 |
| [`server_puts`](Witness/PinsHead.lean#L90) |  | Pin: so are registrations, updates and rotations, unless two labels meet and the server stops. | 188 |
| [`quantum_ends`](Witness/PinsHead.lean#L112) |  | Pin: the quantum bound for digests is below 1/2 at the work 2^117 and below 2^-26 at 2^100. | 2 |
| [`twice_total`](Witness/PinsHead.lean#L116) | [`Exact`](Statement/Keyed.lean#L20) | Pin: the audit under one root holds for Ascon and AES with any number of proofs. | 2095 |
| [`known_total`](Witness/PinsHead.lean#L131) |  | Theorem 3 for Ascon gives 1.2M/2^107 beside the finder, for generations of up to 2^39 entries, with the keys extracted before the challenge. | 1983 |
| [`known_plain`](Witness/PinsHead.lean#L154) | [`Bound`](Statement/Known.lean#L40) | Pin: Theorem 3 with early extraction covers any number of rotations, and an answer of absence passes for the whole history. | 388 |
| [`lemma1_pin`](Witness/PinsHead.lean#L164) | [`Rotates`](Statement/Labels.lean#L31) | Pin: Lemma 1 holds from the new label to the old, and a rotation that moves labels keeps each entry. | 25 |
| [`ideal_values`](Witness/PinsHead.lean#L170) |  | Pin: the values of binding, few keys, sums and sums of inverses at the page's sizes. | 64 |
| [`many_values`](Witness/PinsHead.lean#L190) |  | Pin: under many keys and with planted values only the calls to the permutation count, at the page's values. | 104 |
| [`lemmas_pin`](Witness/PinsHead.lean#L208) |  | Pin: each step of the walk in Lemma 4, and the label at which Lemma 3 starts a lookup. | 147 |
| [`running_pin`](Witness/PinsHead.lean#L218) |  | Pin: the quantum bounds on a running transcript and on digests, and the chance that an honest proof fails. | 1116 |
| [`two_total`](Witness/PinsHead.lean#L258) |  | Theorem 2 on the crate's hashes in numbers, for any names and any cut into shards. | 1694 |
| [`audit_total`](Witness/PinsHead.lean#L274) |  | The audit on the crate's hashes errs by at most 4M/2^128 beside the finder, where a root hashes the 56 bytes of a public key. | 1613 |
| [`crate_runs`](Witness/PinsHead.lean#L296) |  | Pin: for a key read from bytes, the crate's verifier accepts the crate's proof of knowledge, and different statements count as different. | 1443 |
| [`crate_rotates`](Witness/PinsHead.lean#L314) |  | Pin: the crate's verifier accepts the crate's proof of a rotation, and its calls for labels are those of the system. | 1461 |
| [`objects`](Witness/PinsHead.lean#L233) |  | Witness: trees on the 320 or 128 bits of a label, and a padding of 96-bit inputs into AES blocks. | 13 |
| [`real_pin`](Witness/PinsHead.lean#L246) |  | Pin: the real servers pass the test of Lemma 2. | 131 |
| [`roots_pin`](Witness/Pins2.lean#L10) | [`OneRoot`](Statement/Merkle.lean#L65) | Pin: one root fixes the key and the leaf, between two paths and against the tree. | 57 |
| [`extractor_pin`](Witness/Pins2.lean#L16) | [`Fits`](../Nizk/Statement.lean#L144) | Pin: the extractor of a finder simulates no proof and makes no call for guesses. | 65 |
| [`reaches_pin`](Witness/Pins2.lean#L21) | [`Reaches`](Cipher/Statement/Totals.lean#L13) | Pin: a total that reaches 2^n is at most 1/2 there and above 1/2 at twice the work. | 2 |
| [`teller_pin`](Witness/Reductions.lean#L14) |  | Pin: the distinguisher for a generation gives the attacker's verdict, or tests the keys of listed guesses. | 190 |
| [`source_pin`](Witness/Reductions.lean#L30) |  | Pin: where each generation's key and labels come from in these distinguishers. | 64 |
| [`back_pin`](Witness/Reductions.lean#L37) |  | Pin: their back, call by call. | 130 |
| [`lateBack_pin`](Witness/Reductions.lean#L63) |  | Pin: the world in which late generations are ideal, call by call. | 147 |
| [`alternating_pin`](Witness/Reductions.lean#L88) |  | Pin: the reduction for the alternating VRF cuts hashes and labels from its pairs, and gives the distinguisher's verdict. | 56 |
| [`anchored_pin`](Witness/Reductions.lean#L105) |  | Pin: so does the reduction for the anchored directory. | 74 |
| [`planter_pin`](Witness/Reductions.lean#L130) |  | Pin: the reduction with planted labels passes hashes on, starts one generation, and then answers from its reply. | 93 |
| [`block_pin`](Witness/Reductions.lean#L166) |  | Pin: the reduction for the AES form asks its cipher for the public key and the labels, and gives the verdict. | 51 |
| [`oneOf_pin`](Witness/Reductions.lean#L179) |  | Pin: the step to one key hands its pairs on at one call, and gives the verdict. | 39 |
| [`planted_pin`](Witness/Reductions.lean#L189) |  | Pin: the distinguishers for hidden entries set their pairs into entries, and seal the others as the server does. | 114 |
| [`sealer_pin`](Witness/Reductions.lean#L217) |  | Pin: they take their pairs first, and give the attacker's verdict. | 297 |
| [`finder_pin`](Witness/Reductions.lean#L226) |  | Pin: the finder runs the server once, checks its proofs, and picks from the list. | 91 |
| [`earlyFinder_pin`](Witness/Reductions.lean#L230) |  | Pin: so does the finder that extracts before the challenge. | 98 |
| [`relay_pin`](Witness/Predictors.lean#L13) |  | Pin: a point of the attacker's call of the hash is handed on as a guess, and nothing else is. | 176 |
| [`predictors_pin`](Witness/Predictors.lean#L24) |  | Pin: both predictors of the cascade run the attacker once, and guess only at its calls of the hash. | 281 |
| [`front_pin`](Witness/Predictors.lean#L35) |  | Pin: the server of the cascade, call by call. | 132 |
| [`simulator_pin`](Witness/Predictors.lean#L57) |  | Pin: the simulator of the cascade, call by call, and what it programs. | 125 |
| [`salted_pin`](Witness/Predictors.lean#L79) |  | Pin: the simulator for pointers, call by call, and what it programs. | 49 |
| [`theft_pin`](Witness/Predictors.lean#L95) |  | Pin: the finder of Lemma 2 names the two keys that the simulator gave. | 45 |
| [`filled_cuts`](Witness/Wrappers.lean#L15) |  | Witness: shards filled by repeating the last row, as in the crate, are full and meet the premises on shards. | 4 |
| [`filled_count`](Witness/Wrappers.lean#L27) |  | Witness: their number is at most that of full shards and one more. | 4 |
| [`points_pin`](Witness/Wrappers.lean#L38) |  | Pin: the points of a path are those that the client hashes, and the keys tried are those extracted. | 19 |
| [`real_back`](Witness/Wrappers.lean#L51) |  | Pin: the real back, call by call, and the real world around it. | 119 |
| [`fresh_pin`](Witness/Wrappers.lean#L64) |  | Pin: the game of one generation. | 86 |
| [`assumptions_pin`](Witness/Wrappers.lean#L77) |  | Pin: the weak PRF under one key and under many, and the game with planted labels. | 69 |
| [`wins_pin`](Witness/Wrappers.lean#L94) |  | Pin: a server wins if all its proofs verify and the claim fails, and each audit game is of this form. | 142 |
| [`forks_pin`](Witness/Wrappers.lean#L105) |  | Pin: the same for Theorem 3, where the challenges are hashed from the server's output. | 279 |
| [`sealed_pin`](Witness/Wrappers.lean#L118) |  | Pin: an entry is sealed under the key cut from the generation's value at its first point. | 81 |
| [`cascade_worlds`](Witness/Wrappers.lean#L127) |  | Pin: the real and the simulated world of the cascade, and the two side terms of its bounds. | 267 |
| [`wrapper_reads`](Witness/Extractors.lean#L9) |  | Pin: the wrapper reads a witness from the extracted or guessed string alone, and its simulator sends pads. | 767 |
| [`job_reads`](Witness/Extractors.lean#L16) |  | Pin: a job reads each key from its own part of the string, and the directory joins the jobs. | 928 |
| [`joined_reads`](Witness/Extractors.lean#L24) |  | Pin: the joined system puts what a part extracts or guesses back in order, and does no more. | 122 |
| [`bytes_reads`](Witness/Extractors.lean#L33) |  | Pin: on bytes the extractor tries the strings that the queries give, and a guess is read from a hash of a label. | 1407 |
| [`query_reads`](Witness/Extractors.lean#L47) |  | Pin: one query gives a guess at the string, or the seed of a leaf with the sent commitment. | 639 |
| [`extract_game`](Witness/Games.lean#L9) |  | Pin: the directory is read from the queries before the root and one extracted key, and the finder gets the keys of two checks. | 116 |
| [`known_pin`](Witness/Games.lean#L28) |  | Pin: the two proofs of knowledge that a challenge hashes, and the challenges of the game with marks. | 76 |
| [`wrapper`](Witness/Met.lean#L94) | [`Sized`](Statement/Wrapper.lean#L51) | Witness: the premises of Theorem 1 and of Hiding hold for each job of the Ascon directory at ref.py's sizes, with shards of 2^18 rows. | 881 |
| [`Met.privacy`](Witness/Met.lean#L101) |  | Witness: the premises of Theorem 2 hold for that directory, against a player that hashes, inserts, looks up, rotates one name in a filled shard and challenges. | 1781 |
| [`hidden`](Witness/Met.lean#L112) |  | Witness: the premises of Theorem 4 hold for the anchored directory at these sizes, against a player that hashes, has a hidden name registered and audits. | 1990 |
| [`history`](Witness/Met.lean#L189) |  | Witness: the premises of Theorem 3 hold at 2^40 links, 2^-159 and four keys for Ascon's mode on some permutation of 320 bits, with a tree whose hash has no collision, proofs that send the witness with its hash, and a server of empty directories that asks for a challenge. | 313 |
| [`rows`](Witness/Met.lean#L199) |  | Witness: a row passes the anchor check of the Ascon directory, and an anchor of the small directory is marked. | 200 |
| [`quantumPrivacy`](Witness/Met.lean#L224) |  | Witness: the premises of Theorem 2 from quantum hiding hold for the Ascon directory with digests at its own errors, and for the same player. | 2186 |
| [`quantumHidden`](Witness/Met.lean#L238) |  | Witness: the premises of Theorems 3 and 4 against quantum queries hold for the anchored directory with digests at its own errors, but for the assumption on sums. | 2300 |
| [`aesPrivacy`](Witness/Met.lean#L260) |  | Witness: the premises of Theorem 2 hold for the AES directory at ref.py's sizes, with three names. | 1896 |
| [`kept`](Witness/Met.lean#L274) |  | Witness: an Ascon rotation of 2^18 rows has a true statement, and the simulator's record of a proof has a member. | 1236 |
| [`layout`](Witness/Met.lean#L289) |  | Witness: that rotation has a layout of 256 blocks of AES, and all its oracles have answers. | 1093 |
| [`idealPrivacy`](Witness/Met.lean#L300) |  | Witness: the premises of Theorem 2 for an ideal permutation hold at Ascon's maps, for fixed proofs and a player that calls the permutation. | 389 |
| [`marks`](Witness/Met.lean#L313) |  | Witness: with Ascon and shares in a field of 2^176 elements the test by inverses is sound for 2^40 links, and the bound with marks holds at 2^-134. | 542 |
| [`events`](Witness/Met.lean#L330) |  | Witness: two entries with one digest and a challenge that cancels are reachable on the small directories, and honest entries succeed and agree. | 233 |
| [`Bytes.served`](Witness/Met.lean#L632) |  | Witness: on some table a true lookup of one label on bytes is within the limits, its key holds its hashes, and the prover returns a proof. | 1398 |
| [`audits`](Witness/Met.lean#L361) |  | Witness: the premises of the audit against quantum queries hold for the Ascon directory with digests at its own error, against servers that hash and show no proof, at a work below 2^100. | 2077 |
| [`quantumHistory`](Witness/Met.lean#L375) |  | Witness: the premises of Theorem 3 against quantum queries hold at 2^40 links and 2^-159 for Ascon's mode on some permutation of 320 bits, with proofs that send the witness with its hash. | 422 |
| [`idealHistory`](Witness/Met.lean#L388) |  | Witness: the premises of Theorem 3 for an ideal permutation hold at Ascon's maps, for these proofs and a server that calls the permutation and answers absence. | 423 |
| [`markedHistory`](Witness/Met.lean#L403) |  | Witness: the premises of Theorem 3 with marks hold for Ascon and the test by inverses at 2^40 links and 2^-134, with proofs that send the witness with its hash. | 296 |
| [`page`](Witness/Met.lean#L424) |  | Witness: the players meet the page's counts in twelve generations, with shards of 2^18 and 2^16 rows and a work below 2^100. | 2304 |
| [`quantumWrapper`](Witness/Met.lean#L445) |  | Witness: the premises of Theorem 1 against quantum queries hold for an Ascon rotation of 2^18 rows and a prover that hashes and prints a proof. | 1587 |
| [`aesCounts`](Witness/Met.lean#L451) | [`Exact`](Statement/Keyed.lean#L20) | Witness: players and servers that hash meet the counts for the AES directory with digests, in twelve generations. | 2237 |
| [`asconTrivial`](Witness/Met.lean#L462) | [`Sums`](Statement/Anchored.lean#L46) | Witness: for Ascon itself the assumptions on sums and on few keys hold at the trivial values 1 and the number of keys. | 143 |
| [`sealing`](Witness/Met.lean#L466) |  | Witness: a distinguisher on entry keys that calls the permutation, hashes a place and asks for its values meets the budget. | 149 |
| [`tables`](Witness/Met.lean#L477) |  | Witness: all oracles of the proofs of the three directories have tables, and the cut into full shards keeps exactly the rows. | 2047 |
| [`simulator`](Witness/Met.lean#L486) |  | Witness: at Ascon's maps a simulator with three calls meets the premises of Lemma 2 for an ideal permutation. | 121 |
| [`confinable`](Witness/Met.lean#L492) | [`Setting`](Statement/Histories.lean#L37) | Witness: all premises under which a server passes hold for the small tree with a malformed update. | 87 |
| [`lemmas`](Witness/Met.lean#L499) |  | Witness: the premises of Lemmas 3 and 4 hold on the small directory, with a rotation of two names and a lookup after it. | 210 |
| [`idealAudit`](Witness/Met.lean#L522) |  | Witness: the premises of the audit and of the bounds on two keys for an ideal permutation hold at Ascon's maps, for proofs that send the witness with its hash and players that call the permutation. | 282 |
| [`marked`](Witness/Met.lean#L541) |  | Witness: the premises of Theorem 3 with marks, given the keys, hold on the small directory, which holds a marked anchor. | 270 |
| [`walks`](Witness/Met.lean#L553) | [`Fronts`](Quantum/Statement/Lifts.lean#L21) | Witness: the front of the Ascon directory under a player that hashes meets its counts, and on the small directory a walk leads through an update. | 2180 |
| [`totals`](Witness/Met.lean#L571) |  | Witness: the premises of the three totals for ideal primitives hold in twelve generations at the work 2^100, for fixed proofs and players that call the primitive. | 635 |
| [`blockPlanted`](Witness/MetTogether.lean#L37) | [`Exact`](Statement/Keyed.lean#L20) | Witness: the premises of Theorem 2 with planted labels hold for the AES directory at ref.py's sizes, on all blocks but two and in twelve generations, against a player that hashes, inserts, looks up, rotates one name in a filled shard and challenges. | 1891 |
| [`returned`](Witness/MetTogether.lean#L122) | [`Sized`](Statement/Wrapper.lean#L51) | Witness: for each shape of the Ascon directory at ref.py's sizes, a true statement has a table on which the prover returns a proof, and the rotation is between two keys. | 1599 |
| [`completing`](Witness/MetTogether.lean#L136) |  | Witness: the premises of completeness against quantum queries hold for the Ascon directory with digests and 2^32 counters, against a classical player that hashes once and names a true rotation between two keys. | 2054 |
| [`joining`](Witness/MetTogether.lean#L162) |  | Witness: the five shapes of the Ascon directory have simulators, an order, claims and answers, and classical players that hash once meet the counts at 2^64 queries, on a true rotation. | 1724 |
| [`hashedAudit`](Witness/MetTogether.lean#L188) |  | Witness: the premises of the audit with a random hash of 256 bits hold for the Ascon directory with digests and two public keys, against classical servers that hash once in the tree and once in the proofs, show no proof and hold one leaf. | 2075 |
| [`crated`](Witness/MetTogether.lean#L241) |  | Witness: on one table the crate accepts a lookup of one input and reads a public key, and the prover does not refuse a true key, the true label of that input, or a true rotation of 2^15 rows between two keys. | 1186 |

## Cipher

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`asconForms`](Cipher/Main/Forms.lean#L7) | [`AsconForms`](Cipher/Statement/Forms.lean#L71) | The audit of section 2 and Theorem 2 for the Ascon directory against quantum queries, on hashed trees with digests or a running transcript and on trees from an ideal cipher, for both key sizes. | 2341 |
| [`aesForms`](Cipher/Main/Forms.lean#L8) | [`AesForms`](Cipher/Statement/Forms.lean#L78) | The same for the AES directory, where privacy ends at a pseudorandom permutation with tests of its key. | 2451 |
| [`historyForms`](Cipher/Main/Forms.lean#L9) | [`HistoryForms`](Cipher/Statement/Forms.lean#L86) | Theorem 3 for the anchored directory against quantum queries, at the four forms of proof. | 2350 |
| [`hiddenForms`](Cipher/Main/Forms.lean#L10) | [`HiddenForms`](Cipher/Statement/Forms.lean#L97) | Theorem 4 for the anchored directory against quantum queries, at the four forms of proof. | 2481 |
| [`totals`](Cipher/Proof/Totals.lean#L52) | [`Totals`](Cipher/Statement/Totals.lean#L15) | With the values for ideal primitives, twelve generations and lookups of three labels, the bounds on privacy stay below 1/2 up to the work 2^110 for Ascon, 2^114 or 2^113 for AES and 2^112 or 2^111 for the anchored directory, and pass it one bit later. | 20 |
| [`sharedJoins`](Cipher/Proof/JoinHides.lean#L246) | [`SharedJoins`](Cipher/Statement/Shared.lean#L56) | Shapes of proof that share one primitive add their errors of soundness and hiding against quantum queries, and the shared calls of the other shapes' proofs count as classical queries. | 271 |
| [`cipherTrees`](Cipher/Main.lean#L50) | [`CipherTrees`](Cipher/Statement/Trees.lean#L92) | On trees from one ideal cipher, with salts of 96 bits and a running transcript, each shape is sound at 3W/2^128 and hides at about the root of 4W/2^128, if a statement that comes again gets the stored proof. | 1218 |
| [`numbers`](Cipher/Proof/Numbered.lean#L90) | [`Numbers`](Cipher/Statement/Numbered.lean#L20) | A number that each proof draws, sends and hashes takes the place of the store, at n^2 over the count of numbers. | 249 |
| [`numberedTrees`](Cipher/Proof/Numbered.lean#L157) | [`NumberedTrees`](Cipher/Statement/Numbered.lean#L35) | With numbers of 128 bits the bounds on trees from a cipher hold with no store, and n^2/2^128 more for hiding. | 1236 |
| [`cipherComplete`](Cipher/Proof/Complete.lean#L144) | [`CipherComplete`](Cipher/Statement/More.lean#L9) | On the listed shapes an honest proof on trees from a cipher fails only if no counter passes. | 1061 |
| [`layouts`](Cipher/Proof/Layouts.lean#L33) | [`Layouts`](Cipher/Statement/More.lean#L24) | A job has a layout in blocks of AES-128, with a salt of 96 bits and a counter of 32, if the blocks of a leaf hold its tape. | 557 |
| [`laidOut`](Cipher/Proof/Layouts.lean#L97) | [`LaidOut`](Cipher/Statement/More.lean#L28) | The three directories have layouts of 256 blocks for shards of up to 2^22 rows and lookups of up to 64 labels. | 1543 |
| [`cipherFigures`](Cipher/Proof/Layouts.lean#L116) | [`CipherFigures`](Cipher/Statement/More.lean#L36) | At 2^40 proofs, ten errors of hiding on trees from a cipher stay below 1/2 up to the work 2^117 and twelve up to 2^116, and the salts serve 2^63 proofs. | 294 |
| [`wiring`](Cipher/Witness/Pins.lean#L21) | [`Wiring`](Cipher/Witness/Pins.lean#L11) | Pins: nodes and leaves are encryptions under their seeds, the routines are those of the hashed form, and the simulator leaves the cipher alone. | 873 |
| [`blocks_pin`](Cipher/Witness/Pins.lean#L25) |  | Pin: a block is the salt and then the counter, and a commitment is cut in halves. | 286 |
| [`number_pin`](Cipher/Witness/Pins.lean#L28) |  | Pin: the number is drawn, sent and checked. | 41 |
| [`served`](Cipher/Witness/Pins.lean#L45) |  | A listed statement is served and another is not, and a prover that gives up or a verifier that refuses is incomplete. | 115 |
| [`shares_needed`](Cipher/Witness/Pins.lean#L57) |  | A simulator that programs a shared point shows in its own game, and the joined simulator programs none. | 125 |
| [`store_matters`](Cipher/Witness/Pins.lean#L67) |  | A simulator whose second proof differs is caught without the store and not with it. | 104 |
| [`trees`](Cipher/Witness/Pins.lean#L86) |  | At shards of 2^18 rows and lookups of three labels, Ascon rotation has a form, and each directory has the layouts of at most 256 blocks that the form on trees from a cipher needs. | 1555 |
| [`asconPage`](Cipher/Main/Page.lean#L65) | [`AsconPage`](Cipher/Statement/Page.lean#L21) | At twelve generations, lookups of three labels, shards of 2^18 rows and 2^40 proofs, the audit and Theorem 2 for Ascon hold with the totals' errors for soundness and hiding, beside the terms for the mode and for second keys, in all four forms and for both key sizes. | 2345 |
| [`aesPage`](Cipher/Main/Page.lean#L71) | [`AesPage`](Cipher/Statement/Page.lean#L27) | The same for the AES directory. | 2456 |
| [`historyPage`](Cipher/Main/Page.lean#L77) | [`HistoryPage`](Cipher/Statement/Page.lean#L35) | Theorem 3 at these numbers, where the assumption on sums at 2^-128 costs W/2^128. | 2353 |
| [`hiddenPage`](Cipher/Main/Page.lean#L86) | [`HiddenPage`](Cipher/Statement/Page.lean#L45) | Theorem 4 at these numbers. | 2482 |
| [`formsComplete`](Cipher/Proof/Stalls.lean#L285) | [`FormsComplete`](Cipher/Statement/Complete.lean#L8) | In each form an honest proof of a listed shape fails with chance at most the work times the chance that no counter passes, against quantum queries. | 1407 |
| [`rows`](Cipher/Witness/FormPins.lean#L14) |  | Pin: the system, simulator, oracles, store and both errors of each form. | 1286 |
| [`forms`](Cipher/Witness/FormPins.lean#L35) |  | Witness: each directory has all four forms at the page's sizes. | 1551 |
| [`sets`](Cipher/Witness/FormPins.lean#L58) |  | Pin: the two parameter sets and the terms of the errors of hiding. | 283 |
| [`quantum`](Cipher/Witness/FormPins.lean#L85) |  | Witness and pin: one query in superposition meets the budgets of both privacy games, and is in no budget with one classical query. | 173 |
| [`budgets`](Cipher/Witness/FormPins.lean#L106) |  | Pin: what the budgets of attackers and fronts count. | 122 |
| [`Pins.lax_fails`](Cipher/Witness/FormPins.lean#L115) | [`Audits`](Cipher/Statement/Forms.lean#L65) | Control: a verifier that accepts everything fails the audit at each error below 1. | 355 |
| [`leaky_fails`](Cipher/Witness/FormPins.lean#L128) | [`Private`](Cipher/Statement/Forms.lean#L66) | Control: a prover that sends the new key fails privacy at each error below 1/2. | 397 |
| [`auditTotals`](Cipher/Proof/Totals.lean#L98) | [`AuditTotals`](Cipher/Statement/Totals.lean#L22) | With the values for ideal primitives the audits stay below 1/2 up to the work 2^123 for Ascon and 2^122 for AES and for Theorem 3, and the numbered form serves 2^62 proofs. | 13 |
| [`formCounts`](Cipher/Proof/FormCounts.lean#L12) | [`FormCounts`](Cipher/Statement/Counts.lean#L11) | In each of the four forms the prover, the verifier and the simulator make the stated calls, and the reductions to binding and to one generation keep the quantum queries and add these calls. | 1763 |
| [`sealerCounts`](Cipher/Proof/FormCounts.lean#L31) | [`SealerCounts`](Cipher/Statement/Counts.lean#L22) | The same for the distinguisher on entry keys in the anchored directory. | 2404 |
| [`sums_left`](Cipher/Witness/Reads.lean#L12) |  | Corollary: with perfect proofs, single keys and no collision, Theorem 3 leaves the term for sums alone, for any number of rotations, with trees and with paths. | 424 |
| [`sums_met`](Cipher/Witness/Reads.lean#L36) |  | Witness: a directory with a rotation meets these premises, and so does a fork that one challenge lets pass. | 203 |
| [`rooted_pin`](Cipher/Witness/Reads.lean#L44) |  | Pin: the collider of Theorem 3 lists the clients' entries and paths alone, and no collision elsewhere. | 186 |
| [`history_at`](Cipher/Witness/Reads.lean#L56) |  | Corollary: Theorem 3 at each form with 136-bit keys, eleven rotations and 2^40 links. | 2334 |
| [`hidden_at`](Cipher/Witness/Reads.lean#L85) |  | Corollary: both forms of Theorem 4 with all names hidden. | 650 |
| [`hiddenForms_at`](Cipher/Witness/Reads.lean#L104) |  | Corollary: Theorem 4 at each form with 136-bit keys and all names hidden. | 2473 |
| [`totalAlternating`](Cipher/Proof/IdealTotals.lean#L14) | [`TotalAlternating`](Cipher/Statement/IdealTotals.lean#L12) | At twelve generations Theorem 2 for an ideal permutation is within the first sum of the totals, for both sizes of key, at a work that counts labels as rounds. | 394 |
| [`totalBlock`](Cipher/Proof/IdealTotals.lean#L21) | [`TotalBlock`](Cipher/Statement/IdealTotals.lean#L21) | Theorem 2 for an ideal cipher is within the second sum of the totals. | 386 |
| [`totalHidden`](Cipher/Proof/IdealTotals.lean#L27) | [`TotalHidden`](Cipher/Statement/IdealTotals.lean#L30) | Theorem 4 for an ideal permutation is within the third sum of the totals. | 546 |
| [`shallow`](Cipher/Proof/IdealTotals.lean#L42) | [`Shallow`](Cipher/Statement/IdealTotals.lean#L45) | With 2^40 labels as rounds, 2^68 quantum queries at any smaller depth count as the work 2^110, and 2^67 stay below it. | 6 |
| [`valued`](Cipher/Witness/Values.lean#L13) |  | Pin: the bound on keyed calls at two and three points to a coset, below 2^-10 at the work 2^100 and 2^40 requests. | 17 |
| [`oneQuery`](Cipher/Witness/Values.lean#L35) |  | Pin: the values for an anchored generation and for entry keys at one quantum query and one request, with keys of 136 bits. | 286 |
| [`budgetMet`](Cipher/Witness/Values.lean#L58) |  | Witness: a quantum query to the permutation and a request meet the budget of the ideal values, and one classical query does not serve. | 115 |
| [`spelled`](Cipher/Witness/Lifted.lean#L9) |  | Pin: what the advantage and the budgets of attackers and of key generation say. | 296 |
| [`spends`](Cipher/Witness/Lifted.lean#L37) |  | Witness: one quantum query to the primitive, and one call of each kind, meet the budget of the ideal games. | 185 |
| [`audit`](Cipher/Witness/Lifted.lean#L62) |  | Pin: the audit for an ideal permutation at a server with one quantum query to it. | 273 |
| [`lifted`](Cipher/Witness/Lifted.lean#L72) |  | Witness: key generation takes two hash calls, and the namer and the distinguisher keep one query in superposition. | 313 |
| [`liftedHidden`](Cipher/Witness/Lifted.lean#L88) | [`Counted`](../Qrom/Statement/Counted.lean#L22) | Pin: the distinguisher on entry keys keeps one query in superposition to the points of labels. | 445 |
| [`PagePins.lax_fails`](Cipher/Witness/PagePins.lean#L44) |  | Control: on any oracles and after any counted queries, a verifier that accepts everything fails each audit at each error below 1, the second across a rotation. | 343 |
| [`one_query`](Cipher/Witness/PagePins.lean#L82) | [`Counted`](../Qrom/Statement/Counted.lean#L22) | Witness: one query in superposition to the oracles of the proofs is within the audit's budget. | 102 |
| [`terms`](Cipher/Witness/PagePins.lean#L91) |  | Pin: on each suite and at all counts the bound on privacy has two terms for second keys and four for each generation, and no more. | 337 |
| [`sound_pin`](Cipher/Witness/PagePins.lean#L107) |  | Pin: the page's error of soundness for one shape. | 5 |
| [`PagePins.ascon`](Cipher/Witness/PagePins.lean#L123) |  | At 2^40 queries in 2^40 rounds and 2^64 classical ones, the proofs cost the Ascon directory at most 1/2 in the audits and 2^-9 in Theorem 2, in each form and for both key sizes. | 2330 |
| [`PagePins.aes`](Cipher/Witness/PagePins.lean#L130) |  | The same for the AES directory. | 2440 |
| [`history`](Cipher/Witness/PagePins.lean#L139) |  | The same for Theorem 3, over eleven rotations with up to 2^40 links. | 2338 |
| [`PagePins.hidden`](Cipher/Witness/PagePins.lean#L152) |  | The same for Theorem 4, with 2^36 registrations and updates and any hidden names. | 2465 |
| [`PagePins.complete`](Cipher/Witness/PagePins.lean#L171) |  | Each shape of the Ascon directory has a true statement whose honest proof fails with chance at most 5/2^160 in each form. | 1970 |
| [`loose_fails`](Cipher/Witness/PagePins.lean#L63) | [`StaysAt`](Cipher/Statement/Forms.lean#L54) | Control: a verifier that checks lookups and accepts every rotation fails the audited game. | 330 |
| [`Joined.ascon`](Cipher/Witness/PinsClose.lean#L24) |  | Pin: with the ideal values as premises, the written-out audits for Ascon stay below 1/2 up to the work 2^123 on whole transcripts, and privacy up to 2^110. | 2316 |
| [`Joined.aes`](Cipher/Witness/PinsClose.lean#L51) |  | Pin: the same for AES, at 2^122 and 2^113. | 2424 |
| [`histories`](Cipher/Witness/PinsClose.lean#L80) |  | Pin: Theorem 3 on whole transcripts stays below 1/2 up to 2^122 beside collisions, for any number of rotations. | 2340 |
| [`Joined.hidden`](Cipher/Witness/PinsClose.lean#L96) |  | Pin: Theorem 4 stays below 1/2 up to 2^111, for each first generation and set of hidden names. | 2467 |
| [`coded`](Cipher/Witness/PinsClose.lean#L117) |  | Witness: entries have a finite code that is one to one on epochs below 2^64. | 5 |
| [`hashes`](Cipher/Witness/PinsClose.lean#L127) |  | Pin: the terms for the tree's hash in both audits and for the digest in Theorem 3, at each number of quantum queries. | 236 |
| [`Joined.complete`](Cipher/Witness/PinsClose.lean#L146) |  | Pin: completeness of the Ascon directory's forms, at each number of quantum queries. | 2039 |
| [`blank_guess`](Cipher/Witness/Guesses.lean#L7) |  | Pin: for padded messages, the guess is the witness that the query spells. | 253 |
| [`list_guess`](Cipher/Witness/Guesses.lean#L18) |  | Pin: each form of the list proof has this simulator, which reads the witness as the wrapper does. | 785 |
| [`joined_guess`](Cipher/Witness/Guesses.lean#L30) |  | Pin: joined and numbered simulators pass on the guesses of their parts. | 122 |
| [`directory_guess`](Cipher/Witness/Guesses.lean#L43) |  | Pin: the directory's simulators join those of its jobs. | 1117 |

## Quantum

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`audit`](Quantum/Proof/Audit.lean#L80) | [`Audit`](Quantum/Statement/Audit.lean#L33) | Without extraction, one root gives one answer and entries stay, up to a false statement, a named public key with two keys and a break of the tree's hash, also at a bound on soundness against quantum queries. | 309 |
| [`outputLifts`](Quantum/Proof/Audit.lean#L13) | [`OutputLifts`](Quantum/Statement/Audit.lean#L48) | The reductions of the audit and of Theorem 3 read the server's output alone, and keep its counts. | 94 |
| [`collisions`](Quantum/Proof/Lucky.lean#L33) | [`Collisions`](Quantum/Statement/Audit.lean#L59) | Two points with one hash, or a point with the empty value, are named with chance at most (W² + W) over the number of values. | 130 |
| [`theorem3`](Quantum/Proof/Histories.lean#L120) | [`Theorem3`](Quantum/Statement/Histories.lean#L34) | Theorem 3 against quantum queries, with trees or with roots and paths: a false statement, a named point with two keys, a collision, and the work times the error on sums. | 458 |
| [`Small.premises`](Quantum/Witness/Audit.lean#L12) | [`Sound`](Quantum/Statement/Tested.lean#L40) | Witness: proofs that send the witness are sound with no error. | 170 |
| [`honest_run`](Quantum/Witness/Audit.lean#L92) |  | Witness: an honest rotation passes, and all terms of the audit are zero. | 318 |
| [`liar_pin`](Quantum/Witness/Audit.lean#L19) |  | Pin: the liar takes the first statement with no witness. | 16 |
| [`doubles_pin`](Quantum/Witness/Audit.lean#L27) |  | Pin: the game on binding is won exactly if two keys open a listed public key. | 27 |
| [`breaks_pin`](Quantum/Witness/Audit.lean#L31) |  | Pin: on a hash of one bit, one point wins with chance 1/2 and two points with 3/4. | 47 |
| [`namer_pin`](Quantum/Witness/Audit.lean#L87) |  | Pin: the namers print the public keys of the lookups or of the audited epochs. | 83 |
| [`false_statement`](Quantum/Witness/Audit.lean#L56) |  | Control: with a verifier that accepts everything the game is won, and only the liar wins with it. | 226 |
| [`two_keys`](Quantum/Witness/Audit.lean#L71) |  | Control: with two keys for one public key the game is won, and only the namer wins with it. | 225 |
| [`constant_hash`](Quantum/Witness/Audit.lean#L79) |  | Control: with a constant hash the audited game is won, and only the collider wins with it. | 258 |
| [`bound_pin`](Quantum/Witness/Histories.lean#L12) |  | Pin: the points that must bind a key, and the number of pairs of entries compared, on the small directory. | 137 |
| [`honest_history`](Quantum/Witness/Histories.lean#L15) |  | Witness: an honest directory passes with no point with two keys, no collision and no bad challenge. | 243 |
| [`sums_needed`](Quantum/Witness/Histories.lean#L21) |  | Control: under one challenge a fork passes with true statements, single keys and no collision. | 227 |
| [`clash_needed`](Quantum/Witness/Histories.lean#L26) |  | Control: with a constant digest the game is won, beyond the term for sums. | 318 |
| [`seal_needed`](Quantum/Witness/Histories.lean#L40) |  | Control: with a second key for a seal a client misses an update. | 315 |
| [`privacy`](Quantum/Proof/Rounds.lean#L94) | [`QPrivacy`](Quantum/Statement/Privacy.lean#L115) | Theorem 2 for shadows of quantum attackers: two gaps of hiding, two chances of a second key and 4N advantages against one generation with tests. | 336 |
| [`runLifts`](Quantum/Proof/Lifts.lean#L122) | [`RunLifts`](Quantum/Statement/Lifts.lean#L29) | The front of the game keeps a quantum attacker's counts, adds one hash for each input of a lookup, and asks for N keys. | 176 |
| [`lifts`](Quantum/Proof/Lifts.lean#L255) | [`Lifts`](Quantum/Statement/Lifts.lean#L38) | The reductions keep superposition, with one test for each query at most and counted classical calls. | 308 |
| [`privacyBound`](Quantum/Proof/Bound.lean#L143) | [`PrivacyBound`](Quantum/Statement/Lifts.lean#L58) | Theorem 2 from quantum hiding, where second keys cost their chance at key generation. | 400 |
| [`opened_holds`](Quantum/Proof/Bound.lean#L166) | [`Opened`](Quantum/Statement/Links.lean#L18) | The game with tests follows from the game with none, up to a second key and a stray key. | 212 |
| [`blockLink`](Quantum/Proof/Cipher.lean#L7) | [`BlockLink`](Quantum/Statement/Links.lean#L44) | One generation of the AES form is the PRP game, with tests and without, and keyed calls are classical. | 278 |
| [`sameGames`](Quantum/Witness/Privacy.lean#L13) | [`SameGames`](Quantum/Witness/PrivacySpec.lean#L9) | Pin: on random oracles and with no test the world and the game of one generation are the classical ones. | 141 |
| [`stores`](Quantum/Witness/Privacy.lean#L23) | [`Stores`](Quantum/Witness/PrivacySpec.lean#L14) | Pin: what is stored and noted, and what the real world answers. | 100 |
| [`singles`](Quantum/Witness/Privacy.lean#L27) | [`Singles`](Quantum/Witness/PrivacySpec.lean#L25) | Pin: the only witness, and public keys with two keys. | 34 |
| [`tests`](Quantum/Witness/Privacy.lean#L32) | [`Tests`](Quantum/Witness/PrivacySpec.lean#L33) | Pin: a guess is right only at the witness and after the request, and tests go to held keys or to the generation under test. | 155 |
| [`gaps`](Quantum/Witness/Privacy.lean#L34) | [`Gaps`](Quantum/Witness/PrivacySpec.lean#L43) | Witness and control: fixed proofs hide, and no simulator hides proofs that send the witness. | 210 |
| [`tested`](Quantum/Witness/Privacy.lean#L52) | [`Tested`](Quantum/Witness/PrivacySpec.lean#L47) | Pin: a test of a key of one bit gains a half once the key is made, and nothing before. | 131 |
| [`doubled`](Quantum/Witness/Privacy.lean#L56) | [`Doubled`](Quantum/Witness/PrivacySpec.lean#L51) | Control: with two keys for one public key the game is lost while all other terms are zero. | 361 |
| [`shown_holds`](Quantum/Witness/Privacy.lean#L71) | [`Shown`](Quantum/Witness/PrivacySpec.lean#L65) | Witness and control: the premises hold together, and a public key that shows the key loses the game. | 309 |
| [`Small.marks`](Quantum/Witness/Privacy.lean#L80) | [`Marks`](Quantum/Witness/PrivacySpec.lean#L70) | Pin: what each mark counts, and which calls may be made in superposition. | 25 |
| [`inhabited`](Quantum/Witness/Privacy.lean#L81) |  | The types of simulators and distinguishers have members. | 24 |
| [`hidden`](Quantum/Proof/Hidden/Top.lean#L65) | [`Hidden`](Quantum/Statement/Hidden.lean#L58) | Theorem 4 with no count of queries: two gaps of hiding, two chances of a second key, 2N advantages against one generation, two against entry keys and 2(aN)²/&#124;F&#124;. | 570 |
| [`hiddenLifts`](Quantum/Proof/Hidden/Lifts.lean#L158) | [`HiddenLifts`](Quantum/Statement/HiddenLifts.lean#L25) | The server is a counted front for each family of oracles, and the distinguisher on entry keys keeps queries and rounds and makes at most aN requests, at different places. | 479 |
| [`hiddenBound`](Quantum/Proof/Hidden/Bound.lean#L69) | [`HiddenBound`](Quantum/Statement/HiddenLifts.lean#L43) | Theorem 4 for a system that hides against quantum queries, with the chance that key generation gives a second key. | 633 |
| [`sameGame`](Quantum/Witness/Hidden.lean#L14) | [`SameGame`](Quantum/Witness/Hidden.lean#L9) | Pin: on random oracles and with no store, the game is that of the classical Theorem 4. | 261 |
| [`seals`](Quantum/Witness/Hidden.lean#L30) | [`Seals`](Quantum/Witness/Hidden.lean#L28) | Witness and control: a uniform table is perfect in the game on entry keys, a function that ignores its key loses by 255/256, and a repeated place is refused. | 57 |
| [`placed`](Quantum/Witness/Hidden.lean#L41) | [`Places`](Quantum/Witness/Hidden.lean#L40) | Pin: the places of a program are those that it names. | 34 |
| [`Sealed.premises`](Quantum/Witness/Hidden.lean#L53) | [`Premises`](Quantum/Witness/Hidden.lean#L45) | Witness: the premises of the bound from hiding hold together, with one hidden entry sealed. | 475 |
| [`asked`](Quantum/Witness/Hidden.lean#L70) | [`Asked`](Quantum/Witness/Hidden.lean#L67) | Pin: the distinguisher on entry keys asks for a place exactly if the entry is late and hidden. | 261 |
| [`budget`](Quantum/Witness/Hidden.lean#L81) | [`Budget`](Quantum/Witness/Hidden.lean#L77) | Pin: the budget counts registrations and updates, audits and lookups apart. | 86 |
| [`figure`](Quantum/Witness/Hidden.lean#L85) | [`Figure`](Quantum/Witness/Hidden.lean#L84) | With 2^40 registrations and updates in 16 generations the term for labels that meet is at most 2^-231. | 2 |
| [`blanks`](Quantum/Proof/Blank.lean#L160) | [`Blanks`](Quantum/Statement/Blank.lean#L45) | A simulator that sends pads alone, and shifts them after a right guess, has the law of the one that is handed the prover's messages. | 337 |
| [`blank_ok`](Quantum/Proof/Lists.lean#L13) | [`Ok`](Quantum/Statement/Blank.lean#L19) | The list proof's messages are the pads at a named shift, and witnesses are read back from labels. | 303 |
| [`joinAdds`](Quantum/Proof/Join.lean#L238) | [`JoinAdds`](Quantum/Statement/Join.lean#L58) | Over several shapes the gaps of hiding and the errors of soundness add up, each at a named adversary against its shape. | 251 |
| [`joinLifts`](Quantum/Proof/Joins.lean#L59) | [`JoinLifts`](Quantum/Statement/Join.lean#L64) | These adversaries keep the quantum queries, rounds, classical queries and requests. | 203 |
| [`joinsPost`](Quantum/Proof/Joins.lean#L134) | [`Joins`](Quantum/Statement/Join.lean#L70) | Quantum soundness, hiding and counts pass to the joined system, with the sum of the bounds. | 335 |
| [`hashedDigests`](Quantum/Proof/Hashed.lean#L88) | [`Digests`](Quantum/Statement/Hashed.lean#L48) | With digests and labels that cover the commitments, each shape is sound up to W/2^129 and the bound for digests, and hides up to sqrt(W/2^128), n²/2^127 and smaller terms. | 1275 |
| [`hashedRunning`](Quantum/Proof/Hashed.lean#L108) | [`Running`](Quantum/Statement/Hashed.lean#L57) | On a running transcript each shape is sound up to 3W/2^128, and hides with no term for rounds. | 1283 |
| [`coveredAt`](Quantum/Proof/Hashed.lean#L132) | [`CoveredAt`](Quantum/Statement/Hashed.lean#L81) | ref.py's two parameter sets, with labels that cover the commitments, meet the premises, with the same counts and chance of giving up. | 572 |
| [`hashedComplete`](Quantum/Proof/HashedMore.lean#L37) | [`HashedComplete`](Quantum/Statement/HashedFigures.lean#L10) | An honest proof of a listed shape fails only if no counter passes, with digests for every program. | 1032 |
| [`allDigests`](Quantum/Proof/HashedMore.lean#L55) | [`AllDigests`](Quantum/Statement/HashedFigures.lean#L19) | From 2^22 counters on, that chance is below 2^-380 a shape. | 549 |
| [`jobsFinite`](Quantum/Proof/HashedMore.lean#L69) | [`JobsFinite`](Quantum/Statement/HashedFigures.lean#L22) | The jobs of the three directories have finitely many statements. | 1086 |
| [`written`](Quantum/Proof/HashedMore.lean#L79) | [`Written`](Quantum/Statement/HashedFigures.lean#L26) | Such jobs have running transcripts. | 315 |
| [`hideFigures`](Quantum/Proof/HashedMore.lean#L94) | [`HideFigures`](Quantum/Statement/HashedFigures.lean#L31) | Ten copies of the hiding term stay below 1/2 up to the work 2^119 at 2^40 proofs, pass it at 2^120, and pass 1 at 2^62 proofs. | 10 |
| [`soundFigures`](Quantum/Proof/HashedMore.lean#L115) | [`SoundFigures`](Quantum/Statement/HashedFigures.lean#L37) | Soundness over all shapes stays below 1/2 up to the work 2^116 or 2^115 with digests, and 2^123 or 2^122 on a running transcript. | 9 |
| [`Trees.premises`](Quantum/Witness/Hashed.lean#L11) |  | Witness: the premises of both forms hold for the Ascon and AES directories. | 1397 |
| [`looks_plays`](Quantum/Witness/Hashed.lean#L26) | [`Plays`](../Vole/Statement/QuantumHide.lean#L80) | Witness: a player with one request meets the counts. | 97 |
| [`shows`](Quantum/Witness/Hashed.lean#L30) |  | Control: if a proof shows which of two witnesses made it, no simulator serves both. | 95 |
| [`printing_loses`](Quantum/Witness/Hashed.lean#L55) | [`Hides`](Quantum/Statement/Tested.lean#L44) | Control: a prover that prints its witness does not hide, whatever the simulator. | 200 |
| [`same_salt`](Quantum/Witness/Hashed.lean#L63) |  | Control: a prover that always sends one salt is told from the simulator. | 329 |
| [`salt_drawn`](Quantum/Witness/Hashed.lean#L104) |  | Pin: both forms draw the salt. | 417 |
| [`unpadded`](Quantum/Witness/Hashed.lean#L107) | [`Ok`](Quantum/Statement/Blank.lean#L19) | Control: messages with no pads meet the simulator's premise under no shift. | 303 |
| [`wrong_guess`](Quantum/Witness/Hashed.lean#L91) |  | Pin: a wrong guess gets only what the proof of work installed, and nothing is set at the start. | 253 |
| [`right_guess`](Quantum/Witness/Hashed.lean#L95) |  | Pin: a right guess gets the hidden answer at shifted pads. | 253 |
| [`refusals`](Quantum/Witness/Hashed.lean#L118) |  | Pin: statements of no listed shape are refused alike in both worlds, and listed ones get the code of their shape. | 145 |
| [`modeAlternating`](Quantum/Proof/Modes/Top.lean#L135) | [`ModeAlternating`](Quantum/Statement/Modes.lean#L41) | For an ideal permutation, one generation of the alternating VRF, even or odd and with tests, is told from an ideal one with at most sqrt(16W/2^128) + (W/2^128)^3 and small terms, where label requests count as rounds. | 269 |
| [`modeAnchored`](Quantum/Proof/Modes/Top.lean#L143) | [`ModeAnchored`](Quantum/Statement/Modes.lean#L48) | The same bound holds for one generation of the anchored directory. | 297 |
| [`modeSealing`](Quantum/Proof/Modes/Top.lean#L152) | [`ModeSealing`](Quantum/Statement/Modes.lean#L55) | Fresh keys at four hashed points each are told from uniform values with at most sqrt(16W/2^128) + (W/2^124)^3 and small terms, whatever the number of keys up to 2^54. | 212 |
| [`modeBlock`](Quantum/Proof/Modes/Doubles.lean#L141) | [`ModeBlock`](Quantum/Statement/Modes.lean#L62) | An ideal cipher with tests of the key is a pseudorandom permutation up to sqrt(W over the number of keys), with free requests. | 130 |
| [`doublesKeyed`](Quantum/Proof/Modes/Doubles.lean#L106) | [`DoublesKeyed`](Quantum/Statement/Modes.lean#L67) | For an ideal permutation, a point and value with two keys of κ bits are named with chance at most W/2^(320 - κ). | 138 |
| [`doublesBlock`](Quantum/Proof/Modes/Doubles.lean#L72) | [`DoublesBlock`](Quantum/Statement/Modes.lean#L73) | For an ideal cipher, a public key of the AES form with two keys is named with chance at most 2W/2^128. | 177 |
| [`doublesPub`](Quantum/Proof/Modes/Use.lean#L9) | [`DoublesPub`](Quantum/Statement/ModesUse.lean#L21) | The bound on two keys holds for the public keys of both Ascon forms. | 203 |
| [`lonelyIdeal`](Quantum/Proof/Modes/Use.lean#L29) | [`LonelyIdeal`](Quantum/Statement/ModesUse.lean#L10) | An honest public key has a second key with chance at most 4/2^(320 - κ) for an ideal permutation and 10/2^128 for an ideal cipher. | 176 |
| [`modeFigures`](Quantum/Proof/Modes/Top.lean#L164) | [`ModeFigures`](Quantum/Statement/Modes.lean#L79) | The values stay below 1/2 up to the work 2^121, and pass it at 2^122 for Ascon and reach it at 2^126 for AES. | 5 |
| [`Modes.marks`](Quantum/Witness/Modes.lean#L15) | [`Marks`](Quantum/Witness/Modes.lean#L10) | Pin: which calls are oracles, tests, hashes of inputs and requests. | 14 |
| [`meets`](Quantum/Witness/Modes.lean#L30) | [`Meets`](Quantum/Witness/Modes.lean#L26) | Witness: a program with one call of each kind meets the budget, and the value is below 2^-8 at 2^64 queries in 2^40 rounds. | 127 |
| [`keyless`](Quantum/Witness/Modes.lean#L59) | [`Keyless`](Quantum/Witness/Modes.lean#L47) | Control: with no key in the cipher a generation is told apart, and a point has two keys. | 175 |
| [`pins`](Quantum/Witness/Modes.lean#L96) | [`Pins`](Quantum/Witness/Modes.lean#L80) | Pin: one test gains one over the number of keys, a place has one key of its own, and a repeated place is refused. | 66 |
| [`callingTeller`](Quantum/Proof/Primitive/Teller.lean#L94) | [`CallingTeller`](Quantum/Statement/Primitive.lean#L57) | With an attacker that calls the primitive, a named program is the distinguisher for a generation at each table, and its calls, tests, hashes and requests are counted. | 262 |
| [`idealAlternating`](Quantum/Proof/Primitive/Whole.lean#L77) | [`IdealAlternating`](Quantum/Statement/Primitive.lean#L78) | Theorem 2 for an ideal permutation and a simulator that does not read it: two errors of hiding, 8N/2^(320 - κ) and 4N values of the mode. | 384 |
| [`idealBlock`](Quantum/Proof/Primitive/Whole.lean#L107) | [`IdealBlock`](Quantum/Statement/Primitive.lean#L87) | Theorem 2 for an ideal cipher: two errors of hiding, 20N over the number of blocks and 4N sqrt(W over the number of keys). | 375 |
| [`idealAudits`](Quantum/Proof/Primitive/Whole.lean#L151) | [`IdealAudits`](Quantum/Statement/Primitive.lean#L107) | The audit for ideal primitives: the error of soundness, W/2^(320 - κ) or 2W/2^128, and the collisions of the tree's hash. | 369 |
| [`idealHistories`](Quantum/Main.lean#L5) | [`IdealHistories`](Quantum/Statement/PrimitiveHidden.lean#L38) | Theorem 3 for an ideal permutation: the error of soundness, W/2^(320 - κ), W/2^159, a share 2^-(2^40) and collisions. | 438 |
| [`idealHidden`](Quantum/Main.lean#L6) | [`IdealHidden`](Quantum/Statement/PrimitiveHidden.lean#L21) | Theorem 4 for an ideal permutation that serves all keys and G: two errors of hiding, 8N/2^(320 - κ), 2N values for generations, two for entry keys and labels that meet. | 538 |
| [`fixes`](Quantum/Witness/Primitive.lean#L24) | [`Fixes`](Quantum/Witness/Primitive.lean#L12) | Pin: calls to the primitive are answered from the table, and other calls are passed on. | 63 |
| [`oneKey`](Quantum/Witness/Primitive.lean#L40) | [`OneKey`](Quantum/Witness/Primitive.lean#L34) | Witness and control: fixed proofs and an attacker with one call meet the premises, and it wins against a cipher with one key. | 388 |
| [`sizes`](Quantum/Witness/Primitive.lean#L71) | [`Sizes`](Quantum/Witness/Primitive.lean#L63) | Witness: the page's maps meet the sizes, an entry's key is uniform, and an attacker on the anchored directory meets the budget. | 186 |
| [`treeHash`](Quantum/Proof/TreeHash.lean#L150) | [`TreeHash`](Quantum/Statement/TreeHash.lean#L63) | With the tree's hash as a random oracle, the audit's terms for it are at most (W² + W) over the number of values, at a named finder that rebuilds the paths by counted classical calls. | 252 |
| [`treeFigure`](Quantum/Proof/TreeHash.lean#L217) | [`TreeFigure`](Quantum/Statement/TreeHash.lean#L117) | At 10^11 leaves the finder adds under 2^46 calls, and the bound is below 2^-15 up to the work 2^120. | 4 |
| [`historyHash`](Quantum/Proof/TreeHash.lean#L181) | [`HistoryHash`](Quantum/Statement/TreeHash.lean#L101) | The same for Theorem 3: the term splits into digests and trees, and each is bounded at a named finder with counted calls. | 330 |
| [`routines`](Quantum/Witness/TreeHash.lean#L7) |  | Pin: the finder's routines give the points, paths and subtrees of the fixed tree. | 72 |
| [`pairs`](Quantum/Witness/TreeHash.lean#L13) |  | Pin: which pair the finder prints. | 3 |
| [`half`](Quantum/Witness/TreeHash.lean#L35) |  | Pin: the mean is over all hashes. | 2 |
| [`auditHashed`](Quantum/Proof/AuditHashed.lean#L18) | [`AuditHashed`](Quantum/Statement/AuditHashed.lean#L8) | In the mean over the tree's hash, a server wins the audit with the error of soundness, the chance of naming a key with two keys, and (W² + W) over the number of values. | 284 |
| [`hashed`](Quantum/Witness/AuditHashed.lean#L13) |  | Witness: on the small directory only the bound on collisions is left. | 304 |
| [`teller_pin`](Quantum/Witness/Reductions.lean#L14) |  | Pin: the distinguisher for a generation runs the front on its back, and gives the verdict. | 124 |
| [`asker_pin`](Quantum/Witness/Reductions.lean#L47) |  | Pin: the adversaries against hiding and binding run the real back, and read only the statements that were proved. | 126 |
| [`sealer_pin`](Quantum/Witness/Reductions.lean#L73) |  | Pin: the distinguisher on entry keys sets the values that it is given into entries, and gives the verdict. | 233 |
| [`storing_pin`](Quantum/Witness/Reductions.lean#L90) |  | Pin: one call of a front that stores its proofs. | 34 |
| [`opened_pin`](Quantum/Witness/Reductions.lean#L98) |  | Pin: the step from tests to none checks a key against the public key, and gives the verdict. | 54 |
| [`ciphered_pin`](Quantum/Witness/Reductions.lean#L105) |  | Pin: the reduction for the AES form asks its cipher for the public key and the labels, and passes tests on. | 54 |
| [`output_pin`](Quantum/Witness/Reductions.lean#L120) |  | Pin: the reductions of the audit read the server's output alone. | 19 |
| [`pairFinder_pin`](Quantum/Witness/Reductions.lean#L126) |  | Pin: the finder of collisions runs the server, and names two of the points that it hashed. | 28 |
| [`shape_pin`](Quantum/Witness/Reductions.lean#L138) |  | Pin: the adversaries against one shape run the other shapes, and pass on the verdict or the claim. | 119 |
| [`fresh_pin`](Quantum/Witness/Wrappers.lean#L12) |  | Pin: the game of one generation with tests, call by call, and the term for second keys. | 100 |
| [`gap_pin`](Quantum/Witness/Wrappers.lean#L30) |  | Pin: the two worlds of hiding, call by call. | 97 |
| [`modes_pin`](Quantum/Witness/Wrappers.lean#L46) |  | Pin: the games on entry keys and on a permutation with tests. | 54 |
| [`lists_pin`](Quantum/Witness/Wrappers.lean#L61) |  | Pin: the lists of Theorem 3 name only audited keys and entries, and entries that the clients rebuild. | 113 |
| [`audit_lists`](Quantum/Witness/Wrappers.lean#L73) |  | Pin: the lists of the audit name only the public keys and paths of the output. | 72 |
