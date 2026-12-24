# Theorems of this folder

Design or topic: The crate of the lattice VRF.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`parsesKeys`](Main.lean#L6) | [`ParsesKeys`](Statement/Calls.lean#L64) | PublicKey::from_bytes accepts just the keys of step 1 of Verify, names the fault otherwise, and keeps the bytes. | 1062 |
| [`parsesProofs`](Main.lean#L7) | [`ParsesProofs`](Statement/Calls.lean#L68) | Proof::from_bytes accepts just the claims of step 2 of Verify, names the fault otherwise, and keeps the bytes. | 444 |
| [`verifies`](Main.lean#L8) | [`Verifies`](Statement/Calls.lean#L73) | On all byte strings and for every table of the hash, the verifier returns the model's verdict and output. | 4581 |
| [`refuses`](Main.lean#L9) | [`Refuses`](Statement/Calls.lean#L96) | verify names the step that refused. | 4473 |
| [`generates`](Main.lean#L10) | [`Generates`](Statement/Calls.lean#L76) | from_seed gives the model's public key, and the key that it holds verifies as its bytes do. | 5256 |
| [`evaluates`](Main.lean#L11) | [`Evaluates`](Statement/Calls.lean#L80) | evaluate returns the model's output. | 3120 |
| [`proves`](Main.lean#L12) | [`Proves`](Statement/Calls.lean#L87) | prove returns the model's proof and drops the model's attempts, under a rule for the walk that meets the precision of SPEC.md. | 6817 |
| [`handsOver`](Main.lean#L13) | [`HandsOver`](Statement/Calls.lean#L92) | The proof that prove returns is the value that its bytes parse to, and its only error is ProvingFailed. | 6461 |
| [`correct`](Main.lean#L14) | [`CodeCorrect`](Statement/Calls.lean#L89) | At every table, a proof that the code returns verifies, with the output of evaluate. | 7091 |
| [`plain`](Main.lean#L15) | [`Plain`](Statement/Calls.lean#L100) | The public constants, comparison of public keys, and comparison and copying of errors, proofs and outputs. | 192 |
| [`joins`](Main.lean#L16) | [`Joins`](Statement/Shake.lean#L24) | The hash module computes SHAKE128 on the strings of SPEC.md. | 1665 |
| [`separates`](Main.lean#L17) | [`Separates`](Statement/Shake.lean#L27) | Distinct uses reach the hash as distinct strings. | 59 |
| [`reached`](Main.lean#L18) | [`Reached`](Statement/Games.lean#L86) | The games reach only keys made from their seeds. | 7493 |
| [`returns`](Main.lean#L19) | [`Returns`](Statement/Games.lean#L88) | On 64-bit words, each call in the games returns, if key and proof fit in memory. | 7104 |
| [`carries`](Main.lean#L20) | [`Carries`](Statement/Games.lean#L94) | On 64-bit words, the games of Vrf.Core played with the code have the model's values on a random oracle. | 7822 |
| [`unique`](Main.lean#L21) | [`CodeUnique`](Statement/Games.lean#L96) | On 64-bit words, Theorem 1 holds for the code: a wrong output or a fork has a chance of at most W/2^128, for classical and quantum queries. | 7689 |
| [`Main.honest`](Main.lean#L22) | [`CodeHonest`](Statement/Games.lean#L100) | On 64-bit words, uniqueness under honest keys holds for the code. | 7748 |
| [`unbiased`](Main.lean#L23) | [`CodeUnbiased`](Statement/Games.lean#L112) | On 64-bit words, the bounds on bias of Theorem 2 hold for the code. | 7692 |
| [`complete`](Main.lean#L24) | [`CodeComplete`](Statement/Games.lean#L119) | On 64-bit words, the bounds on gaps of Theorem 3 hold for the code: a chance of at most 2^-132, or W/2^132. | 7760 |
| [`secret`](Main.lean#L25) | [`CodeSecret`](Statement/Games.lean#L127) | On 64-bit words, Theorems 4 and 5 hold for the code, with their module-LWE terms and the leak that SPEC.md allows; nothing is proved of its timing. | 8201 |
| [`anySeed`](Main.lean#L26) | [`CodeAnySeed`](Statement/Games.lean#L108) | On 64-bit words, uniqueness under honest keys holds for the code if the attacker chooses the seed. | 5210 |
| [`many`](Main.lean#L27) | [`CodeMany`](Statement/Games.lean#L138) | On 64-bit words, pseudorandomness and Theorem 5 hold for the code under n keys, with a sum of n bounds. | 8160 |
| [`met`](Witness.lean#L33) | [`Computes`](Statement/Hash.lean#L29) | Each table is computed by some outside calls, with a cache that meets its law. | 895 |
| [`premises`](Witness.lean#L35) |  | The premises of Played on rules and calls hold together. | 6815 |
| [`mean_one`](Witness.lean#L53) |  | The mean over tables of the constant 1 is 1. | 30 |
| [`own_same`](Witness.lean#L55) | [`SameVerdicts`](Statement/Games.lean#L47) | A scheme's own code has the scheme's values in all games. | 297 |
| [`other_differs`](Witness.lean#L58) |  | Control: code that accepts every proof, and code that gives no proof, have other values. | 725 |
| [`wide_iff`](Witness/Pins.lean#L9) | [`Wide`](Statement/Games.lean#L62) | Wide holds just on machines with 64-bit words. | 2 |
| [`games_read`](Witness/Pins.lean#L13) |  | With one code at all tables, each game has the value that Vrf.Core gives to the scheme of that code. | 283 |
| [`claims_read`](Witness/Pins.lean#L28) |  | A claim in the form Judged or Played holds of the crate's code. | 7595 |
| [`keygen_reads`](Witness/Pins.lean#L40) |  | For all outside calls, the public key of the games is the one that the crate gives for a uniform seed. | 7481 |
| [`eval_reads`](Witness/Pins.lean#L47) |  | For all outside calls, the output of the games is the crate's. | 7483 |
| [`prove_reads`](Witness/Pins.lean#L53) |  | For all outside calls, the proof of the games is the crate's. | 7483 |
| [`verify_reads`](Witness/Pins.lean#L60) |  | For all outside calls, the verdict of the games is the crate's. | 7483 |
| [`lied_iff`](Witness/Pins.lean#L65) | [`lied`](Statement/Games.lean#L104) | The game on chosen seeds is won just if the crate accepts another output than it evaluates. | 5010 |
| [`blank_runs`](Witness.lean#L75) | [`Blank`](Witness.lean#L71) | The verifier accepts the blank proof at the table of zeros and refuses it at the table of 255s. | 4352 |
| [`refusals`](Witness.lean#L82) |  | The premises of Refuses hold together, and both errors occur. | 4313 |
| [`Witness.honest`](Witness.lean#L94) |  | For each input and rnd, at some table and seed the prover returns a proof, which verifies with the output of Evaluate. | 7086 |
| [`lax_is`](Witness.lean#L146) | [`VerifiesBy`](Witness.lean#L143) | With both of its tests, the form of the altered verifiers is the claim Verifies. | 4612 |
| [`must_accept`](Witness.lean#L186) | [`VerifiesBy`](Witness.lean#L143) | Control: a verifier that refuses all proofs fails the claim. | 1611 |
| [`must_test`](Witness.lean#L195) | [`VerifiesBy`](Witness.lean#L143) | Control: a verifier that does not test the challenge fails the claim. | 4573 |
| [`must_exhaust`](Witness.lean#L200) | [`VerifiesBy`](Witness.lean#L143) | Control: a verifier that does not test that the body is used up fails the claim. | 4573 |
| [`must_separate`](Witness.lean#L219) |  | Control: hash modules that drop a tag or the length of the input do not compute some table. | 76 |
| [`length_separates`](Witness.lean#L226) |  | Control: without the length, two inputs reach the hash as one string. | 26 |
| [`must_index`](Witness.lean#L230) | [`Cached`](Statement/Hash.lean#L31) | Control: a cache that returns the next matrix fails its law. | 882 |
| [`inhabited`](Witness.lean#L242) |  | Each type that a statement quantifies has a member. | 249 |
