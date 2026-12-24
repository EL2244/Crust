# Theorems of this folder

Design or topic: The Ascon VRF under any key, and on bytes.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`unique`](Main.lean#L8) | [`Unique`](../Statement/Secrecy.lean#L142) | In each frame a wrong value is a false statement with an accepted proof, or its key has two openings. | 145 |
| [`crate`](Main.lean#L9) | [`CrateAnyKey`](../Statement/AsconAnyKey.lean#L51) | The VRF of the crate is unique and unbiasable under any key, for classical and quantum queries to the hashes and both ciphers. | 1245 |
| [`figures`](Main.lean#L10) | [`CrateFigures`](../Statement/AsconAnyKey.lean#L55) | Its bound is 1.01 N/2^128 up to 2^110 classical calls and up to the quantum work 2^100. | 48 |
| [`hashed`](Main.lean#L11) | [`HashedAnyKey`](../Statement/AsconAnyKey.lean#L77) | The same with hashed trees, for a salt on the claim or on the whole statement, and for a running transcript. | 1114 |
| [`correct`](Main.lean#L12) | [`CrateCorrect`](../Statement/AsconAnyKey.lean#L58) | An honest proof is never wrong, and is missing only if all counters of a digest fail. | 1336 |
| [`written`](Main.lean#L13) | [`Written`](../Statement/Strings.lean#L60) | A scheme written on strings keeps uniqueness, unbiasability, correctness and the advantage of each tester. | 392 |
| [`onBytes`](Main.lean#L14) | [`OnBytes`](../Statement/Strings.lean#L114) | The crate on bytes is such a writing, so it is unique, unbiasable and correct. | 1526 |
| [`allSets`](Main.lean#L15) | [`AllSets`](../Statement/Strings.lean#L143) | One true output serves the three parameter sets, so proofs of different sets do not fork. | 1365 |
| [`secretOnBytes`](Main.lean#L16) | [`Secret`](../Statement/Strings.lean#L119) | The crate on bytes is pseudorandom if the listing game on Ascon's permutation is hard. | 1569 |
| [`forks_small`](Witness/Instances.lean#L23) |  | After 2^64 classical calls, or 2^32 quantum queries in sequence, a fork on bytes has chance below 2^-61. | 1281 |
| [`honest`](Witness/Instances.lean#L37) |  | An honest proof on bytes is missing or refused with chance at most 2^-1044. | 1285 |
| [`shared_points`](Witness/Instances.lean#L41) |  | Inputs with one string share their outputs, and a statement shares its salt with its name. | 452 |
| [`digests`](Witness/Instances.lean#L47) |  | The premises for hashed trees hold at 9 trees and 112 bits. | 361 |
| [`running`](Witness/Instances.lean#L62) |  | They also hold for a running transcript on one input. | 388 |
| [`needs_binding`](Witness/Instances.lean#L89) | [`Forces`](../Statement/Frame.lean#L107) | If two keys open a public key, a sound proof admits two values. | 141 |
| [`needs_forcing`](Witness/Instances.lean#L94) |  | If the constraints do not force the key, a sound proof admits two values under a binding key. | 144 |
| [`efforts`](Witness/Efforts.lean#L12) | [`Efforts`](Witness/Efforts.lean#L9) | An effort admits one quantum query in one layer and counts it, and counts classical calls. | 118 |
| [`crateHalf`](Witness/Half.lean#L13) | [`CrateHalf`](Witness/Half.lean#L7) | The quantum bound on uniqueness for the crate is below 1/10 up to the work 2^120 and above 1/2 from the work 2^121. | 48 |
| [`ownersMeet`](Witness/Met.lean#L55) | [`OwnersMeet`](Witness/Met.lean#L49) | Owners with one quantum query on the outer hash fit an effort in the four games, for the crate, the crate on bytes, all sets and hashed trees at 9 trees and 112 bits, on inputs of 32 bytes. | 1458 |
| [`shares`](Witness/Met.lean#L90) | [`Shares`](Witness/Met.lean#L88) | A single output, and an input of 32 bytes in a uniform draw, have the share 2^-256. | 19 |
| [`writtenMeets`](Witness/Met.lean#L103) | [`WrittenMeets`](Witness/Met.lean#L97) | The crate on bytes, on inputs of 32 bytes, meets the premises on writings at each of the three sets. | 1504 |
| [`users`](Witness/Met.lean#L83) | [`Users`](Witness/Met.lean#L79) | Players with one request exist for the crate, the crate on bytes and hashed trees, and on bytes a tester with one call, one request and a challenge. | 1393 |
| [`moreMeet`](Witness/Met.lean#L67) | [`MoreMeet`](Witness/Met.lean#L62) | Such owners exist for a running transcript, and the frame of the crate meets the premises of uniqueness at the three sets. | 1385 |
| [`treesMeet`](Witness/Met.lean#L39) | [`TreesMeet`](Witness/Met.lean#L36) | The premises for hashed trees hold at 9 trees and 112 bits on inputs of 32 bytes, with digests of 256 bits and with whole transcripts as digests. | 395 |
| [`oneSet`](Witness/ReadSecond.lean#L35) | [`OneSet`](Witness/ReadSecond.lean#L27) | After 2^64 classical calls or 2^32 quantum queries in sequence, a wrong output or a hit on a set of mass 2^-128 has chance at most 2^-61, steering gains at most 2^-30, and an honest proof is never wrong. | 1439 |
| [`threeSets`](Witness/ReadSecond.lean#L52) | [`ThreeSets`](Witness/ReadSecond.lean#L47) | With the same effort, a wrong output or a fork across the three sets has chance at most 2^-59. | 1350 |
| [`secretAt`](Witness/ReadSecond.lean#L64) | [`SecretAt`](Witness/ReadSecond.lean#L58) | After 2^64 calls and requests on bytes the error beside the listing game is 2^-42. | 1557 |
| [`hashedAt`](Witness/HashedSecond.lean#L29) | [`HashedAt`](Witness/HashedSecond.lean#L13) | With hashed trees at 9 trees and 112 bits, after 2^64 classical calls or 2^32 quantum queries, a fork has chance at most 2^-61 in each form, and with digests a proof is missing with chance at most 2^-1044. | 1274 |
| [`hashedWritten`](Witness/ClaimsThird.lean#L36) | [`HashedWritten`](Witness/ClaimsThird.lean#L26) | Pin: with hashed trees at each listed set, the four games and their bounds are written out for classical and quantum owners, for both salts and for a running transcript. | 1099 |
