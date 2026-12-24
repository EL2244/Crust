# Theorems of this folder

Design or topic: The crate ascon-ring-vrf.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`verifies`](Main.lean#L5) | [`Verifies`](Statement.lean#L81) | On every string the parser and the verifier return the model's verdict, and the error names the reason. | 6152 |
| [`parses`](Main.lean#L6) | [`Parses`](Statement.lean#L89) | Keys are read bit by bit and written back, the parser accepts just the strings that the model decodes, and each proof has one encoding. | 1914 |
| [`loads`](Main.lean#L7) | [`Loads`](Statement.lean#L99) | A list of 1,024 keys is loaded, and any other list is refused. | 670 |
| [`evaluates`](Main.lean#L8) | [`Evaluates`](Statement.lean#L103) | Public keys and outputs are the model's. | 1008 |
| [`proves`](Main.lean#L9) | [`Proves`](Statement.lean#L107) | The prover returns the model's proof for the last place that holds its key, fails only where the model does, and its proof is the one that its bytes parse to. | 7576 |
| [`accepts`](Main.lean#L10) | [`Accepts`](Statement/Games.lean#L92) | At all tables a proof that the prover returns is accepted, with the output of its key. | 7638 |
| [`plays`](Main.lean#L11) | [`Plays`](Statement/Games.lean#L89) | At all tables a classical attacker on the crate is an attacker on the model, and the games of secrecy keep their values. | 8877 |
| [`anyKey`](Main.lean#L12) | [`AnyKey`](Statement/Games.lean#L147) | With random tables at the crate's hash calls, in one suite, wrong outputs, surplus outputs and chosen targets meet the model's classical bounds under any key, each call counted twice. | 8897 |
| [`unbiased`](Main.lean#L13) | [`Unbiased`](Statement/Games.lean#L173) | An owner of keys does no better before the crate's verifier than the named player of the trial game, up to the model's terms at twice the calls. | 8884 |
| [`honest`](Main.lean#L14) | [`Honest`](Statement/Games.lean#L179) | Honest members' proofs fail, are forged or are framed within the model's classical bounds, with no corruption, each call counted twice and 90,768 more for each proof. | 9010 |
| [`secrecy`](Main.lean#L15) | [`Secret`](Statement/Games.lean#L195) | Secrecy with anonymity, left-or-right anonymity and pseudorandomness meet the model's classical bounds, with no corruption and the same counts. | 9049 |
| [`own`](Main.lean#L16) | [`Own`](Statement/Own.lean#L11) | With its own hashes the crate carries the games at their tables in each suite; in the suite Shake one rule cuts all answers from the bits of any function, and at SHAKE128 the crate is a member of a family of the games. | 12464 |
| [`figures`](Main.lean#L17) | [`Figures`](Statement/Games.lean#L209) | The terms of these bounds lie below the figures of the page, and below 2^-11 for 2^100 calls and 2^94 proofs. | 438 |
| [`constants`](Proof/Constants.lean#L5) | [`Constants`](Statement/Constants.lean#L6) | A ring has 1,024 keys, secret keys, public keys, proofs and coins have 20, 40, 4,428 and 60 bytes, and a clone of a public key is the key. | 49 |
| [`computes_met`](Witness.lean#L87) |  | In each suite all tables are computed by some calls. | 621 |
| [`loaded_met`](Witness.lean#L130) |  | Every ring is loaded by some value. | 621 |
| [`honest_run`](Witness/Runs.lean#L35) |  | In each suite some calls let a member prove, and the proof is accepted. | 7628 |
| [`check_matters`](Witness/Runs.lean#L57) |  | Control: a verifier that only parses accepts a string that the model refuses. | 1666 |
| [`family_met`](Witness/Games.lean#L10) |  | Outputs can be cut into the model's answers, and some calls compute all tables. | 1412 |
| [`below_pins`](Witness/Games.lean#L13) |  | A bound in the sense of the games bounds the mean, and a sure event has no bound below one. | 1256 |
| [`lax_loses`](Witness/Games.lean#L22) |  | Control: a verifier that accepts all strings loses the game on counts. | 1622 |
| [`mute_loses`](Witness/Games.lean#L38) |  | Control: a prover that hands out the empty string leaves a gap. | 8724 |
| [`verify_pins`](Witness/PinsCode.lean#L22) |  | For all outside calls, the verifier of the games gives the output that the crate returns, and nothing on an error, a panic or a refused ring. | 8494 |
| [`prove_pins`](Witness/PinsCode.lean#L34) |  | For all outside calls, the prover of the games gives the bytes that the crate returns on uniform coins, and the empty string on an error. | 8494 |
| [`key_pins`](Witness/PinsCode.lean#L46) |  | For all outside calls, secret keys are uniform, and public keys and outputs are the bytes that the crate returns. | 8491 |
| [`budget_pins`](Witness/Pins.lean#L26) |  | Each count bounds the calls, claims or requests of its own kind, and no others. | 1405 |
| [`reaches_model`](Witness/Pins.lean#L59) |  | With the model's verdict in place of the crate's, the mean of the owner's game is the value of the model's game, for all goals. | 1520 |
| [`reaches_pins`](Witness/Pins.lean#L100) |  | The goal of the owner's game reads the owner's events, the keys and value of a claim that parses, and the output that the code accepts. | 1452 |
| [`sub_pins`](Witness/Pins.lean#L118) |  | A claim parses just when its ring has 1,024 keys and its string decodes, and some string does. | 1389 |
| [`lax_reaches`](Witness/Pins.lean#L134) |  | Control: before a verifier that accepts all strings an owner has an output for sure, and none before one that refuses all. | 1450 |
| [`truth_pins`](Witness/PinsLax.lean#L49) |  | A string has a true output just when it is the public key of some key, and the output is that key's. | 1433 |
| [`lax_pins`](Witness/PinsLax.lean#L15) |  | Control: exact values of wrong outputs, chosen targets and forgery for a verifier that accepts all strings. | 1495 |
| [`echo_frames`](Witness/PinsLax.lean#L55) |  | Control: a verifier that reads the output from the string frames a member for sure. | 8715 |
| [`deaf_forges`](Witness/PinsLax.lean#L76) |  | Control: the crate with a verifier that ignores the message accepts a forgery, up to the chance of a gap. | 8728 |
| [`constant_loses`](Witness/PinsSecret.lean#L12) |  | Control: a constant output loses pseudorandomness. | 1498 |
| [`signing_loses`](Witness/PinsSecret.lean#L69) |  | Control: the crate with a prover that adds its key loses anonymity, and is told from the ideal game. | 8798 |
| [`ring_reads`](Witness/PinsGames.lean#L9) |  | The scheme of the games runs the four parts of the code. | 31 |
| [`carries_reads`](Witness/PinsGames.lean#L13) |  | Each game that is carried to the model is the game of the code. | 255 |
| [`uniform_reads`](Witness/PinsGames.lean#L21) |  | The mean over tables is the chance on random oracles with uniform answers. | 1274 |
| [`turned_reads`](Witness/PinsGames.lean#L25) |  | An attacker on the crate's calls keeps its chance when it is run on the model's oracles. | 1327 |
| [`routes`](Main.lean#L18) | [`Routes`](Statement/Aes.lean#L53) | At all tables of the crate's calls an attacker on the crate is one on the model that makes the same calls, and the relay adds no call. | 8898 |
| [`carries`](Main.lean#L19) | [`AesCarries`](Statement/Aes.lean#L79) | Random oracles with ideal ciphers, and random oracles alone, are means over tables, and in the mean no attacker does better on the crate than on the model of its suite. | 8910 |
| [`aesOwn`](Main.lean#L20) | [`AesOwn`](Statement/Aes.lean#L93) | AES-128 and AES-256 are permutations, one rule cuts the hash answers of the suite Aes from the bits of any function, and at SHAKE128 and AES the crate is a member of a family. | 5100 |
| [`transfers`](Main.lean#L21) | [`Transfers`](Statement/AesBounds.lean#L66) | The model's bounds against quantum queries, under any key, with honest members and on gaps, pass to the crate with the same counts. | 9257 |
| [`aesCorrect`](Main.lean#L22) | [`AesCorrect`](Statement/AesBounds.lean#L81) | In the suite Aes, with ideal ciphers, an honest proof fails with chance at most 2^-744 after any queries. | 8794 |
| [`shakeAnyKey`](Main.lean#L23) | [`ShakeAnyKey`](Statement/AesBounds.lean#L90) | In the suite Shake wrong outputs, surplus outputs and bias under any key meet the model's bounds against quantum queries. | 8887 |
| [`aesAnyKey`](Main.lean#L26) | [`AesAnyKey`](Statement/AesBounds.lean#L77) | In the suite Aes wrong outputs, surplus outputs and bias under any key meet the model's bounds against quantum and classical queries to hashes and ideal ciphers. | 8952 |
| [`aesHonest`](Main.lean#L27) | [`AesHonest`](Statement/AesBounds.lean#L83) | In the suite Aes secrecy, anonymity, pseudorandomness, forgery and framing meet the model's bounds against quantum queries to hashes and ideal ciphers. | 9338 |
| [`shakeHonest`](Main.lean#L25) | [`ShakeHonest`](Statement/AesBounds.lean#L92) | In the suite Shake secrecy, anonymity, pseudorandomness, forgery, framing and gaps meet the model's bounds against quantum queries. | 9266 |
| [`figured`](Main.lean#L28) | [`AesFigured`](Statement/AesFigures.lean#L15) | In both suites the terms for false statements are at most 2^-25 at the work 2^100 and 2^64 claims or requests, and hiding costs at most 2^-6 at the work 2^80 with 2^32 requests and 2^-20 at 2^64 with 2^20. | 9451 |
| [`drawn_met`](Witness/Aes.lean#L9) |  | Some calls compute the tables of each draw of hashes and ciphers. | 1474 |
| [`ciphers_pinned`](Witness/Aes.lean#L13) |  | Both ciphers answer in both directions by one permutation for each key. | 1328 |
| [`capped_pins`](Witness/Aes.lean#L20) | [`Capped`](Statement/Aes.lean#L19) | A bound in the sense of these games bounds the mean, and a sure event has no bound below one. | 3 |
| [`crate_reads`](Witness/Aes.lean#L26) |  | The games run the crate's code, and the owner's game judges what that code accepts. | 8553 |
| [`lax_unowned`](Witness/Aes.lean#L34) |  | Control: a verifier that accepts all strings meets no bound below one under any key. | 1587 |
| [`lax_forges`](Witness/Aes.lean#L49) |  | Control: it is forged for sure. | 1848 |
| [`mute_incorrect`](Witness/Aes.lean#L58) |  | Control: a prover that hands out a refused string leaves a gap for sure. | 1450 |
| [`suites_read`](Witness/PinsAes.lean#L10) |  | A claim in a suite holds for all families of that suite, and so for one that holds the crate. | 11879 |
| [`meets_reads`](Witness/PinsAes.lean#L19) | [`Meets`](Statement/AesBounds.lean#L37) | The budget beside honest members counts quantum queries, classical calls and requests, each by its own number. | 1280 |
| [`steered_reads`](Witness/PinsAes.lean#L22) |  | The owner's goal reads the messages, the coins and the outputs that the code accepts. | 1385 |
| [`owned_reads`](Witness/PinsAes.lean#L27) |  | Each clause under any key is played with the code, with the budget of each named program. | 1585 |
| [`kept_reads`](Witness/PinsAes.lean#L46) |  | Each clause beside honest members is played with the code, with its terms written out. | 1846 |
| [`correct_reads`](Witness/PinsAes.lean#L72) | [`Correct`](Statement/AesBounds.lean#L62) | Correctness is for all numbers of members and all attackers whose last list has 1,024 keys. | 1450 |
| [`means_reads`](Witness/PinsAes.lean#L77) | [`Averages`](Statement/Aes.lean#L17) | Each game that is carried in the mean is the code's at its tables against the model's on the oracles. | 214 |
| [`carries_read`](Witness/PinsAes.lean#L93) | [`AesCarries`](Statement/Aes.lean#L79) | The claims that carry the games name their suite, tables and code. | 9080 |
| [`transfers_met`](Witness/PinsAes.lean#L102) | [`Correct`](Statement/AesBounds.lean#L62) | The premises of the transfer hold in the suite Aes. | 9379 |
| [`headlines_read`](Witness/PinsAes.lean#L107) | [`AesAnyKey`](Statement/AesBounds.lean#L77) | The five bounds against quantum queries have the terms that are written out here. | 9497 |
| [`hiding_ends`](Witness/PinsAes.lean#L122) |  | With 16 bytes of salt one term of hiding is at least 1 from 2^64 requests on, and once the work times the requests reaches 2^126. | 2 |
| [`sides_end`](Witness/PinsAes.lean#L131) |  | Twice that term, as left-or-right anonymity and pseudorandomness pay it, is at least 1 from 2^63.5 requests on, and once the work times the requests reaches 2^124. | 2 |
| [`hiding_holds`](Witness/PinsAes.lean#L140) |  | That term is part of the price of hiding in the suite Aes. | 729 |
| [`figured_reads`](Witness/PinsAes.lean#L154) | [`Small`](Statement/AesFigures.lean#L10) | The figures are read back, and quantum and classical budgets meet their conditions. | 9451 |
