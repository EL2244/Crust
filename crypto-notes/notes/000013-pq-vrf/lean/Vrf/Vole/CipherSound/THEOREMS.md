# Theorems of this folder

Design or topic: Soundness of the proof with AES trees.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`theoremB`](Main.lean#L41) | [`SoundClassical`](../Statement/CipherSound.lean#L24) | With AES-128 and AES-256 ideal, a false statement is accepted with chance at most 1.03 N/2^128 + 19 N²/2^256 for N classical calls, and at most W/2^139 plus the bound on chains for twelve digests that may share an oracle for quantum work W, beside any side world. | 704 |
| [`theoremBNamed`](Main.lean#L43) | [`SoundNamed`](../Statement/CipherNamed.lean#L33) | The same bounds hold if the hashes cover a name alone, from which further oracles and the proof's own ciphers give the statement. | 551 |
| [`theoremBSplit`](Main.lean#L45) | [`SoundSplit`](../Statement/CipherNamed.lean#L54) | They also hold if the salt covers less than the name and the first message shows the rest. | 555 |
| [`crate_sound`](Witness/Crate.lean#L13) |  | The crate's three sets meet all premises of the bounds with numbers. | 549 |
| [`crate_false`](Witness/Crate.lean#L33) |  | The recommended set exists and has a false statement. | 368 |
| [`names_exist`](Witness/Crate.lean#L47) |  | A name may forget the whole statement if a further oracle gives it back. | 85 |
| [`below_one`](Witness/Crate.lean#L52) |  | At 2^120 the quantum bound is below 1/8 and the classical one below 2^-7. | 3 |
| [`above_half`](Witness/Crate.lean#L66) |  | At 2^121 the quantum bound is above 1/2. | 3 |
| [`guess_wins`](Witness/Guess.lean#L54) |  | With no proof of work, each proof with a nonzero challenge passes for a false statement with chance one over the number of challenges. | 406 |
| [`no_salt`](Witness/Broken.lean#L123) |  | At nine trees and 112 bits the bound holds, and if the hashes do not cover the statement, 2^34 calls win but for a chance of 2^-1044. | 656 |
| [`cheatsTwo_pin`](Witness/Pins2.lean#L8) |  | Pins: with named hashes at degree 2, the attacker wins exactly by an accepted false statement. | 389 |
| [`crate_system`](Witness/System.lean#L9) |  | At the crate's three sets the bounds with numbers hold for the soundness game of the proof system, beside any side world. | 894 |
| [`set_met`](Witness/Met.lean#L40) | [`Sound`](../Statement/CipherSound.lean#L18) | At nine trees, 112 bits and commitments of 136 bits, one set is sound with B = 122.5, has a true and a false statement, and dooms those with no witness. | 500 |
| [`names_met`](Witness/Met.lean#L51) | [`Ok`](../Statement/CipherNamed.lean#L45) | At that set, names that read a further oracle and a cipher are in order, with or without the split, a simulator exists, and players with one call keep their counts. | 607 |
| [`guess_met`](Witness/Met.lean#L62) |  | With no proof of work, a false statement that is its own name has a proof with a nonzero challenge, at the same sizes. | 283 |
| [`heads_sound`](Witness/HeadsSecond.lean#L10) |  | Pins: Theorem B in all its forms, written out. | 719 |
| [`terms_sound`](Witness/HeadsSecond.lean#L78) |  | Pins: the verifier's calls, the share of a round, and all that is asked of a parameter set. | 138 |
| [`terms_names`](Witness/HeadsSecond.lean#L101) |  | Pins: the verifiers and games where the hashes cover a name. | 409 |
| [`terms_split`](Witness/HeadsSecond.lean#L131) |  | Pins: the same where the salt covers less than the name. | 405 |
