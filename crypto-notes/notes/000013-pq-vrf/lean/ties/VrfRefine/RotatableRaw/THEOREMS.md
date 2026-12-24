# Theorems of this folder

Design or topic: The crate rotatable-vrf with oracles on strings.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`on_strings`](Main.lean#L8) | [`Turns`](Statement.lean#L27) | The attacker gets the answers of the oracles on strings, a call costs one call, and a judge that reads the table has the model's chance at the named reduction. | 218 |
| [`code_knows`](Main.lean#L9) | [`OnStrings`](Statement.lean#L35) | With random oracles on strings for SHAKE128 and SHAKE256, an extractor that watches the attacker's run finds keys that bear out each proof that the code accepts, up to the error of Theorem 1. | 10125 |
| [`code_unique`](Main.lean#L10) | [`OnStrings`](Statement.lean#L35) | The code forks under any key with at most that error and the chance of the named reduction to binding. | 12440 |
| [`code_apart`](Main.lean#L11) | [`OnStrings`](Statement.lean#L35) | Under one key two names share a label with at most that bound and the chance that they share a hash. | 12441 |
| [`code_moves`](Main.lean#L12) | [`OnStrings`](Statement.lean#L35) | No audited row holds one of a name's two labels without the other, up to the same bound. | 12443 |
| [`code_hides`](Main.lean#L13) | [`OnStrings`](Statement.lean#L35) | A client that calls the oracles and the crate's provers could have had the proofs from a simulator, up to the bounds of the tie at the named reduction, among them the chance that a query holds the keys. | 14576 |
| [`stalls_seldom`](Main.lean#L14) | [`Seldom`](Statement.lean#L31) | Few oracles on strings give a table at which all counters fail. | 305 |
| [`premises_met`](Witness.lean#L13) | [`Met`](Witness.lean#L11) | Some outside calls meet the premise at every oracle, and at the first bytes of SHAKE they are the crate's own. | 2258 |
| [`onto`](Witness.lean#L25) | [`Onto`](Witness.lean#L23) | Every table comes from some oracle, and a call at the text of a point calls that point. | 102 |
| [`content`](Witness.lean#L41) | [`Content`](Witness.lean#L36) | A sure event is not below 1, the oracle of zeros stalls, and the error is below 2^-62 at 2^64 calls and 2^20 proofs of 2^16 names. | 309 |
| [`limits_met`](Witness.lean#L48) | [`Within`](Statement.lean#L38) | An attacker that calls the oracle and lists a proof keeps the limits. | 39 |
| [`serving_pin`](Witness.lean#L109) |  | For all outside calls, the server replies with the crate's proof at uniform coins. | 12884 |
| [`loose_loses`](Witness.lean#L64) | [`Loses`](Witness.lean#L55) | Control: a verifier that accepts every proof breaks the bound on forks. | 1692 |
| [`short_fails`](Witness.lean#L97) | [`Mean`](../Raw/Statement/Cells.lean#L53) | Control: with fewer bytes than the table needs, the table is not uniform. | 119 |
| [`onStrings_reads`](Witness/Pins.lean#L9) |  | Pin: each claim is played in a family that holds the crate at SHAKE. | 2254 |
| [`hidden_reads`](Witness/Pins.lean#L13) |  | Pin: the claim on hiding covers a client that calls the oracle and orders a proof. | 14528 |
