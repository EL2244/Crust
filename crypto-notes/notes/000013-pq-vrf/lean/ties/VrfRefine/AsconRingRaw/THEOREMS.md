# Theorems of this folder

Design or topic: The games of the crate ascon-ring-vrf, with one random oracle for SHAKE128.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`raw_carries`](Main.lean#L5) | [`Carries`](Statement.lean#L91) | In the suite Shake, no attacker on the crate that calls one random oracle on strings does better than a named attacker on the model, whatever its calls. | 9226 |
| [`raw_counts`](Main.lean#L6) | [`Counts`](Statement.lean#L107) | A call on a string costs one call of its kind, and the reductions for any key and for honest members lift to quantum attackers with twice the calls in each query. | 1961 |
| [`raw_anyKey`](Main.lean#L7) | [`AnyKey`](Statement.lean#L117) | Under any key the crate meets the model's bounds on uniqueness and bias against such attackers. | 9236 |
| [`raw_unbiased`](Main.lean#L8) | [`Unbiased`](Statement.lean#L126) | An owner does no better at a goal than the named player of the trial game. | 9235 |
| [`raw_honest`](Main.lean#L9) | [`Honest`](Statement.lean#L133) | With honest members it meets the bounds on gaps, forgery and framing. | 9350 |
| [`raw_secret`](Main.lean#L10) | [`Secret`](Statement.lean#L148) | It meets the bounds on secrecy, anonymity and pseudorandomness, and the named players keep the attacker's counts. | 9382 |
| [`cutter_exists`](Witness.lean#L18) |  | Some way to cut the outputs only moves bits. | 918 |
| [`crate_at_shake`](Witness.lean#L37) | [`Computes`](../AsconRing/Statement.lean#L37) | The crate's module oracle computes the tables of each prefix of SHAKE128 with at least 9,624 bytes. | 4325 |
| [`family_met`](Witness.lean#L42) |  | Every function on strings has outside calls, and at SHAKE128 they may be the crate's own. | 4327 |
| [`truth_pinned`](Witness.lean#L51) |  | Pin: the true output is the output of a key with the given public key. | 1764 |
| [`kinds_pinned`](Witness.lean#L70) |  | Pin: each string of the crate has the kind of its call, and a call of the outer hash counts. | 1411 |
| [`tries_pinned`](Witness.lean#L76) |  | Pin: a call on a string of the outer hash is written down as a try. | 866 |
| [`reaches_pinned`](Witness.lean#L82) |  | Pin: the owner's game judges the outputs that the code accepts. | 1723 |
| [`short_unsound`](Witness.lean#L89) | [`Sound`](../Raw/Statement/Cells.lean#L27) | Control: answers with no byte do not give the model's tables. | 1584 |
| [`accepting_loses`](Witness.lean#L98) |  | Control: code whose verifier accepts all loses at every function on strings. | 1380 |
| [`accepting_reaches`](Witness.lean#L109) |  | Control: an owner with no call reaches a goal before such code, and not before the crate. | 8928 |
| [`always_reads`](Witness/Pins.lean#L12) |  | Pin: each claim is played with the code, in a family that holds the crate at SHAKE128. | 12223 |
| [`code_reads`](Witness/Pins.lean#L16) |  | Pin: for all outside calls, the code's steps are what the translated calls return. | 8491 |
| [`asks_met`](Witness/Pins.lean#L38) | [`Asks`](Statement.lean#L58) | A player with a call of each kind and a request keeps the limits. | 24 |
