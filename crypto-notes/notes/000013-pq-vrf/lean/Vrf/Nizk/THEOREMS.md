# Theorems of this folder

Design or topic: Games of zero-knowledge proof systems.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`rom_laws`](Main.lean#L13) | [`Rom`](Statement/Laws.lean#L10) | The random oracles of a proof system may be run by the program itself, and beside other random oracles they form one family of random oracles. | 61 |
| [`games`](Main.lean#L15) | [`Games`](Statement/Laws.lean#L60) | For every proof system: a program without simulated proofs meets the real oracles and verifier in the simulated world, soundness is at most extraction, zero knowledge is at most the larger of two slacks plus the chance of a right guess, extraction enters a game hop at the price of simExt, the hosts keep the stated counts of calls, and they forward queries. | 268 |
| [`moves`](Main.lean#L28) | [`Moves`](Statement/Laws.lean#L68) | A system pulled back along a map of statements and witnesses, or placed in a larger family of random oracles, keeps its counts and its five bounds. | 233 |
| [`sums`](Main.lean#L33) | [`Sums`](Statement/Laws.lean#L74) | Finitely many systems side by side on oracles of their own are complete, hiding, sound and simulation sound with the sum of the bounds, and extract with that sum against adversaries that do not read the guesses. | 218 |
| [`adds`](Main.lean#L37) | [`Adds`](Statement/Parts.lean#L78) | Side by side the errors of soundness, simulation soundness, extraction and zero knowledge add, each at a named adversary against its part, which keeps the counts and runs the other parts itself. | 277 |
| [`linear`](Main.lean#L38) | [`Linear`](Witness/Spec.lean#L45) | Witness: the hashed three-move proof for a linear map over a finite field F is lawful, complete, hides with n (q + n) times the largest mass of a commitment, and extracts with (q + m)/&#124;F&#124; by solving the linear system, without reading the queries. | 197 |
| [`figures`](Main.lean#L39) | [`Figures`](Witness/Spec.lean#L55) | Witness: over a field of 2^128 elements these bounds hold for a relation with false statements and many witnesses, and are below 2^-20 at 2^60 queries and 2^40 proofs. | 213 |
| [`malleable`](Main.lean#L40) | [`Malleable`](Witness/Spec.lean#L62) | Control: a sound system whose hash reads half of the statement loses simulation soundness and extraction with one simulated proof, unless statements with one label count as the same. | 175 |
| [`tag`](Main.lean#L41) | [`Tag`](Witness/Spec.lean#L82) | Witness and control: a proof that is a hash of the witness hides up to a right guess, and loses without the guess or without the rule of one witness. | 194 |
| [`broken`](Main.lean#L42) | [`Broken`](Witness/Spec.lean#L88) | Control: a verifier that accepts all or refuses all, a prover that gives up or sends the witness, and an extractor that gives up or returns no witness each lose their game. | 183 |
| [`pins`](Main.lean#L43) | [`Pins`](Witness/PinSpec.lean#L42) | Pins: which requests are served, which checks count, which calls the budgets count, and which state the simulator and the guesses read. | 205 |
| [`lists`](Main.lean#L44) | [`Lists`](Witness/PinSpec.lean#L59) | Pins: which queries the extractor reads and which count as guesses. | 169 |
| [`hops`](Main.lean#L45) | [`Hops`](Witness/Built.lean#L46) | Pins: which answers to checks are good, what the hosts of the game hops note and refuse, which calls the marks count, and what the verifier costs on a list. | 141 |
| [`built`](Main.lean#L46) | [`Built`](Witness/Built.lean#L59) | Pins: systems that are pulled back, placed among more oracles or set side by side run the code of their parts and keep their rules, and one part that allows one witness only imposes the rule on all. | 124 |
| [`digested`](Main.lean#L47) | [`Digested`](Witness/Digested.lean#L19) | Pins: a system with hashes in two steps runs the code of the first system and keeps its rules, and its extractor counts an outer query only after the inner queries that give its digests. | 115 |
| [`search`](Main.lean#L48) | [`Search`](Witness/Built.lean#L61) | Control: with an extractor that searches for a witness, extraction equals simulation soundness, so it says more only at a named extractor. | 107 |
| [`unlawful`](Main.lean#L49) | [`Unlawful`](Witness/PinSpec.lean#L79) | Pins: each clause of Lawful can fail. | 86 |
| [`inhabits`](Main.lean#L50) | [`Inhabits`](Witness/PinSpec.lean#L84) | Each type that the claims quantify over has a value. | 59 |
| [`gives`](Witness/Pins2.lean#L10) | [`Gives`](Witness/Pins2.lean#L8) | Pins: the laws hold the game hop. | 271 |
| [`pointsMet`](Witness/Met.lean#L18) |  | Witness: a hash in two steps with digests of 256 bits has inner, outer and unmarked points, and each has an answer. | 25 |
| [`sumsMet`](Witness/Met.lean#L38) |  | Witness: the premises on systems side by side hold together at two copies of the proof for a linear map over a field of 2^128 elements, for players that query, simulate, check and ask for proofs. | 226 |
| [`movesMet`](Witness/Met.lean#L56) |  | Witness: the premises on moving a system hold at that proof, which has no secret part, along a map that drops part of the witness and into a family of two hashes. | 81 |
| [`gamesMet`](Witness/Met.lean#L61) | [`Lawful`](Statement.lean#L131) | Witness: the premises of the laws on one system hold at these two copies side by side, for the same players, on random oracles. | 141 |
| [`codesMet`](Witness/Met.lean#L69) |  | Witness: on these oracles, one-to-one codes of the answers agree in the real, asking and simulated worlds. | 17 |
