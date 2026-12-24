# Theorems of this folder

Design or topic: Pins on the frame, its games and its budgets.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`verify`](Main.lean#L19) | [`Verify`](Statement.lean#L19) | On each table the verifier accepts a value exactly when the proof passes for the statement that the tables give, the output is the outer hash, and the owner gives the function's value and the prover's proof. | 122 |
| [`truth`](Main.lean#L32) | [`Truth`](Statement.lean#L26) | The true value is that of each key that opens the public key, if these keys are one function, and there is none if no key opens it. | 83 |
| [`opens`](Main.lean#L40) | [`Opens`](Statement.lean#L31) | A request for a proof opens its own input for its own user, and all other entries stay fresh. | 162 |
| [`early`](Main.lean#L53) | [`Early`](Statement.lean#L38) | An early guess counts exactly if it names the input and the value that a later first request shows. | 64 |
| [`lists`](Main.lean#L71) | [`Lists`](Statement.lean#L42) | A fixed list wins with the chance that it holds the offset, and one test tells the games apart with the chance that it names the offset. | 207 |
| [`alone_holds`](Main.lean#L96) | [`Alone`](Statement.lean#L52) | The listing game and the chance of a flawed key for a crowd of one are those for one owner. | 143 |
| [`owners`](Main.lean#L79) | [`Owners`](Statement.lean#L55) | A listed offset, a test or an early guess counts for the owner that it names alone. | 230 |
| [`twins`](Main.lean#L92) | [`Twins`](Statement.lean#L62) | Two owners with one public key are flawed for certain. | 49 |
| [`spent`](Main.lean#L138) | [`Spent`](Statement.lean#L69) | A tester's budget counts a call of the proof's oracles and a request, and no other call. | 86 |
| [`marks`](Main.lean#L141) | [`Marks`](Statement.lean#L72) | The budget in the games on a permutation counts its calls, tests, hashes to points and requests. | 281 |
| [`classical`](Main.lean#L149) | [`Classical`](Statement.lean#L80) | The classical budget of a mode is the budget with no quantum query. | 131 |
| [`openings`](Witness/Met.lean#L25) | [`Openings`](Witness/Met.lean#L21) | In frames on bits with hashed data a public key has one opening that gives the stated value, or none, or two with different values. | 63 |
| [`keyed_met`](Witness/Met.lean#L35) |  | A function under a one-bit key has two inputs, two public keys and two values, and its key generation gives one public key. | 17 |
| [`blind`](Witness/BlindSecond.lean#L38) | [`Blind`](Witness/BlindSecond.lean#L23) | The code of the reductions and simulators is the same for each maker and test of keys, function, relation, prover and verifier, so it does not search the keys. | 566 |
| [`words`](Witness/BlindSecond.lean#L79) | [`Words`](Witness/BlindSecond.lean#L67) | The lister lists the guesses in its log of queries and passes guesses at values on, and the teller ends with the attacker's word. | 305 |
