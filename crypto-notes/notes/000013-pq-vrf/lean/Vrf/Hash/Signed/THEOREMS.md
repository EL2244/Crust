# Theorems of this folder

Design or topic: The lottery beside clocked signing keys (d-hash, the signed lottery of 514 B).

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`side`](Main.lean#L5) | [`Absorbs`](Statement/Side.lean#L46) | A game beside an honest program with secrets of its own is the game alone against an attacker that runs the program, and that attacker makes a + b r more classical hashes, for a at the program's start and b for each of r requests. | 153 |
| [`lottery`](Main.lean#L6) | [`Priced`](Statement.lean#L29) | The lottery's bounds on forks, bias and secrecy hold beside any such program with its hashes added to the attacker's, and so beside n owners of clocked keys, which at 514 B cost 2^26 hashes for each owner and 2^17 for each request, which the quantum bounds on forks and bias count as quantum calls; up to 2^36 owners the distance on secrecy is 2√(qd)/2^64 + (h + r/2^64)/2^128 + 2^-140. | 855 |
| [`wired`](Witness/Wired.lean#L134) | [`Verified`](Witness/Wired.lean#L8) | The verifier asks for both ticket and signature and accepts honest ones, the signers are the owners of Theorem 7, the joint games reduce to those of Theorem 3 beside an idle program, an owner that publishes its seed loses there, and requests to a program that hashes must be paid for; the page's figures hold at the inputs of the Rust crate and ref.py. | 995 |
| [`corruption`](Main.lean#L7) | [`Raided`](Statement/Raid.lean#L15) | The bounds on secrecy also hold when the attacker may take any owner's lottery seed, its signing state or both. | 772 |
| [`pinned`](Witness/Pinned.lean#L113) | [`Inside`](Witness/Pinned.lean#L7) | Beside each program and for each attacker the games are those of Theorem 3 against the reduction, whose code and price are fixed, and the claims hold as written out at all terms, shapes and notes; classical and quantum attackers exist within the budgets. | 946 |
| [`together`](Witness/MetTogether.lean#L20) |  | At 514 B on byte strings, points are encoded under all salts, 2^36 owners cost the hashes of their keys, an attacker with one hash and both kinds of corruption is counted, and a uniform beacon has μ = 2^-256. | 351 |
| [`forkingAndPassing`](Witness/MetTogether.lean#L40) | [`Counts`](Statement/Side.lean#L37) | At 514 B with 2^36 owners, an attacker on forks with one hash and one request for a signature is counted, and the game with corruption passes each hash on to its oracle by one call. | 413 |
| [`lifelong`](Main.lean#L8) | [`LifePriced`](Statement/Life.lean#L15) | Beside a program whose answers make at most l hashes together, requests add nothing to the bounds on forks and bias; an owner of clocked keys has such a total, at 514 B 2^28 hashes with its keys, so that beside 2^36 owners 2^64 quantum hashes fork two tickets with chance at most 2^-56 after any number of requests. | 575 |
| [`lasting`](Witness/Life.lean#L41) | [`Totals`](Witness/Life.lean#L8) | The idle program has the total 0 and a program that hashes on each request has none; the bound on forks is written out beside each program with a total, and at 514 B on byte strings with 2^36 owners so are the bounds on forks and bias, with 2^64 hashes for the owners, and the 2^-56 at 2^64 quantum hashes; an attacker with one hash and one request is counted. | 598 |
