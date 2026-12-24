# The numerical steps of the proof

The security proof ends in a long list of inequalities between explicit numbers: some for each of the 158 masking steps of a run, some for its two ends and its dialogues, and a recursion over the runs of a session. The programs here check them. They take the lemmas, and the constants inside the lemmas, as given.

    sh all.sh

This needs Python 3.9 or later and `rustc`, takes about two minutes of processor time, and compares every result with the stored one in `out/`.

| Program | What it checks |
|-|-|
| `check.py` | The numerical conditions of the proof, the constants in the bound for one run, the probabilities of aborts and failures, the size of a session, and the security levels against circuits and against machines |
| `strategy.py` | That the strategy of the dialogues is balanced, and how often it gives Bob the right bit or the wrong one |
| `recursions.rs` | The two recursions over the runs, for `check.py` |
| `controls.sh` | That `check.py` rejects 21 damaged copies of the parameters and a security level that is too high |

For the two chains with the largest u, `check.py` splits the exponent P into lg T\*, lg(R/T\*) and P − lg R, where R is the size of the inverter. The first chain has the main parameters of the mask with the most marked coordinates, which is the paper's example.

The Python programs work in integers and fractions (`exact.py`), and round only in the unfavourable direction. The recursions use floating point, with every result rounded up.

## The parameter file

[sets/eKEX-402.txt](sets/eKEX-402.txt) holds the parameters of the protocol, the triples of the assumption and the choices that the reduction makes. The letters are those of this paper and of the eKEX paper.

| Line | Content |
|-|-|
| `prime`, `marks` | p, and the number of permanently marked coordinates |
| `cell` | n, A, B of one round, from the first round to the last |
| `lock` | ℓ₁, ℓ₂, ν of the final phase, and a 0 where eKEX has its threshold |
| `batch`, `pack` | W, K₀, K₁ and Δ_w, c̄, D_f |
| `hash` | Blocks in the input of the key derivation; bits of a salt, a tag and a seed |
| `source` | One triple: length, dimension, exponent P |
| `size`, `delta` | a and b with T\* = a·2^b, and 10⁶δ |
| `word` | Boundary parameters for the first message: g, t, G, λ, 1000ε₁, L, a, b, where xᵢ² = a/(100 + b(i − 1)) |
| `samples` | Two sets of boundary parameters for the samples, each G − g, g, t, d, λ, 1000ε₁, L, a, b |

The rest of the file goes through the masking steps in order.

| Line | Content |
|-|-|
| `step` | N, h, m of a masking step, then `S` for a step of Bob or `independent` for one that is randomised by an independent code |
| `distinguishers` | How many of the step's coordinate distinguishers share the truncations that follow, counted from the largest j₀ down |
| `core` | The same number, then core parameters: the case, j, q, s, n, θ, ω, d₀, k₀, κ |
| `main` | The main parameters of that `core` line |
| `quantile` | θ, g, s, j, D of the truncation whose quantile the core parameters fix |
| `truncation` | q, θ, g, s, j, D of one truncation |
| `walk` | t₀ of the random walk; the truncations for its distinguisher follow |

The lines `main`, `quantile` and `truncation` go on with the parameters of the search for the permutation. A number marked † is written as a and b for a·2^b.

| Word | What follows it |
|-|-|
| `chain` | Chain parameters d, a₁, Λ, n_pass, ς, β, R†, β′, then the steps from J down to 1 |
| `tolerant` | Tolerant parameters S, S₀, r, A, E₀, E₁, x, β, R†, β′, then the steps |
| `layer` | A step with the nested search: v, L†, s, a, m |
| `leaf` | A step whose recursion tree is a leaf: v, L†, s, a, m, and s, a of the leaf |
| `node` | A step whose tree has two leaves: v, L†, s, a, m, then s, a of the root, the number of points of the first leaf, and s, a of each leaf |

`check.py` fills in the few remaining numbers by fixed rules. For example, tolerant parameters get the least ς and ε that their inequalities allow, and a search among x possibilities makes ⌊0.7854 √x⌋ + 1 iterations.

## The strategy

Each line of [sets/strategy.txt](sets/strategy.txt) is a node. The strategy is the tree with root 0, and nodes that cannot be reached from there play no part. A line has the node's number, the number d of dialogues that remain, the bit v, the children for the outcomes closed, open-1 and open-0, and seven integers.

For d ≥ 2, a child that is −1 or has d = 0 discards the run, and the integers are probabilities in units of 2⁻¹². The first two are γ and φ. The other five are the probability of m = 1 when both of Bob's counters are 0, when the counter for 1 − v is 1, when it is larger, when the counter for v is 1, and when it is larger.

For d = 1 the paper fixes the dialogue, and the three children in the line are ignored. An open outcome discards the run. The outcome closed leads to a leaf, whose bits are given by the first integer, r₀ + 2r₁.
