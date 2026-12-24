# The numerical steps of the proof

The security proof ends in a long list of inequalities between explicit numbers: some for each of the 241 masking steps of a run, some for its two ends, and a recursion over the runs of a session. The programs here check them. They take the lemmas of the paper, and the constants inside those lemmas, as given.

    sh all.sh

This needs Python 3.9 or later and `rustc`, takes about a minute of processor time, and compares every result with the stored one in `out/`.

| Program | What it checks |
|-|-|
| `check.py` | The numerical conditions of the proof, the constants in the bound for one run, the probabilities of aborts and failures, the size of a session, and the security levels against circuits and against machines with memory. Exact arithmetic. |
| `recursions.rs` | The two recursions over the runs, for `check.py`. Floating point, with every result rounded up. |
| `field.rs` | Circuits for addition and multiplication in the field, on all inputs. The reduction's gate counts use their size. |
| `controls.sh` | That `check.py` rejects 23 damaged copies of the parameters and two security levels that are too high. |

## The parameter file

[sets/eKEX-321.txt](sets/eKEX-321.txt) holds the parameters of the protocol, the triples of the assumption and the parameters of the reduction, apart from a few that `check.py` fixes or derives. The letters are those of the paper.

| Line | Content |
|-|-|
| `prime` | p |
| `cell` | n, A, B of one round, from the first round to the last |
| `lock` | ℓ₁, ℓ₂, ν, θ of the final phase |
| `batch`, `pack` | W, K₀, K₁ and Δ_w, c̄, D_f |
| `hash` | Blocks in the input of the key derivation; bits of a salt, a tag and a seed |
| `source` | One triple: length, dimension, exponent P |
| `size` | a and b with T\* = a·2^b |
| `word` | Boundary parameters for the first message: g, t, G, λ, 1000ε₁, L, a, b, where xᵢ² = a/(100 + b(i − 1)) |
| `samples` | Two sets of boundary parameters for the samples, each G − g, g, t, d, λ, 1000ε₁, L, a, b |

The rest of the file goes through the masking steps in order.

| Line | Content |
|-|-|
| `step` | N, h, m of a masking step, then `S` for Bob's reply or `independent` for a step that is randomised by an independent code |
| `distinguishers` | How many of the step's coordinate distinguishers share the truncations that follow, counted from the largest j₀ down |
| `core` | The same number, then core parameters: the case, j, q, s, n, θ, ω, d₀, k₀, κ |
| `main` | The main parameters of that `core` line |
| `quantile` | θ, g, s, j, D of the truncation whose quantile the core parameters fix |
| `truncation` | q, θ, g, s, j, D of one truncation |
| `walk` | t₀ of the random walk; the truncations for its distinguisher follow |

The lines `main`, `quantile` and `truncation` end with the word `inverter` and the inverter parameters d, a₁, Λ, ξ, ς, x. If a₁ = 0, the entries Λ and ξ are ignored and ξ is d/c.
