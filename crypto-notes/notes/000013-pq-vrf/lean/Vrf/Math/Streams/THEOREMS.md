# Theorems of this folder

Design or topic: Values written into a uniform string.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`swap_unif`](Main.lean#L5) |  | Writing a uniform value into a uniform string by a swap leaves the string uniform. | 8 |
| [`few`](Rare.lean#L51) |  | If N independent tries of one law fail with chance at most r each, fewer than n succeed with chance at most 2^-t for t + n + 2rN at most N + 1. | 4 |
| [`statDist_picks`](Weight.lean#L207) |  | The sampler of fixed weight on words below 2K is within n/K of uniform on ternary vectors of that weight. | 24 |
| [`controls`](Witness.lean#L8) | [`Controls`](Witness.lean#L6) | Witness and pin: overwriting one of two entries is a swap, and refilling skips the entries that fail. | 13 |
| [`picks_close`](Witness/Pins.lean#L26) |  | On 256 words of 32 bits the sampler for weight 60 is within 2^-23 of uniform. | 24 |
| [`few_toy`](Witness/Pins.lean#L46) |  | Of 400 tries that fail one time in eight, fewer than 100 succeed with a chance that is not zero and at most 2^-200. | 6 |
| [`weighted_pin`](Witness/Pins.lean#L20) |  | Pin: each ternary vector with w nonzero entries has mass 1/(C(n, w) 2^w), and no other vector has any. | 16 |
| [`picks_runs`](Witness/Pins.lean#L24) |  | Pin: two runs of the sampler on words below 16. | 6 |
| [`picks_inexact`](Witness/Pins.lean#L29) |  | Control: on two words of one bit the sampler for weight 1 is at distance 1/4 or more. | 24 |
| [`no_swap`](Witness/Pins.lean#L11) |  | Control: writing one bit over both entries of a pair is no swap, and its result is not uniform. | 8 |
