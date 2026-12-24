# Theorems of this folder

Design or topic: Entropy and concentration on finite spaces.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`mcdiarmid`](Tails.lean#L145) |  | On a finite product with independent coordinates, a function with differences bounded by c_i passes its mean by u ≥ 0 with chance at most exp(−2u²/Σc_i²). | 10 |
| [`dv`](KL.lean#L97) |  | The mean of f under a law p is at most KL(p‖q) plus the logarithm of the sum of q·exp f, for weights q ≥ 0 such that p vanishes where q does. | 8 |
| [`pinsker`](Tails.lean#L53) |  | For f with values in [0, 1] and laws p, q where p vanishes where q does, twice the squared gap of the means of f is at most KL(p‖q). | 8 |
| [`fano`](Entropy.lean#L100) |  | If a guess from Z misses X with chance at most η ≤ 1/2, then H(X &#124; Z) is at most η times the logarithm of the number of values, plus the binary entropy of η. | 16 |
| [`kl_pin`](Witness.lean#L10) | [`AC`](KL.lean#L17) | Pin: the divergence is Mathlib's, and the premise on p and q is absolute continuity. | 4 |
| [`product_pin`](Witness.lean#L27) | [`IsProb`](../../../../../000001-threshold-ml-dsa/lean/LowerBounds/Common/Entropy.lean#L17) | Pin: product weights, chances and means are those of Mathlib's product measure. | 10 |
| [`heads`](Witness.lean#L39) | [`IsProb`](../../../../../000001-threshold-ml-dsa/lean/LowerBounds/Common/Entropy.lean#L17) | The number of heads among n fair coins passes its mean by n/2 with chance 2^−n, against the bound exp(−n/2), and the constant 3 in place of 2 fails. | 10 |
| [`dv_meets`](Witness.lean#L65) | [`AC`](KL.lean#L17) | The inequality of Donsker and Varadhan is met at f = ln(p/q) for positive p and q. | 8 |
| [`head_fair`](Witness.lean#L70) | [`IsProb`](../../../../../000001-threshold-ml-dsa/lean/LowerBounds/Common/Entropy.lean#L17) | A sure head against a fair coin has divergence ln 2, against Pinsker's 1/2, and the constant 3 in place of 2 fails. | 8 |
| [`ac_needed`](Witness.lean#L75) | [`IsProb`](../../../../../000001-threshold-ml-dsa/lean/LowerBounds/Common/Entropy.lean#L17) | Control: for a sure head against a sure tail the finite sum kl is 0 in place of infinity, so both inequalities need the premise on supports. | 8 |
| [`fano_near`](Witness.lean#L82) | [`IsProb`](../../../../../000001-threshold-ml-dsa/lean/LowerBounds/Common/Entropy.lean#L17) | A variable that leaves the guess with chance η, uniformly over the N other values, has entropy η ln N + h(η), against Fano's η ln(N + 1) + h(η). | 16 |
