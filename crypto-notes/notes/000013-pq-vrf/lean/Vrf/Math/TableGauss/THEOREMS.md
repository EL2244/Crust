# Theorems of this folder

Design or topic: The table sampler for discrete Gaussians.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`precision`](Main.lean#L4) | [`Precision`](Statement.lean#L23) | A table of B-bit words with at most n nonzero entries is within (n+2)/2^B of the discrete Gaussian. | 19 |
| [`length`](Main.lean#L5) | [`Length`](Statement.lean#L26) | The entries fall and vanish once i² > 2·ln 2·Bν, so from 13.33√ν on at 128 bits and from 14.9√ν on at 160 bits. | 12 |
| [`draw`](Main.lean#L6) | [`Draw`](Statement.lean#L30) | One draw errs by at most (13.33√ν+2)/2^128, or (14.9√ν+2)/2^160. | 19 |
| [`masked`](Main.lean#L7) | [`Mask`](Statement.lean#L33) | For 1+λ² ≤ ν the law of u+λu' is within relative error 2.1·exp(-2π²ν/(1+λ²)) of the Gaussian of variance parameter ν(1+λ²), in each mass and in distance. | 18 |
| [`doubled`](Main.lean#L8) | [`Doubled`](Statement.lean#L37) | Twice a Gaussian of variance parameter ν/4 is the Gaussian of variance parameter ν given that it is even. | 12 |
| [`product`](Main.lean#L9) | [`Product`](Statement.lean#L39) | Statistical distances add over independent draws. | 12 |
| [`words`](Main.lean#L10) | [`Words`](Statement.lean#L43) | Independent samples and masks are functions of uniform words. | 30 |
| [`masses`](Main.lean#L11) | [`Masses`](Statement.lean#L49) | Each point weighs at most 1/(σ√(2π)), and Pr[&#124;y&#124; ≥ t] ≤ 2exp(-t²/2σ²). | 9 |
| [`total`](Main.lean#L12) | [`Total`](Statement.lean#L52) | For ν ≥ 1 the total weight at any centre is within relative error 2.01·exp(-2π²ν) of √(2πν). | 6 |
| [`classes`](Main.lean#L13) | [`Classes`](Statement.lean#L56) | For m ≤ σ each class modulo m, and the agreement of two draws modulo m, has chance at most (1+2.01·exp(-2π²σ²/m²))/m. | 14 |
| [`agree`](Main.lean#L14) | [`Agree`](Statement.lean#L60) | For σ ≥ 30 two draws agree modulo 4 with chance at most (1+2^-1000)/4. | 11 |
| [`byWeight`](Main.lean#L15) | [`ByWeight`](Statement.lean#L84) | The exact law of a state is its weight on states with even c, normalised. | 33 |
| [`state`](Main.lean#L16) | [`State`](Statement.lean#L98) | The distance of a drawn state from an exact one is at most the sum of the tables' errors and the masks' ripples. | 61 |
| [`ripples`](Main.lean#L17) | [`Ripples`](Statement.lean#L114) | The masks' relative error is below 2^-400, 2^-310 and 2^-142 at categories 1, 3 and 5. | 6 |
| [`setKinds`](Main.lean#L18) | [`SetKinds`](Statement.lean#L118) | The error of each kind of coefficient in the four sets. | 47 |
| [`sets`](Main.lean#L19) | [`Sets`](Statement.lean#L124) | An attempt's draws are within 1.158·2^-104, 1.088·2^-103, 1.325·2^-103 and 1.294·2^-136 of exact ones in the four sets. | 58 |
| [`premises`](Witness/Controls.lean#L13) |  | Witness: the table of category 1 has at most 507 nonzero entries. | 8 |
| [`nonzero`](Witness/Controls.lean#L30) |  | Witness: that table has a nonzero entry. | 8 |
| [`inexact`](Witness/Controls.lean#L17) |  | Control: the sampler is never exact. | 16 |
| [`unsigned`](Witness/Controls.lean#L46) |  | Control: a sampler that drops the sign is at distance 0.48 or more. | 16 |
| [`read_pin`](Witness/Controls.lean#L67) |  | Pin: the low bit of the word gives the sign. | 10 |
| [`read_size`](Witness/Pins.lean#L9) |  | Pin: for i ≥ 1, the value read from an even word is at least i exactly when the word's upper part is below entry i. | 10 |
| [`entry_value`](Witness/Pins.lean#L15) |  | Pin: at variance parameter 1 and words of one byte the first entries are 128 and 76. | 8 |
| [`drawn_pin`](Witness/Pins.lean#L37) |  | Pin: the coefficients of a drawn state are independent, and each comes from a table. | 34 |
| [`not_within`](Witness/Pins.lean#L41) | [`Within`](Statement.lean#L93) | Control: at category 1 a drawn state does not have the exact law. | 49 |
