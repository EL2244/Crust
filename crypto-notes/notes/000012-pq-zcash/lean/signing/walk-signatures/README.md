# Walk signatures

These files prove the cover bound of [walk signatures](../../../notes/signing/walk-signatures.md), its value at several parameter sets, and the reduction of Theorem 5 for classical forgers. A node of the folded tree is named by its layer and by the first $h$ and last $w$ digits of its path, and that name is the tweak of the node's hash.

## The cover bound

The bound is in `CoverBound.lean`.

- `Walk.cover_bound_all` is the bound $P(r)$ of Theorem 1: the probability that $r$ uniform strings cover every layer of a fixed target.
- `Walk.cover_bound_subset` is Theorem 1 for any nonempty set of layers from $w$ on, listed in increasing order.
- `Walk.cover_bound` is the bound behind both, for any monotone choice of layers. It gains from the gaps between the layers, and is the one used by [threshold walk signatures](../../../notes/signing/threshold-walk-signatures.md).
- `Walk.cover_bound_instances` averages that bound over uniform instances. With every layer chosen, it is Corollary 2 without the grinding factor $2^{-g}$.

Its values are in `Params.lean` and `WalletSets.lean`. `Walk.certify` turns a computation in exact rationals into a bound on the cover probability after $q$ signatures, before grinding.

| Theorem | $(a,h,w,L)$ | $q$ | Bound |
| --- | --- | --- | --- |
| `Walk.wallet_q12` | (4, 4, 4, 96) | $2^{12}$ | $2^{-147}$ |
| `Walk.wallet_q13` | (4, 4, 4, 96) | $2^{13}$ | $2^{-124}$ |
| `Walk.single_q12` | (4, 4, 4, 84) | $2^{12}$ | $2^{-128}$ |
| `Walk.ternary_q12` | (3, 6, 5, 184) | $2^{12}$ | $2^{-256}$ |

`CoveredDigests.lean` states the event in terms of nodes. `Walk.revealed_eq` says that it is the event counted above, and `Walk.main_covered` adds the 12 zero bits to reach $2^{-159}$ at the main parameters. `Walk.revealed_ge` bounds the probability from below, and `Walk.main_worn` evaluates it at $1-2^{-16}$ after $2^{20}$ signatures.

## The path lemma

`ForgeryReduction.lean` takes an arbitrary hash function and honestly computed labels. A "target collision" there is a row of the signature that is a second preimage of an honest label under the same tweak.

- `Walk.correctness` says that honest paths verify, and `Walk.addr_eq_iff` says when two digit strings visit the same node.
- `Walk.accept_dichotomy` says that an accepted path either contains a second preimage or follows the honest inputs, as in Lemma 3.
- `Walk.forgery_reduction` concludes that an accepted path for an uncovered digest contains a second preimage, or the honest secret of a node that lies on no signed path.

## Theorem 5

`Unforgeability.lean` defines the scheme for $U$ keys of one parameter set, with fixed functions $F$ and $G$. Identifiers, randomizers and secrets are uniform tables. A forger is a decision tree that sees the identifiers and all labels and calls the signer, so it is classical and its coins are fixed. Honest signatures verify (`Walk.Scheme.sign_verifies`), and if the last layer is not a selector layer, `Walk.Scheme.forge_le` proves

```math
\Pr[\mathrm{Forge}]\le\Pr[\mathrm{Cover}]+2\Pr[\mathrm{Found}]+U^2/(2\,|Pid|\,|X|).
```

`Cover` is the cover game, and `toCover` is how the forger plays it. `Found` is the second-preimage game, played through `toFinder`. If two keys have the same public key, this reduction takes the honest points of the second key on a fixed path. Otherwise it runs the forger once and takes the rows of its output. It outputs the first of these points that is a second preimage, and there is at most one point for each layer (`Walk.Scheme.cands_length`). The factor 2 comes from `SiblingCounting.half` in `SiblingCollision.lean`. The model does not include the pseudorandom function, the tokens, the encoding, running time or quantum forgers.

`Witness.lean` tests these definitions from the other side.

- Let the digest depend on the message alone, and let the paths of two messages cover that of a third. Then joining the rows of two signatures wins the forgery game, the same run exceeds a budget of one message, and `toFinder` loses if the public keys are distinct (`Walk.Scheme.splice_forges`, with three such paths at the main parameters in `Walk.Scheme.main_splice`).
- If every row is a selector node, the labels alone give a forgery on any message that has a digest under the key (`Walk.Scheme.selectors_forge`, as in Proposition 9). A scheme with one node, two secrets and any number of identifiers shows that the factor 2 is needed for these two reductions (`Walk.Scheme.factor_two`).
- If no node on a path outside the selector layers is lonely, a win in the cover game is a path covered by at most $q$ signed paths (`Walk.Scheme.cover_spec`). For any $F$, at most as many secrets as there are labels make a node outside the selector layers lonely (`Walk.Scheme.lonely_le`), which is the count in Proposition 6.
- For every hash, `toFinder` loses if the public keys are distinct and the forger's rows are the honest ones (`Walk.Scheme.not_found`). A verifier that skips one row accepts a secret that does not fit the label of that row's node, with no second preimage in the signature (`Walk.check_needed`).
