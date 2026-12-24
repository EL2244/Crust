# Lower bounds on tables of one-use keys

These files prove Theorem 1, Proposition 2(i) and Proposition 3 of [A lower bound for payment tokens made of one-use keys](../../../notes/signing/payment-token-floors.md). All names are in the namespace `KeyTable`.

[Model.lean](Model.lean) has the model. A `Code` is one way to pay. It has a set `K` of keys, a set `beta` of identifiers that it burns, and a real `cap`, the most that it can pay. A predicate `ok` picks out a scheme's codes. A family of codes is a list, and is separate (`Sep`) if no two share an identifier. `Price` says that a separate family whose keys all come from some exposed codes has at most their total cap. `Table ok T` says that the codes show keys of the finite set $T$, have nonnegative caps and satisfy `Price`. It is the hypothesis of every lower bound. `Ready` is readiness at one amount, and `ReadyFew` adds that the codes show disjoint sets of at most $k$ keys.

[Floors.lean](Floors.lean) has the lower bounds, with $\ln(v_1/v_0)$ for $R\ln 2$.

- `key_floor_real` is Theorem 1(i), and `key_floor_int` is the bound of Theorem 1(ii), with Mathlib's harmonic numbers.
- `floors_gap` says that the second bound is at most $N/v_0$ below the first.
- `few_keys` is Proposition 2(i).

[Coins.lean](Coins.lean) has Proposition 3, and instances of the hypotheses.

- `coins_lower` and `coins_upper` are the two halves of Proposition 3. `Serves` says that a set of coins pays amounts in turn, each chosen after the last is paid.
- `coins_slack` gives, for every $\varepsilon>0$, a table that meets the hypotheses of Theorem 1(i) with fewer than $(N+1)H_V$ coins, where $V=\lceil v_1/(\varepsilon v_0)\rceil$.
- `few_keys_instance` meets those of Proposition 2(i) at $k=1$. For a range of ratio $(1+\varepsilon)^m$ it has $N(m+1)$ keys, against the bound $Nm$.
- `shared_key` is a `Table` whose codes are not coins. It is ready at the amount 1 with $N$ separate codes that all show one common key.
- `one_key_without_price` shows that the bounds need `Price`. Without it, one key is ready for any number of payments at every amount.
