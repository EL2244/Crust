# Lean for the recursive design end to end

This folder checks the privacy argument in Section 5 of [the page](../../../notes/systems/recursive-design-end-to-end.md), for the model wallets of [the base ledger](../../../notes/systems/hash-signature-ledger.md). Memos are public, and each account has one stateless, correct signer. The sources say *form* for a version of a payment, and *cell* for a group of actions.

| Theorem | What it says |
|-|-|
| `stray_form`, `stray_forms` | A stray version gives a forgery, a break, a preimage of the trapdoor constant or a failure of extraction (Lemma 4) |
| `star_bound` | The probability of a stray version, the page's $`\varepsilon^{*}`$, is at most the sum of the terms for those four events |
| `ledger_hop` | The bound of the base ledger's Theorem 7 holds under that theorem's conditions (no Corrupt, job or Steal, fresh words, valid note names, early openings, and bounds for the reductions) in the game with the walk, where a mined version counts as its plan |
| `privacy`, `privacy_uniform` | The privacy bound on real proofs, with the probability of a stray version as one term. Both assume (Z), (S) and (C) of [the hiding analysis](../../../notes/zero-knowledge/proof-cycle-node-hiding.md) at every planted trapdoor constant, a valid base proof for the simulator and the conditions of `ledger_hop`. In the second, the reductions draw their own randomness |
| `privacy_joined`, `privacy_joined_uniform` | The same with that term bounded by `star_bound`: a variant of Theorem 1(a) |
| `descent_extract` | If each table's constraints mean what they should, a descent through a list of tables gives witnesses, a break or a preimage |
| `star_tables`, `priced_tables` | `star_bound` and its premise in `privacy_joined` for that descent, where a break is a collision or a preimage of zero among the calls of the tables, the stamp's header and the ledger |
| `copy_iff`, `remix_bound`, `only_remix` | Given witnesses and up to a break, a remix that meets the rule on sizes (N1) has the effects of its plan. If released plans have distinct digests, the changed game's verdicts differ from the old one's only on remixes and stray versions |
| `model_wallet` | If a host's tests pass on a chain that meets the public rules, the device accepts and the version has witnesses. This is the base ledger's counterpart of Lemma 6 |

The extractor, the decoder, Check and the inner steps are arbitrary functions, with no running time and no tie to the circuits. So the bounds say something only when the terms for failed extraction and for breaks are small. The hypothesis on the decoder does not ensure that by itself, as `extraction_free` and `break_free` show. In `star_tables` the decoder is fixed and a break is one of the hash, but the extractor and the meaning of a table remain parameters.

Adversaries are classical, and deterministic given the trapdoor constant. Only pairs of moves that count under the game's rules are tested, and the names and commitments that the rules read are valid and true (`more_names`, `table_true`). Accounts and fresh words are numbered up to $Z$. The hypotheses are proved to hold together only on toy instances (`joined_instance`, `uniform_instance`, `closed_instance` with the fields and sizes fixed, `privacy_remix` for `privacy`, and `listed_instance` for the tables), where no term for the hash or the signer is shown to be small. Toy runs show that `stray_form` needs the test on ids, both witnesses and a stray version (`stray_form_tests`), that both a forgery and a break occur (`machine_runs`), and which versions are remixes and which are stray (`remix_runs`, `remix_opened_runs`, `stray_runs`).

`WalkPrivacy` has the theorems above, `Ledger` and `PrunedLedger` have the parts of the ledger's proof that they import, and `Checks` tests the hypotheses.
