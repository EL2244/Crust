# Lean for the flat authority proof

These files prove Lemma I′ of [the flat authority proof](../../../notes/signing/flat-authority-proof.md), and carry the ledger theorems of [the sealed-cell model](../../systems/sealed-cell-design) over to it. They use that model's hash, commitment, signature check and meaning of the fact `b` unchanged. The hash, the commitment's linear map and the signature check may be any functions.

`Relation.lean` states the relation of A as fourteen clauses over 64-bit words, for any number `r` of signature checks. The two closing equations multiply in GF(2^64), and a pointer is four bits wide. The hypothesis `Inj` says that no two inputs evaluated under one key collide, and that none of them hashes to zero under the key for facts or the key for the simulation trapdoor. All statements are deterministic and are about witnesses. The statement digest St, the proof system, probability and privacy are outside the model.

The names below are in the namespace `SealedCell.Flat`. Unless a row says otherwise, `r` is any number up to 16.

| Theorem | File | What it says |
| --- | --- | --- |
| `sound`, `Obj.sound` | `Sound.lean` | A witness gives the meaning of `b`: the covered cells split into masks, and both policies of each cell are met on its mask's message. |
| `complete`, `complete_obj` | `Complete.lean` | One or more disjoint masks, each with at least one policy, whose policies are met by at most `r` signatures in all, have a witness. It hashes only the given openings. |
| `complete_empty` | `Complete.lean` | For `r ≥ 1`, one valid signature on the empty mask gives a witness for the empty set. |
| `one_proof`, `two_proofs` | `TwoProofs.lean` | With the option `a = 2`, the proofs that a validator asks for cover all cells, with `rk'` in slot 0. The second also assumes that no input under `rk` hashes to zero. A single proof outputs the usual fact (`part2Q_one`). |
| `complete2` | `TwoProofs.lean` | The converse for each proof under `a = 2`, given the opening of `rk 0`, if the masks make up the set that this proof must cover. |
| `cover`, `main`, `no_theft`, `attest` | `Ledger.lean` | The theorems of these names in the sealed-cell model hold with A in place of Au, for `a = 1`. As there, `no_theft` assumes `Honest`, which rules out forgeries under the signature check. Every message has some valid signature, so `Honest`, and the statement that a policy is met, are meant for a check cut down to the signatures of the run. That model's `authority`, `cost`, `spent_shown` and `no_gain` apply as they stand, since they take a cover or any authority proof. |
| `no_theft_run` | `Cut.lean` | The conclusion of `no_theft` for a run under any check, given with a list of its witnesses for A (`Held`), if `Honest` holds for the check that accepts just the signatures in that list. A run with such a list is a run under the cut check (`Reach.cut`), and every run has one, of witnesses that meet the relation (`Reach.held`). |
| `can_spend` | `Spend.lean` | An unspent note under the root that is worth the fee, a new dummy and `t ≤ r` signatures give a one-cell transaction that the ledger accepts, on just the hash inputs that `spendQ` lists. |
| `Toy.needed` | `Mutants.lean` | With any one of the fourteen clauses deleted, some witness at `r = 4` passes without a collision although the meaning of `b` is false. The same holds at `r = 16`, except for the clause on `j ≥ r`, which is then empty. |

**Instances.** `Blake3Instance.lean` uses the sealed-cell model's chain on real BLAKE3, with Merkle's one-time signature in place of the design's own. In it, a single A16 authorizes its joint transaction of a 2-of-2 account and a single owner. This satisfies the hypotheses of `main` (`Chain.ex`) and, with one key leaked, of `no_theft` (`Chain.ex_theft`). With the full signature check, for which `Honest` fails, it satisfies those of `no_theft_run` (`Chain.ex_run`), and `can_spend` applies (`Chain.ex_spend`). On that model's toy hash, two proofs that split the same cells meet the hypotheses of `two_proofs` (`Toy.ex_two`), and `Toy.needed` finds its witnesses.

The files are in `FlatAuthority/`.
