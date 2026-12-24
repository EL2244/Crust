# The lattice-node design: Lean

These files check the ledger arguments of [the lattice-node design](../../../notes/systems/lattice-node-design.md), given witnesses, and a model of its retry rule.

## The ledger (`LatticeNode/`)

The model is one run on one chain, with residue evidence. The hash is arbitrary, and has no collision among the calls that the run makes. A name fixes its set, and is never the digest of a tree node. The constant that routing uses is not a square. Signatures are an abstract predicate on a key and a message (`Env.Sig`, `Account.Ver`), which stands for a valid signature among the run's witnesses: every message has some valid signature, so unforgeability can hold only for those. `Defs.lean` has the facts, `Chain.lean`, `Evidence.lean`, `Parts.lean` and `Pads.lean` the steps, `StampPremises.lean` the validator's rules, and `Main.lean` and `Sighash.lean` the end statements.

| Result | Theorems |
|-|-|
| No epoch records a value twice, and every root of an accepted stamp is a true fact (Theorem F) | `main_facts` with `hist_iff`, from `Stamp.sound`, `fact_root` and `Ledger.uniq`; written out for one position, `main_action` |
| The bundle root is true, also with co-payers and pair pads | `join_fact`, `close_fact`, `pad_close_fact` |
| No note is spent twice (Theorems D and U) | `Accepted.no_double_spend`, with `main_txid_once` and `main_nf_disjoint` |
| The pool equals the value of the unspent notes, and the total supply rises by at most the subsidy (Theorems S and S′) | `main_supply`, from `Ledger.supply`, and `total_supply`, with `Accepted.no_mint`, `main_solvent` and `Ledger.unspent_nonneg` |
| If fewer than t keys of an honest t-of-n account are leaked, then for each accepted spend, output or fee slot whose descriptor names the account as the one that must approve, a member with another key signed a screen with the body, the position and the opening (Theorem A) | `main_authority`, `authority_nullifier`, `authority_output`, `authority_change` and `authority_descriptor`; up to the sighash, `main_no_theft` |
| Deadlines and fee caps hold (Theorem Y), and a pad stays barred for an epoch | `Ledger.deadline`, `Ledger.fee_cap`, `Ledger.window` |
| An anchor lifts to every later one, and an honest split passes its check | `Chain.lifts`, `SideOf.split` from `norm_exists` |

All rows but the second and the last take the validator's rules as hypotheses. Facts, supply and single spend also take it that the chain records exactly the values that it should, each once, in its own epoch and after the anchors that its transaction or an earlier one may use (`Filing`). Spend authority takes unforgeability and distinct keys in the policy (`Account`), and that validators compute the sighash from the body with no collision (`Ledger.Bound`).

`pasta_instance` shows that these hypotheses hold together over the design's field, with epochs of 4,096 blocks, a split of an epoch into two buckets, and a payment from an old and a new note of a 2-of-3 account. Its hash is a table of the calls that the run makes (`TableHash.lean`), and `PastaField.lean` proves that the modulus is prime and that 5 is not a square. In that run `saw_iff` shows that the conclusion of Theorem A holds for one screen only, and `published` meets the premises of its cases. `long_run` is a joint payment three and four epochs after its notes were made. Between them the two runs use every rule of inference but three. `PC.merge` serves the proof about `PP.two`, and `NoteD.finBack` and `PP.drop` only give a prover more moves.

Without `Ledger.Bound`, two accepted ledgers pay different payees under one sighash, while the keys that are not leaked have signed at most one message (`m_is_free`). `sqf_needed` and `wrap246` show that two more hypotheses are needed, and `outW_once` explains the weak form of exclusion. Some gadgets of the circuit are checked separately (`fee_rows`, `nf_pair`, `prefix_bits`, `prefix_row` with `prefix_test`, `Lazy.digest`, `PathFree.path` and `PathFree.mpath`, `floor_row`, `open_step`, `radix_nowrap`).

`Arithmetic.lean` checks the ranges of a remainder (`Rem.range`, `Rem.exists_of_range`), that the signature relation gives the UseHint of FIPS 204 ([note 000014](../../../../000014-standards/)) under at most 75 hints (`useHint_all`), the linear form of Keccak's χ (`chi`), and that a read of profile N cannot wrap (`gap`). `Instances.lean` meets the hypotheses of `close_fact` (with a table as the hash), `Lazy.digest` and `useHint_all`.

The model leaves out probability, extraction, privacy, liveness, completeness beyond these converses, and reorganizations.

## Retries (`OnceToken.lean`, `EraTokenRule.lean`)

`OnceTokens.window` says how long a pad stays barred (Lemma PW of Appendix F, retries), and `filed_once`, from `once_lt`, that honest hosts do not record a pad a second time. That needs the bound on deadlines (`need_deadline_bound`). `code_read_range` gives the height from which a host must read, and `var_grow` covers epochs of different lengths. From the window, `no_later_line` and `code_once` show that a code runs once (Theorem 1). On the grid of expiries, `once_by_deadline_grid` allows deadlines $E-\Lambda+64$ apart, `grid_sharp` pays twice at one block more, and `wide_range_twice` shows that the theorem fails for the prototype's wider range.

`EraTokens.pays_once` extends this to all eras of a code (Theorem 2), with option I off or on and with codes taken from earlier builds, but without overrides. `nonvac`, `nonvac_hold` and `nonvac_typed` meet its hypotheses at the design's constants, and `needHold`, `needDepth` and `needAll` pay twice when one host rule is dropped. The consensus rules, the device's and host's rules and a bound on the depth of forks are hypotheses in both files.

The sources say *index* for an epoch, *filing* for a recorded value and *press* for an approval.
