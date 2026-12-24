# Lean proofs for the thin ledger

These files prove that an account on [the thin ledger](../../../notes/systems/thin-ledger.md) cannot spend more than it has received, and that accounts together cannot show more than the pool holds, whatever their tags are. The model has no hashes, trees, proofs or signatures, and it uses only Lean's core library. `SandwichKernel.lean` holds the model, `WalkOutflow.lean` the results about histories and whole walks, and `Witness.lean` runs of the model.

## The kernel

Section A is formalized in the namespace `LedgerKernel`. A `View` consists of a partial map sending each slot to the next, a lower and an upper weight on each link, and a credit total. A `History` is a list of moves. Each move carries a label (Idle, Extend or Raise), its path and the amount spent. On the page no lower weight exceeds the upper weight of its link. `View` does not require this, so `kernel` and `raises_le` assume it of the last view, and the ledger's weights meet it in `solvent`.

| Lean | Statement | On the page |
|-|-|-|
| `Path.cmp`, `end_unique` | Of two paths from one slot, one extends the other, and maximal paths have one end. | Lemma 1 |
| `kernel` | The total spent is at most the credits of the last view, and at most the lower weight of any maximal path from the first slot in it. | Theorem 1 |
| `one_extend`, `raises_le` | Two Extend steps cannot both use paths of one earlier view, and the Raises on a link fit between its weights in the first view. | Proposition 2 |

## The ledger

The namespace `ThinSettlement` instantiates the kernel with the ledger. Tags and the readings of entries are arbitrary functions, bundled in `Par`. Entries grow by `Le`, under which closed epochs do not change, and `Der` applies the rules of B.5 to derive facts. A `Step` extends the ledger, records an anchor, stores a derived fact, funds notes, or makes a payment. A payment files a main or child record under a free tag (`Spend`), draws on the credits of a fact or of a fact at an earlier anchor plus a note received since (`Avail`), and its cost covers its notes, fee and exit. The record sits at the end of a derived walk from the account's first slot, or at one of the child slots of the link that the walk holds. The credits cover what the walk charges, and for a main record also its cost and all that it reserves for vouchers. A child record costs at most its voucher's budget. The model assumes that a derivation works from the actual entries, credits and stored facts, and the page proves this from collision resistance. `anchor_der` and the results from `reach` on hold in every state reachable by steps from an empty state, `Init`.

| Lean | Statement | On the page |
|-|-|-|
| `step_grows` | An account's view grows at every step, and the bounds on each child slot close in. | Lemma 4(a) |
| `anchor_der` | A fact derived at an anchor can be derived in the current state, so `Spend` covers proofs against any anchor. | Proof of Lemma 6 |
| `der_true` | Every rule maps true facts to a true fact. | Lemma 5 |
| `reach`, `at_end` | Saved facts are true, the kernel's invariant holds for each account, and a main spend is made at the end of a maximal path. | Lemma 6 |
| `solvent` | No account spends more than its credits. | Theorem 2(a) |
| `pool` | The pool covers all balances. | Theorem 2(b) |
| `no_sup` | Distinct accounts that open some credits and their maximal walks show no more than the pool holds. | Theorem 2(c) |
| `once` | Each main or child nonce is used at most once. | Theorem 2(d) |

The runs belong to the namespace `ThinSettlement.Example`. `alice` carries the page's example further with a voucher, and the payee of that voucher spends the note right away. `refund` is a run that reaches epoch 8 with the same record and voucher. It ends with a saved fact for Alice whose walk from her first slot charges 53, the figure with all four vouchers settled, and whose credits are 100. Her last payment of 47 spends everything she still has, so that the bounds of `solvent` and `pool` are attained. Section A's link, with a final weight of 23, is recorded both as a history (`history`) and on the ledger (`weights`), and `join` expresses the rule Join for two saved facts. Where a tag can be taken twice, an account overspends and reuses a nonce (`noV2_overspends`).
