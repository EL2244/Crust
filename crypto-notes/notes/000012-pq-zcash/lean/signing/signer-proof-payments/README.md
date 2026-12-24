# One signer's proof per payment: Lean

The Lean for [the page of that name](../../../notes/signing/signer-proof-payments.md), whose Section 8 says how it bears on the results there. It has two halves. One goes from accepted blocks to supply integrity and spend authority, with the real hashes. The other bounds forgery and simulates key proofs, with the hash modeled as ideal. The circuits compute that hash, so the ideal bounds give no security level for the ledger.

## From blocks to the ledger

| Theorem | File | What it says |
|-|-|-|
| `uRows_sup` | `LedgerRules/SupplyReadsNoRow` | Supply integrity, with no hypothesis on key proofs |
| `recU_chainO` | `RecursiveGate/ChainAcceptedRecords` | Each spent honest note has $\max(1,t)$ seats with a key proof, each from a leaked key, an approval or a forgery |
| `uRows_all`, `uRows_one`, `uRows_euf` | `LedgerRules/ServiceFreeRows`, `DeviceExactCut`, `TheftOnBlake3` | Forms of the same conclusion that start from a tree of satisfying tables |
| `rideU_end`, `paidU_end` | `LedgerRules/RidingForm`, `PaidPoolForm` | Payments in the mempool, with the key proof riding or merged |
| `flow_full`, `single_full` | `RecursiveNode/MemberFlow` | The link's rules, on values, accept any quorum, and link a single device with no key proof |

The first four rows hold unless the hash calls that they list contain a collision, or a preimage of 0 or of the trapdoor's constant. The hashes are BLAKE3, SHA-256 and twelve-round Keccak. The program `LedgerRules.Safe.find` locates most breaks, while `KeyHit`, `LostC` and `LostP` say only that a break lies among listed values. Conclusions on chains hold for every large enough bound $R$ on the lookups in a note's history, and issuance is constant.

The hypotheses are these.

- A mechanical check of the parameters and the 15 circuits. It compares the constants in the key proof's fixed program with the network's hash constants, so the theorems that assume it apply to the test network only.
- The tables behind each accepted proof, and good logs of the hash calls in history proofs. `recU_chainO` and `uRows_all` ask the same of service proofs, and the others take their witnesses as given. Only `recU_chainO` fixes the verifier of proofs, and it reads the tables from a list of real hash calls that it assumes free of collisions.
- For the two mempool theorems, `GoodX`: accepted key proofs decode and are not forged, which `step_F` bounds only in the ideal model. In the theorems on chains a forgery is an outcome instead.
- For conclusions about approvals, every request is listed, and unleaked devices sign only after an approval.

`LedgerRules/Witnesses` has what is known to meet these hypotheses, and what the conclusions refuse. `tools/Node.lean` runs the validator as compiled code, and it [accepts](../../../code/signing/signer-proof-payments/prototype/checks.out) a chain of 106 blocks with real proofs and no proof of history. No chain with a payment is shown to meet all the hypotheses together.

| Theorem | What it says |
|-|-|
| `uTab_test`, `allU_test` | With one branch, on the test network of `forgery_pin` (`testNet_id`), the parameters pass, so the check follows from `rowU`, `svOk` and `gateU` on the circuit files. `tools/Check.lean` runs these three as compiled code |
| `svOk_pin` | `svOk` fixes a further hash constant, which the test network meets. It fails on two other networks and on another chain of this one, for all circuit files |
| `uTab_stamps`, `caps_test` | Every branch that passes the check caps a block at 32 stamps, and that of the test network caps a stamp at 4,095 groups. `tools/RowIsTest.lean` shows that the compiled check and validator use these parameters and this branch |
| `logs_good` | The empty log, which holds no proof, is good whenever the check passes |
| `Hon.SafeJ.refuses`, `EndD.refuses` | The conclusions on spend authority fail if a listed note is spent with fewer than $\max(1,t)$ key proofs. `EndD` allows for breaks, so the second theorem assumes that the calls it lists have none |
| `Hon.SafeS.refuses` | The conclusion on supply fails if the pool holds less than a listed unspent note |
| `theft_exists`, `inflation_exists`, `theft_refused` | Such chains exist. On one of them, which carries no proofs, `EndD` fails with the real hashes |

An empty log has no accepted key proof (`rrU_empty`), while the calls that Ver makes on a proof it accepts include one (`inst_ver`). `RecursiveNode/Blake3FlowTests` evaluates the relation of the link on honest flows and on attempted thefts.

## Key proofs with an ideal hash

These are in `SignerRow/`, and are for classical attackers. Keys and mask secrets are uniform, and a key proof counts as accepted when the attacker has made the verifier's calls itself.

| Theorem | File | What it says |
|-|-|-|
| `step_F` | `StatelessSecrets` | With a random function, an accepted key proof rarely fails to decode, or decodes to the secret of an unleaked device that was never asked to sign its message |
| `forgery_F`, `forgery_pin` | `ForgeryCollision` | So a forgery rarely decodes to anything but a collision with the device's own opening. The second is for the fixed format, whose check the kernel runs (`okD_pin`, which needs about 12 GB of memory) |
| `good_pin` | `ForgeryCollision` | `GoodX` holds on some log with an accepted key proof of the fixed format, made by a leaked device, so that its clause on unleaked devices is empty |
| `released_own` | `ReleasedRuns` | The decoder, which is defined by choice, returns the signer's own opening from a completed run, in any log with no collision |
| `leaky_loses`, `leak_forges` | `BrokenSigners` | The game of `forgery_pin` is lost by a signer that shows its key, and would be lost by any signer if leaked devices were not exempt |
| `step_M` | `ManyFormats` | A form for several formats |
| `step_C` | `IdealCipherStep` | A form with BLAKE3's block cipher ideal, queried in both directions |
| `step_K`, `step_KM` | `SeedDerivation`, `AccountsUnderSeed` | The same with keys derived from seeds by an ideal KMAC, and with several accounts per seed |
| `row_zk`, `row_zkC` | `RowZeroKnowledge`, `CipherZeroKnowledgeLemmas` | Key proofs on fresh noise can be simulated from $(f,u)$, with a random function or an ideal cipher |
| `row_indUC` | `CipherZeroKnowledge` | With an ideal cipher, telling real from dummy key proofs reduces to a test on the values $u$, which stay real hashes and which Lean does not bound. A request, noise included, has one mask secret on each side, so repeats get the same key proof. That secret is hidden, uniform and independent of the keys; the step from a derived $\mu$ to such a secret is on paper |
| `row_indU` | `CipherZeroKnowledge` | The same with a random function, when both sides draw fresh noise on every run. A dummy does not, and its bound is then trivial (`fixed_guess`) |
| `releases` | `DeviceReleases` | A device rarely refuses to sign |

`step_C`, `step_K`, `step_KM`, `row_zkC` and `row_indUC` assume at most $2^{131}$ queries. For the fixed format, `signer_pin_ok` shows that the signer meets the conditions on a device, and `step_at_row` is `step_K`. `indUC_pin` is `row_indUC` for that format at $2^{100}$ queries and $2^{30}$ requests, with about $2^{-88}$ added to the test on $u$. `budgets` shows that each game's budget allows every kind of move.

Where a round asks for $b$ zero bits, the device tries $2^{b+7}$ nonces and then takes the last answer. An answer with $b$ zero bits stays the same at larger counts (`srch_more` in `SignerRow/StepBounds.lean`).

The programs in `tools/` serve [the prototype](../../../code/signing/signer-proof-payments/prototype). They export the relations of the 15 circuits, run the mechanical check on their files, run the validator, and run the models of the signer and of Ver on the prototype's key proofs (`RunKeyProofs.lean`).

## Names

| In the Lean | On the page |
|-|-|
| row; record | A key proof; one that a circuit checks. In `LedgerRules/`, *rows* are often a circuit's constraints |
| `ask`, `tk`, `al`, `nu`, `se`, `dr`, label | $a$, $y$, $\alpha$, $\omega$, $\sigma$, $o$, the message $f$ |
| `rl`, `re` | The link and the merger |
| bundle, cell, place | Payment, group, seat |
| stamp | A list of payments with its proof |
| paid (of a member) | Inlined |
| press, permit | An approval, and what a device sends after one |
| shut | Of a key, unleaked; of a column, unopened |
| file; pin | A circuit's fixed data; the digest of the registry |
| lane | The transparent pool |
| slice | The BLAKE3 inputs that key proofs use |
| `GoodX`, `AllK` | The good events on logs of hash calls, for key proofs and for history proofs |
