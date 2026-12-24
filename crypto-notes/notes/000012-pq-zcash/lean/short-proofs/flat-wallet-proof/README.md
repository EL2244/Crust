# Lean for the flat wallet proof

The files in this folder accompany [Halving a hash-based wallet proof without recursion](../../../notes/short-proofs/flat-wallet-proof.md). In them, the flat proof is an interactive oracle proof whose challenges are uniform and whose prover is classical. Hashes as oracles, Merkle trees, salts, the transcript hash and the decoder are outside the model. The extractor takes any $a$ columns that agree, along with any nonzero solution of a linear system over those columns. It is a function, and the model does not track its running time.

## The one-tree proof

| On the page | Theorem | Scope |
| --- | --- | --- |
| Theorem 1 | `sharp_bound_iid`; `twoCoins` for samples from disjoint classes | Larger constants, and final claims in a finite commutative $F$-algebra. The first needs $D'\le D$. The conclusion is called `PinOK` |
| Lemma 2, Corollary 3 | `rbr_knowledge_form`, `rbr_knowledge_fold` | Given `PinOK`, the error of the positions, `Gen` for the folding points, and sound rounds before the fold (`hmid`). The first also takes the error of $\zeta$ as given, and the second derives it from a correct form |
| Theorem 7, soundness | `walletSound_parts`, `top_iid` | For any four gate tables with glue rows. The first is given `PinOK`, the second a numerical certificate `CertI` for it |
| Theorem 7, completeness | `fl_complete`, `plays` | On challenges that V does not refuse; on Good, for the masked prover |
| Theorem 8 | `simulates`, `wi` | For fixed challenges in Good |
| The $\chi^2$ step of Corollary 16(a) | `coset_chi` | For any function in place of the hash |

The simulator `Lo.sim` is given the statement and the challenges. It samples the padded elements uniformly, sets the data rows to zero, picks a row $R$ for which the check on $h$ succeeds, and adds the honest masks. The Lean version of Good puts no cap on nonces and omits the tests that are needed only for the encoding.

If a challenge is refused, the run stops and V does not accept. According to `fl_refusals`, the only things V refuses after the samples are a $\zeta$ in $L$ and a zero in an $\mathsf{H}$ round, no matter what P sends. The remaining parts of Good are bounded by `distinct_bad`, `unit_bad`, `gcd_bad` and `gcd_95`.

**Shapes.** `sr_sound` lifts round-by-round soundness to soundness against a prover that is allowed to revisit earlier states. `FlatWalletRowShapes` instantiates this for 34 shapes, among them `flat_j9_q12_p201`, the shape of the test circuit. Each theorem bounds the number of rows. [A script](../../../code/short-proofs/flat-wallet-proof/lean_shapes.py) checks that every shape listed for the one-tree prototype, with its rows and grinding, meets the numerical hypotheses of one of them; 14 of the 34 serve there. If every round is ground as specified on the page, the probability that a prover making $t$ moves is accepted while the extractor finds no witness is at most $t2^{-132}$. Every hypothesis about the test is discharged, because the kernel evaluates `CertI`, with the larger constants, in a separate file per shape (`FlatShapeNineteen.lean`, for instance). The tables those evaluations rely on are printed by the scripts in `tools`, which do not have to be trusted. The scripts' list of shapes also covers the two block-proof folders built on top of this one.

**Instances.** The first two are sized like the test circuit. `running_example` meets the hypotheses of `flat_j9_q12_p201` with gate tables whose gates are all zero, and two statements. One has no witness. The other has one, and no bad sets within the errors can be chosen so that V rejects it off them. `good_exists` exhibits a layout with 221 pads, and challenges in Good for 201 samples and 12 columns, for a relation that every table satisfies. `sr_attains` confirms that revisiting earlier states does help, as $n$ moves against a single fair coin win with probability $1-2^{-n}$.

`ConcreteInstances.lean` fixes the fields $\mathrm{GF}(2^{32})\subset\mathrm{GF}(2^{128})$ and takes toy tables. For a table with one product gate, `flat_closed` applies `flat_j9_q12_p201` and `walletSound_hyps` meets the hypotheses of `walletSound_parts`; each statement has an array that is a witness and one that is not. `simulates_hyps` meets the hypotheses of `simulates`, `wi` and `plays` for a table that only asks two bits to agree.

## Three trees

In [the commit-first folder](../commit-first-block-proof), Theorems 10 and 11 appear as `named` and `tree_rbr_knowledge`, stated for the merged residue and for arbitrary weights on the symbols. The folder [`three-trees`](three-trees) supplies the tails of the first table (`opening_sound`) and evaluates the bounds at four shapes of Appendix A (`certified`, `grinding`). The resulting theorem is `three_trees`: after any rounds that leave a false claim on every array that is not a witness, the error per move is $2^{-132}$, once every round is ground by the bits that its error needs. For these shapes, `env_exists` shows that fields, bases and points exist, and `claim_sound` is the opening of a bare linear claim. The sumcheck with gates and bits is left unmodeled, as is zero knowledge with three trees.

## The layout checkers

`LayoutCheckers` defines Boolean tests on a layout and a circuit file, and proves what their passing implies. That the tests pass on the file at hand is a hypothesis, and no file that passes them is constructed in Lean. `RunCheckers.lean` executes the tests as compiled code; [these results](../../../code/short-proofs/flat-wallet-proof/lean_check.out) are its output. The tests use Lean's hash maps. The function `mixHash` of those maps is opaque, which means the theorems hold regardless of what it computes.

The relations alone are met, and refuted at a wrong public word, on two toy layouts with one gate and one product (`rel_small`, `relB_small`). At the sizes of the test circuit, every layout has a shape whose table is the one read off it (`layout_shape`, `table_shape`). On the first toy layout, such a shape has a statement with a witness and one without (`table_rel`).

- Lemmas 5 and 6, for section 4.1, come from `file_sound` and `file_zero`: starting from slots in $\mathsf{Rel}(x)$, the hints compute a witness for the file, with the real BLAKE3 compression. The tests involved are `leOk` and `gateOk`, plus `zeroOk` for $M_6=M_7=0$. `on_file` links them to Theorem 7, given a certificate `CertI` and one more test, `gw1`, that every product has a position and the check flags lie in their window.
- `le_complete` states the converse, with one additional test, `cpOk`. In Lean, the file's relation is silent on the outputs of any call with bit 56 off, so for those calls the page's block constraints enter as an assumption.
- `leB_sound` is the step from layout to file for section 4.2, and `admitC_file` is that step for three trees and for each file of a product. Neither includes the clause $M_6=M_7=0$.
- `on_iid`, `flB_onTab`, `admitC_ok` and `joined_ok` are restatements of these for the expanded table read by the ledger model, assuming the test `loads`.
- `cid_binds` and `cidC_binds` state that if two format digests are equal, then the 64-bit words of header, file and layout are equal, with words past the end read as zero, unless two different calls of the two chains share a digest. They assume headers of at most 32 and 48 words that record the file's length, files and layouts below $2^{32}$ bytes, and separators below 16. The comparison does not include the separator.

That Lean's relation is the one which the prototype's verifier checks is by inspection, and only for well-formed layouts. The test `gw2` lists conditions for section 4.1, which no proof uses: for example, the five operands of a gate may not read an output position or a bit that has no place, and the order of wires must be one-to-one.

## Results that other pages use

`layered_front_k`, `layered_front_t`, `layered_front_stag` and `inner_wrap` hold the Wrap and Compress proofs of [the page on short proofs](../../../notes/short-proofs/short-hash-proofs.md). They take the circuit and program as data and assume the conclusion of the test. `staggered_one` discharges that assumption for the staggered test. Five shapes are closed at $2^{-132}$ for each move, given at least the grinding that each theorem lists for its rounds (`wrapTab`, `compressTab`), namely `wrap448_top`, `wrap480_top`, `wrap528_top`, `oneSample_top` and `staggered_top`.

There are circuits containing layers of Keccak's form, for any invertible linear layer and round constants (`circ_ex`). At a live call of such a circuit, the checks that join the layers hold exactly when two stored states and the output are those after 9, 18 and 24 rounds, given stored copies of the two states with their round constants added (`circ_kec`). The copies have to be tied to the states: left free, they can be chosen to meet the checks for any three states (`keccak_front`). There is data for the back end too (`TS.ex`).

The instances below join such layers to a toy program with a single product, which does not read the calls' outputs, over $\mathrm{GF}(2^{32})\subset\mathrm{GF}(2^{128})$ and, for the back end of Compress, $\mathrm{GF}(2^{23})$. Those with a back end commit three states for each call and read the copies from the same bits.

- In `LayeredFrontInstances.lean`, the hypotheses of `layered_front` are met (`keccak_front`), and those of `layered_front_k` at dimension 448 (`keccak_format`), with a relation that holds on some inputs and fails on others. In `keccak_format` it forces the two later states of every call. `chi_standard` shows that the layers' $\chi$ is the step of FIPS 202 in [note 000014](../../../../000014-standards/). `compress_objects` gives the fields and the back end's data at both Compress shapes.
- In `ConcreteInstances.lean`, `wrap_closed` and `compress_closed` apply the theorems on the five shapes to 512 calls, and `inner_closed` applies `inner_wrap` to 256. Their relation forces the two later states of every call (`kec_rel`, and a clause of `inner_closed`) and, whatever the inputs, holds for some statement (`kec_witness`).

[The block proof over recursive back ends](../../../notes/short-proofs/recursive-backend-block-proof.md) draws on `KL.descent_rbr_sound` and `FG.layers_sound` for its layers. `K_top` and `G_top` extend these to the queries and grinding whenever a shape satisfies `Closed`, a property that `Sh.closed` obtains from numerical conditions on the shape (`Sh.ok`) and the conclusion of the test at its sizes (`CertT`, or `CertST` for the staggered test). `certT_of` and `SRow.cert` derive that conclusion from numerical checks on a row of parameters.

## Names

| In Lean | On the page |
| --- | --- |
| coin | challenge |
| pin, `p` | sample, their number $\ell$ |
| `κ` | the degree bound $d=k-1$ |
| `b`, `mu` | the number of components $\kappa$ |
| front end; back end | the sumcheck of steps 0 to 3; the fold and test of steps 4 and 5 |
| cell; dump; cid; lane | slot; layout; format digest; separator |
