# Lean proofs for the AES-256 proof signature

These files check the interactive proof behind [the AES-256 proof signature](../../../notes/signing/aes-proof-signature.md): that it is complete and knowledge sound round by round, that what the prover sends is uniform for every key, and that its circuit computes $`F(z)=\mathrm{AES}^{256}_z(c_0)\Vert\mathrm{AES}^{256}_z(c_1)`$. They also check Lemma 4, on the one-wayness of $F$.

The model is a public-coin protocol over a fixed family of committed columns, some of which may be erased, and it treats full runs only. It stops short of the signature: the hash, the Merkle tree, Fiat–Shamir, running times and the signing code lie outside it.

The statement to read first is `aes_proof` in `WholeProof`. For either parameter set it gives one list of constants, fixed before the statement, with four properties.

- For every statement and commitment, each round has error at most $2^{-128}$ after grinding.
- For every statement with no preimage, on the zero commitment, the error of the last round cannot be lowered to $2^{-129}$, even with every other error at $2^{-128}$.
- For every key and tape, some prover has the honest table accepted by the same verifier with probability at least $2^{-35}$, when no challenge is redrawn. That the messages of the honest prover are accepted is `join`.
- For every key, and challenges that depend only on earlier messages and have nonzero $\rho_i$, the honest run exists and Theorem 2(a) and (b) hold for it.

The second and third properties do not account for the cap on Merkle siblings, an extra test on the positions permitted by the first property. The constants are laid out as in the byte format. Their coefficients are proved to exist but are not given explicitly. `format_sound_all` in [the Lean for the second form](../aes-signature-residue-tail) proves soundness for any coefficients on the format's words that evaluate to the byte format's forms.

## The circuit and the fields

| Theorem | File | What it says |
|-|-|-|
| `gate` | `ConcreteFields` | Lemma 1: one product expresses inversion of a byte, including zero. |
| `fK_irr`, `fL_irr` | `ConcreteFields` | The polynomials that define the 64-bit and 128-bit fields are irreducible. |
| `pack_bij` | `Aes256Instance` | Packing eight bytes into a symbol is a bijection. |
| `points_inj` | `CantorPoints` | The evaluation points are distinct, for up to 4,096 positions. |
| `sat_key`, `key_sat` | `Aes256Circuit` | Satisfying wires yield a preimage of the statement, and every key has satisfying wires for its own image. |
| `aes256_rounds`, `fips256` | `Aes256Circuit` | AES-256 is that of FIPS 197 in [note 000014](../../../../000014-standards). It equals the rounds that the circuit follows, and gives the ciphertext of the standard's example. |
| `reference_wires` | `Aes256Permutation` | The public key and wires that [the reference code computes](../../../code/signing/aes-proof-signature/wires/wires.out) for one key satisfy the circuit and give back that key. |
| `no_pre` | `Aes256Permutation` | The zero statement has no preimage, since the two blocks differ. |
| `ow_prp` | `OneWayness` | Lemma 4 for one key, and any cipher with $M>4$ blocks and $M^2$ keys. |
| `ow_pk` | `Aes256Permutation` | The same for AES-256 and $F$. |

## Soundness and completeness

The protocol is stated for generic public *forms*, the affine maps of the committed symbols that give the sides of each gate. `Doomed p es` says that the start of the game `p` is doomed with the round errors `es`, and `Wins r p` that some prover wins with probability at least `r`.

| Theorem | File | What it says |
|-|-|-|
| `linearMapTwistedSplit` | `FormSplitting` | Lemma 2, for linear maps. |
| `test_count` | `DegreeTest` | Lemma 3, for Hankel matrices. |
| `rbr` | `ProofForm` | Theorem 1, given a bound on the probability that the opened positions fall inside a set of at most $d$. |
| `rbr_set` | `ProofForm` | `rbr` for a uniform set of $\ell$ positions, with the error in the table of Theorem 1. |
| `rbr_few` | `InterpolatingExtractor` | `rbr` for the page's extractor, which needs more than $d$ passing columns on rows of degree at most $d$. |
| `rbr_tuple` | `ProofForm` | `rbr` with that bound filled in for the byte format, which draws $\ell$ indices and requires distinct valid positions. |
| `ls_aes` | `Aes256Instance` | For the short and fast sets, after grinding, each round has error at most $2^{-128}$. This holds for any forms that evaluate to the AES gates (the hypothesis `Compiles`). |
| `complete` | `ProofForm` | Rows and masks of degree at most $d$ that satisfy the relation are accepted for all challenges, before grinding and with no test on the positions. |
| `complete_good` | `AcceptanceBounds` | With a test on the last challenge, they are accepted with at least the probability that it passes. |
| `one_instance` | `ByteFormatInstance` | Forms that meet `Compiles` exist with the byte format's layout, the statement changes only their constants, and the wires of every key satisfy the forms of its own statement on every tape. |

For a signature whose nonces are good, acceptance with grinding is `honest_all` in [the Lean for the second form](../aes-signature-residue-tail).

The protocol has 19 challenges. The lists in `ls_aes` have 20 entries, because the model sends the padded factors $`\hat{a}_\tau`$ in a round of their own, with no challenge.

## Simulation

The wires are fixed, and the probabilities are over the tape: pads, spares, masks and low coefficients. The first challenge $G$ is fixed, since no message comes before it. The simulator draws what is sent uniformly and computes the rest with `topV` and `colM`.

| Theorem | File | What it says |
|-|-|-|
| `sim` | `AdaptiveUniformity` | Theorem 2(a) and (b), for challenges that are any function of what is sent, given a run that is honest for the challenges it determines. The coefficient $j_0$ of $V$ is not sent, and $\mathrm{eq}(\rho,j_0)\ne 0$ is assumed. |
| `sim_S` | `Aes256TableLayout` | The same for the layout of the AES-256 instance, with any wires, when every $\rho_i$ is nonzero. |
| `run_unique` | `Causality` | If each challenge depends only on earlier messages, each tape has exactly one honest transcript. This supplies the run that `sim` assumes. |
| `join` | `ProverVerifierJoin` | Before grinding, the verifier of `rbr` accepts the prover of `sim` on any tape that satisfies the relation, if the last challenge passes the test on positions and $\mathrm{eq}(\rho,j_0)\ne 0$. All that it reads is sent, or follows from what is sent by `topV`, `colM` and the degree test's equation. |
| `no_wires` | `ByteFormatInstance` | The verifier's data, `topV` and `colM` do not depend on the wires. |

## Checks on the definitions

| Theorem | File | What it says |
|-|-|-|
| `Doomed.value_le` | `CountingBasics` | From a doomed state, a prover wins with probability at most the sum of the errors. |
| `last_tight` | `AcceptanceBounds` | On the zero commitment, when extraction fails there, a prover attains the error of the last round. |
| `Doomed.gr`, `Doomed.ungr` | `ProofForm`, `AcceptanceBounds` | Grinding $g$ bits divides a round's error by exactly $2^g$. |
| `Acc.not_doomed` | `AcceptanceBounds` | A game with an accepted transcript is not doomed with zero errors. |
| `extr_erased` | `AcceptanceBounds` | The extractor reads no erased column. |
| `causal_prev` | `Causality` | Challenges that are any functions of the messages just before them meet the hypothesis of `run_unique`. |
| `ls_aes_hyps`, `rel_at`, `acc_short`, `echo_hyps` | `ClosedInstance` | For each set, a fixed instance meets the hypotheses of `ls_aes`. Its relation holds on every honest table and on no table for the zero statement. At the short set, before grinding, its verifier accepts a transcript for every key and tape, and challenges that vary with the messages meet the hypotheses of `run_unique` and `sim_S`. |
| `columns_fix_key` | `WholeProof` | Any $d+1$ columns of an honest table determine the key. |
| `equal_weights_fail` | `WholeProof` | With equal weights on the pad row, $c'$, the messages of the column sumcheck and the sent top of $V$ are not jointly uniform. |

## Names

The sources mostly follow the letters of the byte format, in Section S1 of [the first supplement](../../../notes/signing/aes-proof-signature-hiding.md). A *coin* is a challenge, an *extra coefficient* is a spare, and `ls` is the signature's short name in code. The suffix `S` marks the AES-256 instance.

| Sources | Page |
|-|-|
| `B`, `K`, `LL` | $E$, $\Sigma$, $L$ |
| `q` | The statement $y$ |
| `tau`, `r` | $\beta$, $b_0$ |
| `eps` | $\hat{a}$ |
| `M0` | $M$ |
