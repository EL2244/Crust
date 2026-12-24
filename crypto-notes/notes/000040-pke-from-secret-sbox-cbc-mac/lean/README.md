# The Lean proofs

These files prove that public-key encryption exists if it is hard to fit an S-box to random CBC-MAC tags, or to find a key for the three-layer cipher. If either is subexponentially hard, they prove that obfuscation exists too. They also prove the lower bound for tests of low degree, and the attacks that limit the two assumptions. The exponents are real numbers, as in the paper. The proofs use Lean 4.34.1 and Mathlib. No result from the literature is assumed: the general construction of *Three XORs and an AND Gate* is imported with its proof, including the scheme's running time.

## What to read

[Definitions](SecretSBoxes/Definitions.lean) has the MAC, the cipher and the assumptions, and [Statements](SecretSBoxes/Statements.lean) has the theorems. They rest on Mathlib and on the shared definitions of probability, circuits, polynomial time and encryption. The obfuscator of Definition 6.5 is `AlmostPerfectObfuscationExists`, five lines in [the definitions of *Three XORs*](../../000018-pke-from-three-xors/lean/ThreeXors/Paper/Definitions.lean). It reads a circuit as a list of gates, where the paper uses descriptions.

| In the paper | Statement | The proof starts in |
|-|-|-|
| Theorems 1.1 and 8.2 | `MacGivesPublicKeys`, `MacWorstCaseSuffices` | `Mac` |
| Cutting the chain (Section 2.2) | `TagIsASumOfProducts` | `Mac/CutTheChain` |
| The three attacks of Section 3.1 | `ChosenMessagesRevealTheSBox`, `ManySamplesRevealTheSBox`, `GuessingRevealsTheSBox` | `Attacks` |
| Theorem 3.1 | `LowDegreeTestsFail` | `LowDegree` |
| Theorems 4.1 and 9.2 | `CipherGivesPublicKeys`, `CipherWorstCaseSuffices` | `Cipher` |
| Equation (4.1) | `MiddleSBoxLinksTwoSums` | `Cipher/Middle` |
| Multiplying it out (Section 4.1) | `LinkIsASumOfProducts` | `Cipher/MultiplyOut` |
| The attack for ρ > (*K* + 1)/2 (Section 4.2) | `ManyPlaintextsRevealAKey` | `Cipher/Key` |
| Lemma 8.4 | `SamplesDetermineTheSBox` | `Mac/Uniqueness` |
| Lemma 9.11, first claim | `CodebookRevealsAKey` | `Cipher/Key` |

The Lean statements that give public keys, here and for the three other constructions below, do not say how large the message length *r* or the width *K* must be. So in effect they assume hardness for infinitely many *r* or *K*, and say nothing about any one value. The paper's proofs of Theorems 8.2 and 9.2 each fix a threshold, without computing it, and need hardness at only one value above it.

To follow the main proof, read `Requirements`, which states the two things that the scheme needs, and then `Mac`, which finds them in the chain. `Scheme` is Section 7 and turns them into public keys. The opening comment of each file explains its idea, and the paper's steps have these names.

| Step | For the MAC, in `Mac` | For the cipher, in `Cipher` |
|-|-|-|
| Samples are random examples (8.3, 9.8) | `samples_as_examples` | `samples_as_examples` |
| One distribution of keys is hard (equations (8.1), (9.1)) | `sbox_is_hidden` | `secret_is_hidden` |
| The sum of products (8.6, 9.4) | `secondWord_isSumOfProducts` | `TwoSums.isSumOfProducts` |
| It is hard to predict (8.5(a), 9.5(a)) | `sum_is_unpredictable` | `sum_is_unpredictable` |
| Circular security (8.5(b), 9.5(b)) | `labels_are_hard` | `labels_are_hard` |

The observation that any narrow state makes products is `sum_over_states`. Lemmas 7.2, 7.6 and 9.7 appear as `sum_of_copies`, `sums_supply` and `reconstruct_fails_rarely`. Lemma 9.10 is `recover_layer`, the second claim of Lemma 9.11 is `codebook_is_as_hard`, and Lemmas 10.1 and 10.2 are `abs_agreement_le` and `deviation_moments`.

`Mac/Sanity` and `Cipher/Sanity` test the definitions. The assumptions on finding an S-box or a key fail above the thresholds *r*/2 and (*K* + 1)/2, and Theorems 1.1 and 4.1 apply far below them, with MDS mixing that exists for all large *N*. An attacker who ignores the tags or the ciphertexts fails, and so does every circuit with *N* gates against the MAC. Theorem 3.1 needs both of its bounds: a test of degree 2 succeeds for ρ > *r*/2, and a test of degree *N* + 2 succeeds as soon as there are that many samples.

## Where the proofs differ from the paper's

- Lemmas 7.1, 7.2, 7.6 and 9.7 are proved in the form that the two puzzles use, not in general. The minimax argument is run for each puzzle, `sum_of_copies` is about the values of a function at uniform inputs, `sums_supply` gives (Shallow) and the lookup matrix from which (Pads) follows, and `reconstruct_fails_rarely` is the condition (Reconstruction).
- The samples give labels of any length, so `hint_problem_is_hard` does without the generator of Lemmas 7.4 and 7.7.
- Proposition 8.5(a) uses a union bound, not a majority. The bit is then less hard to predict, but still hard enough.
- Functions of two sums take the place of sample systems, and the cipher's labels need no random parities.
- Lemma 10.2 is proved for integer *p*. The matrix Hoeffding inequality replaces Bernstein's, and a crude form of Talagrand's inequality, with a short proof, replaces that of Klein and Rio.
- The paper finds the thresholds of its attacks by counting equations. Here we also prove that those equations suffice, with one birthday bound for both puzzles.

The losses in circuit size are shown to be powers of *N*, without the paper's exact exponents.

Some remarks are not formalized: the step from the one-bit scheme of Definition 6.5 to longer messages, the size of the constants, which parameters the schemes depend on, the weak variants (special S-boxes or matrices, a random function, two layers), and the estimate for guessing part of the cipher's key.

## Two Feistel networks and another MAC

The proof for the cipher starts from an equation in which a secret S-box reads a sum of lookups at public positions. It adapts to three other constructions that have such equations, which are not in the paper. [OtherConstructions/Statements](SecretSBoxes/OtherConstructions/Statements.lean) defines them and states their theorems. The argument is in the library [block-ciphers](../../000017-index-of-encryption-and-complexity-notes/lean/block-ciphers/README.md), on which nothing above depends. As in the paper, words have *w* bits, and the key is a list of tables with *N* = 2<sup>*w*</sup> entries.

- `feistel` has exactly three rounds, on two branches of *K* words. A round function applies S-boxes, an invertible matrix with invertible entries, and S-boxes again.
- `fourBranchFeistel` has exactly five rounds, on four such branches. A round function applies S-boxes and then any invertible matrix.
- `pmac` is shaped like PMAC. Its tag is *g*(*x*₀ + *S*₁(*x*₁) + ⋯ + *S*<sub>*K*</sub>(*x*<sub>*K*</sub>)), and its tables need not be permutations.

The attacker gets *N*<sup>ρ</sup> random samples, where *K* is again a huge constant and ρ ≥ *K*<sup>ε</sup>. It has to find an equivalent key for a network with public matrices, or to compute the whole codebook of the MAC, or of `feistel` with secret matrices. If for each efficient circuit there is a key on which it succeeds less than half the time, we get public-key encryption. If this holds up to size 2<sup>*N*<sup>δ</sup></sup>, we get obfuscation too.

These assumptions are not standard. The natural candidates have independent uniform tables, with unrelated MDS matrices in the networks and a tag of half a word in the MAC. Our only evidence for them is that they resist the following attacks when ρ is far below *K*. The attacks are not formalized. [OtherConstructions/Sanity](SecretSBoxes/OtherConstructions/Sanity.lean) tests the definitions: the networks are permutations and satisfy the equations that the argument starts from, the assumptions hold without samples, and any function is learned once the samples cover its inputs.

### Attacks on the networks

In `feistel`, follow the branch to which rounds 1 and 3 add their outputs. From plaintext to ciphertext, each of its words changes by

> *z* = *T*(*a*) + *U*(*b*),

where *T* and *U* are S-boxes, *a* is a sum of about *K* lookups at plaintext words, and *b* is such a sum at ciphertext words. With four branches, rounds 2 and 4 give the same equations if they share a matrix, which the attacker undoes.

Two samples that agree in *z* and in the words that *a* reads have the same *b*, and that is a linear equation in the table entries. Chosen plaintexts give such pairs easily, and random ones give enough for ρ > *K*/2 + 3, whatever the key. With fewer samples the attacker can guess part of each table in *a*, as in Section 4.2 of the paper. By a rough count the cost is exponential in *N*<sup>1 − ρ/*K*</sup>, which limits δ. With one round fewer there would be nothing to guess: only one sum would be left, equal to a secret function of one or two visible words, and that too is a linear equation.

These attacks do somewhat worse when rounds 2 and 4 have unrelated matrices. The attacker can still undo that of round 4, but each equation then involves all *K* of the sums *a*, which read two whole branches. So pairs break the assumption for ρ > *K* + 1. Guessing now covers the tables in *b* too, which turns ρ/*K* into ρ/(2*K*). If all the rounds have unrelated matrices, it takes two rounds fewer to leave nothing to guess.

The equation for *z* also shows that some components are weak for a small ρ, however large *K* is:

- If *T* = *U*, then one sample in *N* has *z* = 0, and gives the linear equation *a* = *b*. About *KN*² samples are enough, and round keys before the S-boxes only add a constant to the equation.
- If *T* and *U* are field inversion, then *za*²*b*² = *a*²*b* + *ab*². Squaring is linear, so this is a linear equation in about (*KN*)² products of entries.
- Sparse matrices, which `fourBranchFeistel` allows, make the sums short, so that a pair need only agree in a few words.
- Dense matrices can be weak too. If those of `feistel` just add the sum of a branch to a multiple of each word, then all *K* equations share the same two long sums. Three equations usually determine both, and involve only nine other words. So a pair need only agree in those nine.
- If the S-boxes are public, the attacker can try all round keys.

### Attacks on the MAC

Two messages that differ only in *x*₀ and one other word test whether those two changes cancel, and such tests reveal the tables. Chosen messages give these pairs at will, and random ones give enough for ρ > *K*/2 + 3. With fewer, each tag still gives a very noisy parity of *K* table entries. We expect spectral algorithms for such parities (Wein, El Alaoui and Moore, *The Kikuchi Hierarchy and Tensor PCA*) to take time exponential in about *N*<sup>1 − 2ρ/*K*</sup>.

The table *g* must lose a good deal of information. If it is a permutation, then a tag *y* says that the sum is *g*⁻¹(*y*), which is linear in the entries of *g*⁻¹ and the *S*<sub>*i*</sub>. More generally, if the preimages of *y* satisfy an equation of degree well below ρ, then putting the sum into it gives a linear equation in products of entries. This rules out a *g* of low degree, and one that drops fewer than about ρ log *w* bits. Short keys are weak here too, and so are affine *S*<sub>*i*</sub>, which a Fourier transform over all messages would find.

None of this bears on PMAC as it is used. There *N* is 2¹²⁸, and an attacker can neither collect that many tags nor write down a table.

To check these proofs, run `python3 check.py pke-from-secret-sbox-cbc-mac` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
