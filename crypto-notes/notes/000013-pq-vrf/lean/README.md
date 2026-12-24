# The Lean development

In this folder we prove the security reductions of the note's designs, and tie the Rust code to the models. The folder holds 3,185 audited theorems in 3,451 Lean files and builds with Lean 4.34.1 and Mathlib.

The centre of the development is the [seven designs that the note recommends](../README.md#what-to-use).

- Three are VRFs for arbitrary inputs. The [AES-sum VRF](../designs/d-symmetric/README.md#4-the-aes-sum-vrf) adds two AES blocks, the [Ascon VRF](../designs/d-symmetric/README.md#3-the-ascon-vrf) keys the Ascon permutation in a new mode, and both prove each value with VOLE-in-the-head. The [lattice VRF](../designs/d-lattice/README.md) rests on module-LWE.
- Two use only a hash and serve *slots*, inputs that are numbered in advance: the [Merkle table](../designs/d-hash/README.md), which places a value for each slot in a Merkle tree, and the [spend-on-win lottery](../designs/d-hash/README.md#3-the-spend-on-win-lottery), whose tickets are links of a hash chain.
- The [Ascon ring VRF](../designs/d-ring/README.md) hides the owner's key in a list of public keys.
- [Ascon rotation](../designs/d-sys-transparency/README.md) moves the private labels under which a key transparency directory places its names to a new key.

**The reductions.** Concrete bounds show that models of these designs are unique, pseudorandom and correct, or have analogues of these properties. Where a bound needs an assumption, it comes with a named reduction to module-LWE, AES as a pseudorandom permutation (PRP), a game on the Ascon permutation or, for the tree of a directory, collisions of its hash. Some bounds keep the chance that an attacker names a public key or a value that two keys fit. Hashes are random oracles, and AES is ideal where a proof uses it in place of a hash, chiefly in its seed trees.

How far the bounds reach against quantum queries to the hash depends on the design. All bounds for the lattice VRF, the Merkle table and the lottery are quantum. Their models are *on bytes*, in that the keys, proofs and hash inputs are the strings of the specification or the crate. The Ascon ring VRF has such bounds too, but on a *typed* model, which is not written on those strings, and with losses in pseudorandomness, anonymity and unforgeability. The Ascon VRF, on bytes, and the AES-sum VRF, typed, are unique against quantum queries, but their quantum bounds on pseudorandomness are weak, or need a prover that no program runs. Those of Ascon rotation apply to *changed hashes*, that is, to a variant that hashes differently from the code.

The further forms on the designs' pages, and the optional [hedge with ECVRF](../designs/d-hybrid/README.md), have theorems of varying reach.

**The ties to Rust.** Six of the seven designs are implemented by five crates, and their shared primitives by a sixth. The AES-sum VRF runs in Python only, and has no crate and no tie. The tools Charon and Aeneas translate into Lean the *portable builds*, which leave out the backends with vector instructions. Theorems called *ties* prove that these translations compute their models. The ties extend most bounds to the code.

The hardness of the problems, real hashes, time and machine code [lie outside the theorems](#what-no-theorem-covers). [SOUNDNESS.md](../SOUNDNESS.md) lists the claims together with what they assume and trust. [The guide](GUIDE.md) states the main theorems of each folder in words, [PREMISES.md](PREMISES.md) lists the hypotheses and terms taken without proof, [CAPS.md](CAPS.md) gives the caps on loops and streams, [TIES.md](TIES.md) sets out the ties, and [LAWS.md](LAWS.md) records what they take as given.

## Where the parts come from

- **Written for this note.** The [games](Vrf/Core) for VRFs; an interface for [proof systems](Vrf/Nizk), together with [VOLE-in-the-head proofs](Vrf/Vole) and [Fiat–Shamir with aborts](Vrf/Aborts); further [lemmas on quantum queries](Vrf/Qrom); the [mathematics](Vrf/Math/README.md) of oracles, samplers, concentration and counting in rings; and models of the designs.
- **Imported.** Programs, oracles, quantum attackers, hybrid steps, polynomial rings and the programs of [the check](#how-to-check) come from [note 000001](../../000001-threshold-ml-dsa/lean/README.md), and binary fields and the layers of circuits for AES from [note 000006](../../000006-faest/lean/README.md). The ties use the Aeneas library and the models of Rust's library from note 000001.

The standards are those of [note 000014](../../000014-standards/README.md): SHA-256, SHAKE, AES, Ascon's permutation and LMS. Statements call them directly or through short adapters of types, some of which lie in notes 000001 and 000006. Some designs need more than the function, since proof systems evaluate rounds as polynomials or circuits, and games require schemes whose hashes are oracle calls. These wider forms are written out, with listed theorems stating that they compute the standard's functions, for example those on [Keccak](Vrf/Math/Keccak/Standard.lean "Vrf.Keccak.standard"), [Ascon](Vrf/Math/Ascon/Standard.lean "Vrf.Ascon.standard"), [AES](Vrf/Symmetric/Rows/Proof/AesSpec.lean "Vrf.Symmetric.Rows.Aes.standard") and [LMS](Vrf/Hash/Lms/Main.lean "Vrf.Hash.Lms.standard"). The hedge's [model](Vrf/Combiner/Statement.lean) writes the equations of ECVRF over an abstract group, and calls no standard.

## Of independent interest

Several parts are independent of any VRF and can be used on their own. [The index of the mathematics](Vrf/Math/README.md) lists most of them, with their sources. Citations such as 2018/904 are ePrint numbers.

- **Quantum queries.** One-way to hiding, following 2018/904, for [two games that differ in oracle answers](Vrf/Qrom/Damp.lean "Vrf.Qrom.Damp.main"), at a factor 2 + ln d for depth d, with a finder that holds both oracles; [keyed calls of ideal permutations](Vrf/Qrom/Keyed.lean "Vrf.Qrom.Keyed.rounds"), refining the resampling of 2021/1601; and the [database lemma](Vrf/Math/Database/Main.lean "Vrf.Database.sharpClaim") of Chung, Fehr, Huang and Liao (2020/1305), with a sharper constant.
- **Proof systems.** VOLE-in-the-head proofs modelled on FAEST, [sound against quantum queries](Vrf/Vole/Quantum/Main.lean "Vrf.Vole.leanQuantum") with 17-byte commitments and seed trees grown by a hash, at our parameters and provided that each challenge hashes the whole transcript; and [Fiat–Shamir with aborts](Vrf/Aborts/Main.lean "Vrf.Aborts.claim") at finite precision and against quantum queries, following 2023/245 and 2023/246.
- **Samplers.** [Gärtner's step](Vrf/Math/Edges/Main.lean "Vrf.Math.Edges.ends") (2024/2052), which walks a Gaussian state to wanted parities, and the [table sampler](Vrf/Math/TableGauss/Main.lean "Vrf.TableGauss.Main.precision") of discrete Gaussians, both at finite precision.
- **Classical theorems.** The [leftover hash lemma](Vrf/Math/Leftover/Main.lean "Vrf.Leftover.leftover"), [McDiarmid's inequality](Vrf/Math/Info/Tails.lean "Vrf.Math.Info.mcdiarmid"), [Dilworth's theorem](Vrf/Math/Chains/Main.lean "Vrf.Math.Chains.dilworth"), Patarin's [H-coefficient method](Vrf/Math/Ideal/Main.lean "Vrf.Ideal.hCoefficient") and the [learner of Barak and Mahmoody](Vrf/Math/Query/Learner.lean "Vrf.Bounds.learner_calls_le").
- **Tools.** [Real inequalities](Vrf/Math/Numeric/Reads.lean "Vrf.Numeric.le") that the kernel decides, a [bridge](ties/VrfRefine/Raw/Main.lean "VrfRefine.Raw.games") from typed oracles to one hash on strings, and [vrf-primitives](../code/primitives/README.md), a crate for SHAKE, AES, GF(2^128) and Ascon whose whole translation is tied to specifications.

## How a folder is laid out

Most folders of `Vrf` have the following parts. Large folders repeat them in subfolders.

| Part | What it holds | To be read? |
|-|-|-|
| `Statement.lean`, `Statement/`, and `Spec/` for the lattice VRF | the scheme, the games, the assumptions, the reductions and the claims, as definitions with comments | yes |
| `Main.lean` or `Main/`, and in some folders further files, such as `MainQuantum.lean` or `Top.lean` | one line for each proved claim, which names its proof | a glance |
| `TOPS.txt`, `THEOREMS.md` | the theorems that the check audits, each with a sentence, and the index made from them; some lie in `Witness/` or `Proof/` | a glance |
| `Witness/` | instances that meet the premises, honest runs that verify, broken schemes that lose, and *pins*, which fix the value of a game at small programs | to see that a claim has content |
| `Proof/` | the proofs, which Lean checks | only definitions that a statement reaches |

`ties/VrfRust` holds the translated crates, and `ties/VrfRefine` holds the ties. A claim counts as proved only if a `TOPS.txt` lists its theorem. The check of all folders fails if a statement file holds a claim that has no parameters, that no theorem proves, that no listed theorem reads and that no comment marks "Open:" or "Premise:". No comment has either mark.

## How a statement reads

- **Programs.** Parties, attackers, games and reductions are values of the type of programs in note 000001: trees that draw from distributions and make calls. A reduction is a definition that the statement names; most statements count its calls. Because running time is not counted, a term such as the advantage against module-LWE has content only at the reduction as written.
- **Games.** [Vrf/Core](Vrf/Core/Statement.lean) defines them for public proofs and for rings. It has the same games for *tags*, proofs that one verifier checks with a secret, and for committees that share a key, which only general laws and examples use. Some designs add further games. The games *under any key* (uniqueness, collisions, bias) read only the verifier, and in them the attacker makes every key. The games on honest parties show the attacker every answer in full, including refusals and any leakage that the scheme declares.
- **Quantum attackers.** They are those of [note 000001](../../000001-threshold-ml-dsa/lean/README.md#how-does-a-statement-read): oracle calls may be in superposition, and requests to honest parties are classical unless a statement says otherwise. Most bounds are written in the *work* W = (√c + 2√(qd))², for c classical queries and q quantum ones in d rounds. A quantum bound that ends at a hard problem needs a second claim, that the attacker joined with its reduction is a circuit with counted calls.
- **Ideal primitives.** Hashes are random oracles, and permutations and ciphers are ideal, where a statement says so. Distinct uses are independent oracles, except where the model hashes whole strings with a single oracle.
- **Ties.** A claim on code says what a translated call returns, under stated conditions, or when it panics. A game played with the code is an average over the tables of the oracle.

## What no theorem covers

- **Hardness.** None of the theorems bounds an advantage against a hard problem, or in a game that is assumed hard for the real Ascon or AES. Security levels come from [the lattice estimator](../model/lattice.md) and from [our attacks](../analysis/README.md), which lie outside Lean.
- **Sketches.** Results that the pages mark as sketched or estimated have no theorem, apart from steps that the guide names.
- **Real hashes.** No theorem passes from a random oracle to SHAKE or SHA-256, or from an ideal permutation or cipher to Ascon or AES.
- **Time, machine code and side channels,** other than the leakage that a game names. The development models no processor.
- **The C and Python programs.** The scripts in [run](run) compare some of the models with their vectors.

## What the proofs trust

- **Axioms.** Each of the 3,185 listed theorems assumes no axioms other than Lean's three (`propext`, `Classical.choice`, `Quot.sound`). None of them uses `sorry`, `native_decide` or `bv_decide`, or any definition of this tree that is opaque, partial or unsafe. SHAKE reaches some statements through [the seal of note 000001](../../000001-threshold-ml-dsa/lean/Common/Seal.lean), an opaque identity whose type fixes its value and which stops kernels from unfolding it.
- **Loops.** The models bound every loop that the schemes bound, as with the lattice prover's 4,096 attempts. In translated code, unbounded loops are written as least fixed points, and the claims state when they terminate. Other loops with no cap are [conditional laws](CAPS.md#outside-the-list). A loop whose cap no theorem prices would count as [fuel](CAPS.md), and no listed theorem reads one.
- **Premises.** A few theorems include a cited result, a computed fact or a property of Ascon's permutation as a named premise; [SOUNDNESS.md](../SOUNDNESS.md#premises) groups them.
- **The trusted base** is Lean with its three axioms, the checks and the statements. For the ties it also includes Charon, Aeneas and its library, the [translation script](ties/translate.py) with the translator of note 000001 that it runs, the models of Rust's library, the Rust compiler and [the code outside the translations](LAWS.md). These parts are listed in [SOUNDNESS.md](../SOUNDNESS.md#trusted-base).

## Mutants

If a proof's statement could be altered without anyone noticing, the proof would say little. The rows of [mutants.txt](mutants.txt), grouped by folder, record 307 small wrong changes to games, models, budgets, premises and claims. They include a game that is never won, a check dropped from a verifier, a budget set to 0 and a bound raised by 1. Every row names a theorem, listed or under a listed one, whose proof fails with the change in place. Most such theorems are pins. A pin spells out a definition or fixes its value at a small program. When a change weakens a proved claim, the named theorem spells that claim out a second time, and no longer follows from it.

The check `mutate` applies each change in a scratch folder and recompiles what lies between it and the named theorem. A failure shows that the proof breaks, not that the theorem is false. The rows are a sample that leaves some definitions uncovered, and no row covers `Vrf/Math`, `Vrf/Combiner` or the statements of the ties. If no pin restates a claim, the claim can be weakened without any proof failing, so its text has to be read.

## How to check

[REQUIREMENTS.md](../REQUIREMENTS.md) names the tools that are needed, among them the release of Lean 4.35.0, which ships the two other kernels. The commands below are run from this folder, with the other notes and `tools` where they belong. `../check.sh full` runs them on every folder, except `mutate`, which `../check.sh mutants` runs, and `--inhab`, whose time limits make its misses vary by machine.

```sh
lake exe cache get                                          # Mathlib's compiled files
bash ../../../tools/aeneas/get.sh                           # once: Aeneas's library, for the ties
./check.sh Vrf/Core                 # one folder and what it imports: lint, build, reading of the statements, index
./check.sh --ties VrfRefine/LatticeVrf  # the same for one tie
./check.sh --inhab Vrf/Core         # members of the types and instances of the premises
./check.sh --vectors                # the scripts of run/, and with --ties those of ties/test/
./check.sh --controls               # faults planted for these stages
kit="python3 ../../../tools/lean/check.py --part Vrf/Core"  # after a build; without --part, all folders and ties
$kit audit basis built lock
$kit replay
LEAN435=/tmp/lean-4.35.0-linux $kit kernels --slices --split-numerals
$kit mutate --sample 0 --strict
$kit show '*Vrf.Core.deltaHides'    # the definitions under a statement
```

The checks fall into two sets. This folder's `check.sh` tests that the statements mean what they seem to say. It calls [check.py](check/check.py), which runs the programs of [note 000001's check](../../000001-threshold-ml-dsa/lean/README.md#how-is-it-built-and-checked), whose page describes what they miss, and adds the index and [the search for instances](check/Inhab.lean). It leaves the lint of imported modules to the notes they come from, trusts anything that earlier runs left in `.lake`, and ends with a line that begins with PASS or FAIL unless its arguments are refused.

The second set, in [tools/lean](../../../tools/lean/README.md), is shared by all notes. It reads its claims from [claims.txt](claims.txt), which is built from the files `TOPS.txt`, one part per folder and tie.

| Check | What it shows here |
|-|-|
| `audit` | No declaration of this note, or of the modules that it imports from other notes, uses `sorry` or a further axiom. [basis.txt](basis.txt) lists the opaque constants under the theorems, except the seal, whose type fixes its value. |
| `basis` | basis.txt classes each recursion on a number under a statement. Loops whose cap [has no price](CAPS.md) count as fuel, and the check prints the theorems whose statements read them. |
| `built` | Each inductive type under a statement has a member that is built, or basis.txt says where one is found. |
| `lock` | Each listed theorem, with the definitions under it, has the hash in [claims.lock](claims.lock). |
| `replay` | Lean's kernel accepts the compiled modules of the notes again. |
| `kernels` | con-leche and nanoda, two kernels other than Lean's, accept every declaration with all that it rests on. |
| `mutate` | Each wrong change of a definition or statement in [mutants.txt](mutants.txt) makes the theorem fail that its row names. A sample of generated changes is tried too. [survivors.txt](survivors.txt) explains each change that is not refused. |

## What each folder proves

Every row names one headline theorem and links to the guide's section, which describes the design, links its page and states the bounds. Some bounds, those of headline theorems among them, are void long before 2^128 queries. *Queries* says whether the attacker's queries to the hash are quantum or classical. *Ends at* names the main problems or games at which the reductions end, and "none" means that no hard problem is needed. *Ideal or a premise* lists the main parts that the model treats as ideal or that the theorems take [without proof](PREMISES.md). *No theorem* lists parts of the design's page that Lean leaves out, under the names that the page gives them.

Some words recur. Theorems on Ascon end at games on the real permutation, and *ideal permutation for the figures* means that those games have numerical bounds only when the permutation is ideal. An attacker *names* a public key or a value with two keys if it outputs one that two secret keys fit, whether or not it knows them. A game is *committing* if it asks for a second key that fits a value, and *on hashed inputs* if its samples are taken at hashes of inputs, so that the attacker can hash many and ask only for those it likes.

In the first row, the *counterexample* shows that an owner who cannot prove two values can still bias one, if one-shot signatures (2020/107, 2025/486) exist. In the last, the *sums* of the [anchored directory](../designs/d-sys-transparency/README.md#4-the-anchored-directory) are sums of Ascon values, assumed to vanish seldom, and ELEKTRA (2024/107) is a key transparency system.

| Design or topic | Headline theorem | Queries | Ends at | Ideal or a premise | No theorem |
|-|-|-|-|-|-|
| [Quantum queries to the hash](GUIDE.md#quantum-queries-to-the-hash) | [`Normal.outerHash`](Vrf/Qrom/Normal.lean "Vrf.Qrom.Normal.outerHash") | quantum | none, or the function's game on hashed inputs; module-LWE on plain samples | random oracles, ideal permutations and ciphers; a one-shot signature for the counterexample | gate counts |
| [Ascon VRF](GUIDE.md#ascon-and-aes-sum-vrfs) | [`AnyKey.onBytes`](Vrf/Symmetric/AnyKey/Main.lean "Vrf.Symmetric.AnyKey.onBytes") | uniqueness quantum; pseudorandomness classical, quantum for hashed seed trees under [three rules for the prover](../designs/d-symmetric/proofs.md#hiding-under-three-rules-proved), and with a weak quantum bound for AES trees | games on Ascon's permutation; none for uniqueness, but a named public key with two secret keys in the 128-bit form | random oracles; AES in the proof as ideal ciphers; ideal permutation for the figures | corrupted owners; composition; attack costs; times |
| [AES-sum and AES-mode VRFs](GUIDE.md#ascon-and-aes-sum-vrfs) | [`Top.aesSum`](Vrf/Symmetric/Rows/Top.lean "Vrf.Symmetric.Rows.Top.aesSum") | uniqueness quantum; pseudorandomness classical, quantum for hashed seed trees under the three rules | AES-128 as a PRP, or games on the AES mode; a named public key with two secret keys | random oracles; ideal AES in AES trees; ideal cipher for the figures on the mode and on naming | many owners without a factor; corrupted owners; composition; uniqueness from collision resistance; attack costs; times |
| [Merkle table, chain tree and spend-on-win lottery](GUIDE.md#merkle-table-chain-tree-and-spend-on-win-lottery) | [`Secrecy.secrecy`](Vrf/Hash/Secrecy/Main.lean "Vrf.Hash.Secrecy.secrecy") | quantum; classical for some bounds on variants | no hard problem | random oracle; beacons hard to guess; the audited table's registrar | beacons hashed from tickets alone, wins under stolen keys, XMSS, the sketched ways to renew a key, categories 3 and 5, average sizes |
| [Lattice VRF](GUIDE.md#lattice-vrf) | [`Lattice.theorem4`](Vrf/Lattice/Main.lean "Vrf.Lattice.theorem4") | quantum | module-LWE (seven advantages); none for uniqueness | SHAKE as a random oracle | lattice estimates, timing, the sponge, corrupted owners, composition, the sets with 2 or 13 attempts |
| [Hedge with ECVRF](GUIDE.md#hedging-with-ecvrf) | [`Combiner.unique`](Vrf/Combiner/Main.lean "Vrf.Combiner.Main.unique") | uniqueness and bias quantum; pseudorandomness classical | the games of the two VRFs; collisions in the hash of the two keys | random oracles; an abstract group of prime order | the step from Diffie–Hellman; instances at our VRFs and at P-521; encodings; migration |
| [Ascon ring VRF](GUIDE.md#ascon-ring-vrf) | [`Ring.calledQuantum`](Vrf/Ring/Quantum/MainHeadline.lean "Vrf.Ring.calledQuantum") | quantum at 4,428 B, with a salt longer by 8 B for 2^64 proofs | committing and weak-PRF games on Ascon's mode, or a named value with two keys | random oracles; ideal AES in AES trees; ideal permutation for the figures | adaptive corruption; hosts; Ascon tree; stock masks, the slim proof and the shorter circuit of a proof by name |
| [Ascon rotation and the anchored directory](GUIDE.md#ascon-rotation-and-the-anchored-directory) | [`Bytes.theorem2`](Vrf/Transparency/Main/Bytes.lean "Vrf.Transparency.Bytes.theorem2") | classical on the crate's hashes; quantum for changed hashes | binding and weak-PRF games on Ascon's mode; AES as a PRP; collisions of the tree's hash | random oracles; ideal AES in AES trees; sums (anchored directory); ideal permutation for the figures | ELEKTRA's simulation by programming the cipher; adaptive hidden names; quantum extraction; lookups with the slim proof; bias |
