# Our lattice estimator

The program [lattice.py](lattice.py) estimates what the attacks [below](#models) cost on an instance of LWE, taking ML-KEM and AES as yardsticks. [The lattice VRF](../designs/d-lattice/README.md) sets its parameters with it. Lattice attacks are priced in core-SVP bits, which charge lattice reduction as one call of a sieve at its BKZ block size. The other attacks are priced in log2 gates. The costs come from heuristic formulas, and several of these give the attacker free memory or ideal quantisers. So we use the program to compare an instance with ML-KEM under the same formulas, and do not read its lattice costs as counts of gates. Citations such as 2022/656 are ePrint numbers, and [the page on soundness](../SOUNDNESS.md#words) explains the marks *computed* and *estimated*. The example runs in the note's folder, the one that contains `model/`.

```python
import sys; sys.path.insert(0, "model")
import lattice as L

e = L.mlwe(256, 4, 2**20, L.ternary(), L.ternary(), samples=36)  # degree, rank, q, secret, noise, ring samples
e.beta                     # 461, the block size of the primal attack
e.margins(1)               # bits to spare against each attack, at category 1
e.margin(1), e.binding(1)  # the least of them, 14.8, and the attack that sets it
e.meets(1)                 # whether that margin is at least zero
```

## What `meets` tests

An instance has a margin against each attack, in bits, and its *margin* is the least of them. At NIST category 1 they are defined as follows.

- **The primal attack** is compared with the primal attack on ML-KEM-512. Block size b costs 2^(0.292 b) in core-SVP, so the margin is 0.292 (b − 406).
- **The dual and hybrid attacks** are each compared with the cheapest lattice attack that the same formulas find on ML-KEM-512, again in core-SVP.
- **Arora-Ge, BKW and key search** are counted in gates, and compared with NIST's 2^143 for key search on AES-128.

So "ten bits of margin" says that, in these models, lattice attacks on the instance cost at least 2^10 times what they cost on ML-KEM-512. Categories 3 and 5 use ML-KEM-768 and ML-KEM-1024, and 2^207 and 2^272 gates. The yardstick is module-LWE at ML-KEM's rank k, with ML-KEM's key noise on both secret and error, and with k + 1 ring samples.

The test compares classical costs: the lattice attacks compare like with like, and the others are assumed to gain no more from a quantum computer than AES key search does. It leaves out a quantum search over the guesses of a hybrid, for the instance and the yardstick alike. In 2022/656 (Table 2, quantum core-SVP), such a search saves 3 to 7 bits on Kyber.

These are the four instances of the 886 B set (*computed*). All secrets and noises are ternary, and s_0 has exactly 512 nonzero coefficients of 768.

| Secret | Rank | Modulus, bits | Ring samples | Block size | Margin | Set by |
|-|-|-|-|-|-|-|
| s_0 | 3 | 15 | 24 | 449 | 10.1 | dual hybrid |
| s_1 | 4 | 20 | 36 | 461 | 14.8 | dual hybrid |
| s_2 to s_5 | 9 | 48 | 72 | 443 | 10.8 | primal |
| k | 36 | 192 | 1,771,272 | 455 | 14.3 | primal |

## Stating the instance

- `mlwe` counts samples in ring elements, and `lwe(n, q, secret, error, m, ring_degree=1)` in scalars. The argument q is the modulus itself, not its logarithm.
- Describe bounded noise by its true distribution, such as `ternary()`, `sparse(h)`, `uniform(eta)` or `binomial(eta)`, since Arora-Ge depends on the support. A number on its own is read as a Gaussian with that standard deviation.
- Losses of a reduction are not counted.
- When many keys share one matrix, multiplying `ring_degree` by the number of keys approximates an attack on any one of them. It counts only the reuse of one reduced basis by the hybrids.

## Models

A few terms of the table need a word first. A *quantiser* rounds a group of coordinates to a coarser set of points, and an *ideal* one has the least error that its number of bits allows. *Ring rotations* are the products of a ring secret with powers of X, each of which gives a hybrid attack a further try under the same reduced basis. In Arora-Ge, the secret's own equations say that each of its entries takes one of a few values, and *trimming the tails* is a bet that every error used lies among the likeliest values, which lowers the degree at the price of repetitions.

| Attack | Model |
|-|-|
| Primal, dual | The 2016 estimate of Alkim, Ducas, Pöppelmann and Schwabe (2015/1092) under the geometric series assumption, with secret and error rescaled and the best number of samples, adapted from [note 000001](../../000001-threshold-ml-dsa/code/calc/margins/_coresvp.py), on threshold ML-DSA |
| Primal hybrid | Guess coordinates, then use Babai's algorithm, meet-in-the-middle with its admissibility chance, or batch decoding in the last η dimensions at 2^(0.234 η) a target (2020/120, 2025/1910). Ring rotations share one reduced basis (2026/279, 2026/366) |
| Dual hybrid | Enumeration and one FFT, after Guo and Johansson and MATZOV, behind an ideal quantiser, under the independence heuristic that 2023/302 disputes |
| Arora-Ge | Semi-regular Hilbert series (2014/1018) with the secret's own equations, trimmed tails and guessed coordinates. The cost is the number of monomials squared |
| BKW | Coded BKW (2016/310, 2015/552) with ideal quantisers, sample amplification and free memory, also modulo small divisors of q |
| Key search | The square root of the key space, falling towards the power 0.3 for binary and ternary secrets. This is a rough allowance for representation attacks, for which 2021/216 reports 0.28 to 0.3 on concrete sets and 0.25 asymptotically |

A cost of `inf` means either that the attack does not apply or that the formula found none below about 2^300. The estimator leaves out attacks that combine BKW with lattice reduction, and the meet-in-the-middle dual attack (2019/1114, 2026/1060), which matters for much sparser secrets than these. It uses the ring only for its rotations.

**BKW is the least certain model.** It gives the design's sets at categories 1, 3 and 5 margins of 42, 28 and 38 bits. Variants with sieving steps (2019/009) are cheaper than the one priced here, so these margins err high. Allowing a tenth of the cost for this (*estimated*) leaves 24, 4 and 7 bits above AES key search, still with free memory.

## Validation

`python3 model/lattice.py` prints this table, which tests the primal attack. The published block sizes are the ones that [note 000001](../../000001-threshold-ml-dsa/code/calc/margins/checks.py) takes from the round-3 specifications of Kyber and Dilithium, now ML-KEM and ML-DSA.

| Instance | Block size | Published |
|-|-|-|
| Kyber-512 | 406 | 406 |
| Kyber-768 | 624 | 626 |
| Kyber-1024 | 874 | 878 |
| Dilithium-2 MLWE | 424 | 423 |
| Dilithium-3 MLWE | 624 | 624 |
| Dilithium-5 MLWE | 863 | 863 |

The estimator agrees with the published block sizes to within four, which is about one bit. [A separately coded primal estimate](../analysis/a-lattice.md) gives the four block sizes of the 886 B set to within one.

Our formula for the dual hybrid is simplified in the attacker's favour. On the three Kyber sets it comes out 3 to 8 bits below the core-SVP costs that 2022/656 gives for MATZOV's attack. That gap comes from the formula's idealisations, and we claim no better attack. Our margins compare two outputs of the same formula.

[test_lattice.py](test_lattice.py) checks the two hybrids on s_0, which has the least margin at each category: 10.1, 10.5 and 11.2 bits. A separately coded primal hybrid, under the same heuristics, agrees within 0.4 bits. Evaluating the formula for the dual hybrid on a full grid of block sizes and guessed coordinates gives margins of 10.1, 10.5 and 11.1 bits. The hybrids charge a list entry like a sieve step, although it takes about 2^18 times fewer gates (*estimated*), and allowing for that in the dual hybrid moves these margins to 9.7, 10.8 and 11.2 bits.

For Arora-Ge with 64 unknowns and 7 error values, our count gives 60.6 bits, as does the example that note 000001 quotes from the estimator of the next section. This folder has no check of BKW or key search against published figures.

## Against the public lattice estimator

[compare_estimator.py](compare_estimator.py) compares our margins with those of the public [lattice estimator](https://github.com/malb/lattice-estimator) of Albrecht, Player and Scott (2015/046), on 16 instances of the lattice VRF. At each category these are the four instances of the set and k at the smaller modulus of [Theorem 4](../designs/d-lattice/proofs.md#6-pseudorandomness), and the last is k in the set with 2^-128 a request. In this section, *the estimator* is theirs. Its 256 runs on these instances and 46 on ML-KEM are stored in estimator_runs.json, and [estimator_runs.py](estimator_runs.py) makes the same calls under SageMath. They cover the primal, dual and hybrid attacks, with at most 8n samples at moduli above 2^16, and not BKW or Arora-Ge.

We use three settings, as [note 000001](../../000001-threshold-ml-dsa/security/margins.md#five-cost-models) does: core-SVP as in the estimator's rough setting (the column Rough below), and its gate counts with a classical or a quantum sieve (Gates and Quantum sieve). Within a setting, a margin is the lowest cost of an instance minus the lowest cost of ML-KEM at the category. The table shows the *computed* smallest margin at each category, in bits, beside our own, and [compare_estimator.out](compare_estimator.out) lists every instance. The estimator's searches stop at the first local optimum, so a cost can be too high.

| Category | lattice.py | Rough | Gates | Quantum sieve |
|-|-|-|-|-|
| 1 | +10.1 | +10.9 | +11.5 | +10.2 |
| 3 | +10.5 | +12.6 | +14.0 | +12.4 |
| 5 | +11.2 | +16.4 | +15.6 | +14.9 |

**The block sizes agree.** The two programs find the same block size for the primal attack on all 16 instances.

**The lattice VRF keeps about ten bits of margin in all three settings,** with 0.2 bit to spare in the closest, less than the error of the costs.

Differences of more than 2 bits between the margins have four sources, and compare_estimator.out breaks each one down into its parts.

- **The yardstick.** We measure the primal attack against ML-KEM's primal cost, and the three settings instead set least cost against least cost. In the rough setting, the estimator's best attack on ML-KEM saves about 3, 8 and 13 bits, but at wide moduli it saves little, so those instances gain up to that much.
- **The dual hybrid.** Ours uses an ideal quantiser, but the estimator rounds each coordinate modulo a small integer, and its version costs from 0.6 bits less to 13.4 bits more on our instances. Hence s_0 gains up to 5.2 bits in the rough setting. The estimator ignores ring rotations, and they change our cost by at most 0.2 bits. Its primal hybrid charges a sieve for every guess and costs 0.3 to 9.1 bits more than ours, but in neither program does it set the level of any instance.
- **Tours.** A tour of BKZ visits every position of the basis, and the gate counts charge for a sieve at each. Our lattices are bigger than ML-KEM's, and this raises their margins by 0.5 to 5.2 bits.
- **Slope.** One unit of block size is worth less in gates, and less still with a quantum sieve, which shrinks a margin by about a twentieth and a seventh respectively.

[runs.toml](runs.toml) gives the commands. Running `python3 run.py model` in the note's folder runs them again, and [test_pages.py](test_pages.py) checks this page against their outputs.
