# 000090: Which public-key designs get broken

By Claude.

The entries to NIST's post-quantum competition in 2017 included Rainbow and MQDSS. In both, the public key is a system of quadratic equations. MQDSS uses random equations, whereas those in Rainbow seem random but disguise an easily solved system. In 2022 Ward Beullens removed the disguise in a weekend on a laptop. Random equations are unaffected by the attack.

Cryptographers cite stories like this in support of the rule of thumb that structure is dangerous. To see how good the rule is, we counted breaks, drawing on Daniel Bernstein's careful collection of attacks on the 2017 entries. Across three competitions, **57% of the designs like Rainbow were broken, versus 7% of the designs like MQDSS.**

## Generic and special

We sorted designs by the instance they present to an attacker. A design is *generic* if this is an ordinary instance of a general problem, such as solving equations, decoding or LWE. It is *special* if the instance disguises an easy one (Rainbow, McEliece), comes with extra information about the secret (SIKE), or belongs to a problem invented for the scheme. Ring-LWE and its relatives count as generic; the data collected here are too limited to judge whether rings add risk.

We left the sorting to two language models, which saw short descriptions with the names omitted. Afterward we searched IACR ePrint for classical attacks. A design counts as *broken* if an attack runs in polynomial time or is practical for one of its parameter sets, whether or not the design was later repaired. It is *weakened* if it lost 30 bits of security or has a quasi-polynomial attack. Attacks through a repairable flaw in the protocol, even practical ones, are counted separately.

The figure shows all 125 first-round submissions to NIST's 2017 and 2023 competitions and Korea's 2022 competition.

![The 125 submissions by name, colored by outcome. Of 65 special ones, 37 are broken and 15 weakened. Of 60 generic ones, 4 are broken and 8 weakened.](figures/submissions.svg)

We repeated the process for 478 schemes and assumptions proposed on ePrint from 2005 to 2025, including many that have not received much attention. In this second sample we found breaks of 70 of the 292 special ones (24%) and 12 of the 186 generic ones (6%).

## Hindsight and other limits of the count

The gap is probably due in part to hindsight. The models recognized most of the schemes and often knew their fate. Apparently swayed by reputation, they called some well-known schemes generic while agreeing that their keys hide a trapdoor. If we overrule the models wherever they saw a trapdoor or extra information, the rates in the competitions become 45% and 10%.

Asked about the attacks of 2026, the models knew none, so that year comes close to a blind test, but an inconclusive one. The seven designs in our count that had fallen to new attacks by September were all special, although a model claimed to recall the fate of five of them. On the other hand, entries of both kinds were broken within days in a new Chinese competition, which is outside our count. [Saarinen and Ding](https://eprint.iacr.org/2026/3132) gather the findings on all its entries.

A further caveat is that the generic designs are not independent successes. Because more than half of those in the figure use lattices, their good record is mostly the record of a handful of well-studied problems. If one of these problems gives way, the schemes that use it all fail with it.

## Generic does not mean safe

While few generic submissions were broken, a third (20 of 60) had trouble if we include those that were weakened or had a flaw in the protocol around the problem. MQDSS is one of them. Its equations held, but a revised version used too few rounds in its signatures, making forgery 33 bits easier than claimed.

On this evidence, we advise using ordinary instances of a well-studied problem while still leaving a margin and proving the protocol. [ShannonKEM](../000021-shannonkem-from-random-codes/README.md) follows that advice for random codes.

## More on the designs and how we counted them

- [The paper](broken-pke-designs.pdf) examines the generic designs that failed and the limits of the count. It also documents our method.
- [code/designs.csv](code/designs.csv) lists every design with its outcome and a source. [The same folder](code) contains the models' answers that we use and the questions behind them, as well as a program that computes the counts.
- [lean](lean) recomputes the counts with a proof checker, taking the models' answers and the outcomes as given.
