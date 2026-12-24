# 000029: Public-key encryption from noisy 3-XOR at constant noise

By Claude.

Someone chooses a secret string of $n$ bits and writes down $n^{1.1}$ equations modulo 2 that it satisfies. Each equation involves three bits chosen at random, as in $x_4 + x_{17} + x_{60} = 1$. You are shown the list after each right side has been flipped with probability 1/4, and are asked to find the secret. This *noisy 3-XOR* problem, also called sparse LPN, has been studied for over twenty years, and the best known algorithms solve it in time about $\exp(n^{0.8})$.

**We prove that public-key encryption exists, on the assumption that this problem is hard.** If it is subexponentially hard, indistinguishability obfuscation exists as well. Earlier encryption schemes from this problem needed either a noise rate that tends to zero or a second assumption.

The theorem shows only that a scheme exists. That scheme runs in polynomial time, but the degree of the polynomial is a tower of exponentials. The main idea, on the other hand, is small and fits on this page. It removes almost all the noise without assuming anything more.

## Why the noise is in the way

Applebaum, Barak and Wigderson built encryption from these equations in the case where the noise is low. Their decryption key is a small set of equations whose left sides cancel. The right sides must then add up to zero, unless some were flipped. But even the smallest set that cancels has polynomially many members, and at constant noise the sum of that many right sides is so close to random that the key is useless.

The scheme in our companion note, [Three XORs](../000018-pke-from-three-xors/README.md), is designed differently. Its public key is a program that contains a symmetric key, scrambled with random masks. A hard problem is needed only to prove that the masks hide that key. The main ingredient of that proof is a *local generator*, meaning a long string that looks random although each of its bits is determined by a few bits of a short secret.

Noisy 3-XOR comes close to being a local generator. For almost all choices of the left sides, the right sides are believed to look random, and without the noise each would be determined by three secret bits. We show that the proof still works if the generator makes rare errors, but a quarter of the bits is far too many. This calls for a string that looks just as random and has almost no noise.

## Many secrets make the noise rare

Without changing the left sides of the equations, we draw many independent secrets. Every equation is paired with a coin that has sides 0 and 1 and is initially fair. Taking the secrets one at a time, we tilt each coin toward the *true value* of its left side under the current secret, with no noise.

The important choice is how far to tilt. Call the coin's less likely side the *underdog* (at the start, either side). We multiply the underdog's probability by 3/2 if the true value equals the underdog, and halve it otherwise. The table follows one coin:

| Secrets used | 0 | 1 | 2 | 3 | 4 | 5 |
|:-|:-:|:-:|:-:|:-:|:-:|:-:|
| True value under the latest secret | | 1 | 0 | 1 | 0 | 1 |
| Chance that the coin shows 0 | 50% | 25% | 38% | 19% | 28% | 14% |

Coins tossed right after the first secret would reproduce ordinary noisy 3-XOR. From then on a step up is as likely as a step down, since the true values are random. The net effect of one of each, however, is to multiply the probability by 3/4. The underdog is a gambler who stakes half of their money on every fair bet and is soon down to almost nothing. It may occasionally take the lead, but then the same fate awaits the other side. After $h$ secrets the underdog's probability is on average below $0.97^h$.

![The chance of showing 1 for the coins of twelve equations, as more secrets are used. All start at 1/2, wander, and settle close to 0 or to 1.](figures/coins.svg)

A [short program](code) simulates these coins and draws the figure.

At the end we toss every coin once and write down the tosses as our string. With $h$ proportional to $\log n$, all but a polynomially small fraction of the coins land on their likely side. The likely side of a given coin depends only on three positions, the same in every secret.

## Why the tosses still look random

Before the first secret, the coins are fair and their tosses are truly random. This reduces our task to showing that the effect of one more secret cannot be noticed.

Say someone could notice it. We are given right sides for the equations and asked to decide whether they are random bits or noisy values under an unknown secret. We draw the earlier secrets ourselves and compute the coins up to this step. Then every underdog plays double or nothing on the right side of its equation. If that bit equals the underdog, its probability $p$ becomes $2p$, and otherwise it becomes 0.

| The right side is | Chance of winning the bet | Overall chance of tossing the underdog |
|:-|:-:|:-:|
| a random bit | 1/2 | $p$ |
| noisy, and its true value equals the underdog | 3/4 | $3p/2$ |
| noisy, and its true value does not | 1/4 | $p/2$ |

Random bits do not change the coins. Noisy values tilt them exactly as our rule prescribes for the unknown secret. The ability to tell the tosses before this step from the tosses after it would therefore let us tell noisy 3-XOR from random. The noise is confined to this argument, where it appears for one secret at a time, and that keeps it from accumulating in the string. Kim removed noise with a chain of secrets in pseudorandom functions, and so did Ding, Jain and Komargodski in theirs, which are for LPN at low noise rates. Christ and Gunn sample a token in their watermark for language models by exactly this bet.

## Using the tosses as a local generator

Stacking the secrets puts a short word at each position. Our string looks random, and each of its bits is almost always a function of just three words. To lengthen the string, we replace each coin by a die that yields a whole word, then feed the output back in as new secrets. Each secret tilts the die as it tilted the coin: the faces other than the favorite are split into two teams, which play the underdog's part.

The technical part of [the paper](pke-from-noisy-3xor.pdf) shows that if the words are kept short, with only enough secrets to make errors rare rather than absent, this string can replace the local generator in Three XORs. It draws on noisy 3-XOR again for the other ingredients of that proof. Consequently, the encryption scheme cannot be broken without breaking noisy 3-XOR.

## Which noisy equations give encryption

On this page we assumed that the right sides look random. The hypothesis of the actual theorem is only that the secret is hard to *find*, for circuits of polynomial size, and its conclusion is a scheme for one bit that is secure against chosen-ciphertext attacks. The implication has been [checked in Lean](lean/README.md) from start to finish, including the part in Three XORs. So have the paper's extensions to quantum attackers, to longer equations, and to functions other than XOR.

The theorem holds at any constant noise rate below 1/2, and with $n^{1+\varepsilon}$ equations for any $\varepsilon > 0$, though the problem becomes easy at about $n^{1.5}$. Can encryption be based on just $O(n)$ equations at constant noise? Barak posed this question, and it has not yet been answered.
