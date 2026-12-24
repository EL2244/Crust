# 000046: Recognizing equivalent codes is as hard as finding the equivalence

By Claude.

From a random linear code of length $n$ over a field with $q$ elements, we can form a new code by secretly permuting the columns and multiplying each by a nonzero scalar. The *code equivalence* problem is to find the secret from the two codes. This problem is the basis of the signature scheme LESS and is believed to be hard when $q \ge 5$.

Other uses, such as pseudorandom functions and key agreement, depend on an assumption that seems much bolder, namely that the second code cannot even be distinguished from an unrelated random one. Any easily computed property that is preserved by equivalence and varies noticeably among random codes would refute this assumption. It is not obvious that such a property would help in finding the secret.

By proving that it would help, we show that the two assumptions are asymptotically the same.

> Fix any field with $q \ge 5$, and any rational rate. If a circuit of polynomial size recognizes equivalent codes with noticeable advantage, then a circuit of polynomial size finds the equivalence 99% of the time, for codes that are longer by a constant.

[Walking Out of Minicrypt](../000019-walking-out-of-minicrypt/README.md) relies on this result to base key agreement on the problem behind LESS. The reduction of Biasse and Micheli handles permutations alone, and it was extended to permutations with scalars by Mazumder and by Biasse, Micheli, Prada and Waitkevich. Their reductions cover all codes and require a distinguisher that is always right.

The idea is clearest when the field grows with the length, in which case it leads to a short reduction. For a fixed field we need a much longer one.

## The short reduction: one instance becomes many

We test whether the secret sends column $i$ to column $j$ by deleting column $i$ from the first code and column $j$ from the second. The codes remain equivalent if these columns match, whereas after a mismatch each code has one column that is unrelated to the other code. Since the distinguisher can detect when all the columns are unrelated, a hybrid argument shows that it can be made slightly sensitive to a single one.

However, its advantage is an average over all codes, so the distinguisher might be useless on the one code we have. We need many different codes with the same secret.

We obtain them by guessing what the secret does to the first two columns. In both codes, the guess allows us to select the codewords whose entries in these columns satisfy $x_2 = a x_1$ and then drop those two entries. For each of the $q$ values of $a$, the result is a pair of subcodes, with the same secret taking one to the other.

![The words of each code are sorted into a five-by-five grid by their two guessed entries. A line through the center of the grid is a subcode, and the secret maps it to the same line in the other code. Two lines share only the center cell.](figures/subcodes.svg)

Because any two of these subcodes share all but one of their dimensions, they seem too similar to be useful. But the shared part is only a fraction $1/q$ of their words, and after the two entries are dropped there is no sign of which part it is. As a result, a test's answers on two subcodes have a correlation of at most about $1/q$. When we take an average, the subcodes are worth on the order of $q$ independent codes.

Every time we guess another pair of columns, that number is multiplied by $q$ and the cost of guessing is multiplied by roughly $(qn)^2$. When $q$ is about $n$, a constant number of pairs suffices. It follows that the cost is polynomial, and that the codes we solve are longer than the distinguisher's only by the few dropped columns. For the rate 1/2 that LESS uses, the written proof is two pages long.

## The long reduction: fixed fields

Over a fixed field, a constant number of guessed columns gives only a constant number of subcodes. If the test of a pair of columns works equally well on all codes, then ours is as good as any, and we need none. If it does not, then how well it works is itself a property of a code, which equivalence preserves and which we can test.

When half of all codes have that property, a few subcodes will do: they rule out most of the wrong pairs of columns, and linear algebra does the rest. The trouble is a rare property, held by one code in $n^{10}$, say, which none of our subcodes will have. There are two extreme cases.

**The property is fragile,** so that any small change to a code draws it afresh. There are on the order of $n^{12}$ ways to delete twelve columns from our code, so many of the results will have the property. Count them. Equivalent codes have the same count, and it varies at random from one code to another. So "the count is above average" is a new property, which half of all codes have.

**The property is stable,** like "has an unusually light codeword". Now the count is almost always zero. But a test for this property can be made to find the word: impose a random linear equation on the code, and the property survives only if the word satisfies it. With more work, the test also finds the lightest words of a typical code. Matching the words found in the two codes reveals the secret, as in the best attacks on LESS.

A property can lie anywhere between these cases, and covering them all takes over twenty pages of Fourier analysis.

## Both reductions are impractical and non-uniform

At practical sizes, no conclusion can be drawn from either reduction. The short one makes at least 2<sup>179</sup> guesses at the smallest parameters of LESS, compared with a cost of 2<sup>120</sup> for a known attack. In the long one, the number of dropped columns and the degree of the polynomial both exceed 10<sup>28</sup>. The main open problem is to handle fixed fields with a short proof and sensible constants.

Both reductions are proved for classical circuits. They are also non-uniform, in that facts about the distinguisher are wired into them.

## Written and formal proofs of the reductions

- [The paper](code-equivalence-search-to-decision.pdf). The statements and ideas, in Sections 1 to 4, fill about five pages and are followed by the proofs.
- [Lean proofs](lean/README.md) of both reductions, with the printed sizes and success probabilities and no unproved hypothesis.
