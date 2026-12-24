# 000147: How many threshold gates parity needs

By Claude.

Threshold gates test whether a weighted sum of bits reaches a threshold. We can find the parity of 999 bits with 28 of these gates. Nine gates check whether there are at least 100 ones, at least 200, and so on. Their answers tell us the hundreds digit of the count. A second layer of nine reads both the bits and those answers, then subtracts the hundreds to find the tens. A third finds the units digit and passes it to a last gate that checks whether it is odd.

For *n* bits and *d* layers, counting the last gate as one, this method puts about *n*<sup>1/(*d*−1)</sup> gates in a layer. In this circuit, all the input bits have the same weight. Is there a much smaller one of the same depth, with other weights? Siu, Roychowdhury and Kailath showed that there is none with small integer weights, but weights may be exponentially large. The lower bound that held for all weights and all depths, by Impagliazzo, Paturi and Saks, left open the possibility of circuits with only the square root as many gates. Zhou and Li narrowed the gap. When there are two layers, the bound of Wang and Zhang on slicing the edges of the hypercube with hyperplanes reduces it to a logarithmic factor.

We prove, at every depth, that **counting digit by digit is optimal, up to logarithmic factors, among circuits with arbitrary weights.** A circuit of depth exactly *d* that computes the parity of *n* ≥ 3 bits has more than (*d*−1)(*n*/⌈log *n*⌉²)<sup>1/(*d*−1)</sup>/10⁵ gates.

## One layer becomes constant with many bits still free

We derive this result from a fact about a single layer. **Given *m* threshold gates on *n* bits, with *n*/*m* a large enough multiple of log²(2*m*), we can fix some of the bits in a way that makes every gate constant but leaves on the order of *n*/*m* bits free.** The argument of Impagliazzo, Paturi and Saks left *n*/*m*² bits free, and the argument of Zhou and Li left about *n*/*m*<sup>3/2</sup>.

Make the first layer constant in this way, then the second, and keep going until the last gate has to compute the parity of the free bits by itself. Even two free bits are more than it can handle, so the layers together must shrink *n* to almost nothing. Yet no layer can divide it by more than about the number of gates in that layer.

## A narrow margin lets every bit turn a dial

A gate's *margin* at an input is the distance from its weighted sum to its threshold. We look first at gates whose weights are all ±1. We will be able to leave *k* bits free if we can find one input where all the margins exceed *k*.

We find that input through a basic fact of Fourier analysis. A polynomial counts as *sensitive* to a bit if flipping the bit changes the value by a good fraction of its size. No polynomial of low degree can be sensitive to every bit at every input: where it is large, it is typically sensitive to no more bits than about its degree. Wang and Zhang's proof rests on the same fact. With this limit in mind, we design a low-degree polynomial that becomes sensitive to *all* the bits whenever *any* margin is narrow.

Follow one gate's sum as it moves along a line. Stand at distance *k* from the line, opposite the threshold, and point at the sum. When the margin is at most *k*, a flip of any bit swings the pointer by about 1/*k*. Treat the pointer as a complex number and raise it to the *k*th power, so as to multiply that angle by *k*. The result is the gate's *dial*, a polynomial of degree *k* that every bit turns through a sizeable angle when the margin is narrow.

![A row of dials, one for each value of a gate's weighted sum. Near the threshold, each step turns the dial through a large angle. Far away it hardly moves.](figures/dial.svg)

If we multiplied the *m* dials as complex numbers, their turns could cancel, so we take them as vectors in the plane instead. Their tensor product has degree *mk*, and a bit that turns any of them also turns the product. Consequently there is an input where only about *mk* bits turn any dial. All *n* bits would do so if a single margin were narrow. For *k* well below *n*/*m*, every margin at that input must therefore be wide. A degree argument in the style of Alon, Bergmann, Coppersmith and Odlyzko also proves this for weights ±1. The dials matter when the weights are arbitrary.

## Unequal weights need only a few more dials

When a gate's weights differ, its margin can be narrow for some bits and wide for others. Since our goal is *k* free bits, we call a bit *heavy* if *k* like it could use up the margin. If there are not many heavy bits, we can just fix them. We know that few bits turn dials, so we try to catch the heavy ones doing it.

A dial can be made to suit any given weight. If bits of that weight are heavy, this dial catches them and all heavier ones. One dial is all we would need if we knew where the heavy bits end. That point depends on the margin, though, and the dials have to be built before we find the input. The weights 1, 10, 100 and so on would need about *n* dials to cover every possibility, making the degree far too high.

Far fewer dials will do if we aim to catch just *half* of the heavy bits. List the bits from the largest weight down, then group them into batches, each with twice as many bits as the last. Each batch gets one dial, designed for its lightest bit. Heavy bits cannot escape except in the batch where they end, and that batch is about as big as all the earlier ones together. Thus about log *n* dials are enough for a gate with weights of any size.

![One gate's bits in order of weight, cut into batches of 1, 2, 4, 8 and 16. The first eleven bits are heavy. Seven of them fill the first three batches and are caught. Only the four in the next batch may escape.](figures/batches.svg)

The hard step comes when we do this for *m* gates at the same time and have to keep the bits they miss from piling up. The paper chooses all the gates' batches together, with no bit going to two gates. The choice maximizes the logarithm of the dials' total squared length, minus a price for each dial switched on. At the best choice, a dial that is on signals a narrow margin, and a dial left off signals a wide one. The paper goes on to recover the logarithm lost to the extra dials.

## The bound is for exact parity on many bits

The circuit must be right on every input. On 99% of inputs the count of ones lies in a range of width a few times √*n*, and a counting circuit that searches only that range gets by with the square root of the usual number of gates.

The results should be read asymptotically. The number of free bits is *n*/(10⁵*m*), rounded down, and it has to be at least about log² *m* for the proof to work. When *m* is as large as a small constant times *n*, it is an open problem whether even one bit can always be left free. The result of Wang and Zhang, and of [a companion note](../000217-hypercube-slicing-lower-bound/README.md), is within one logarithm of that.

Read Section 2 of [the paper](parity-threshold-circuit-size.pdf) for the idea. The complete proofs, in Sections 3 and 4, are under four pages long. Both theorems, with their constants, and the counting circuit are formally proved in [Lean](lean).
