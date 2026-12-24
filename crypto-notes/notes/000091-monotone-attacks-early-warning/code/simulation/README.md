# The splitting test on simulated decoders

splitting.rs is the splitting test for iterations of 2<sup>40.5</sup> steps, with the paper's parameters. In place of a real decoder it calls a stand-in that looks at the errors and survives each one with a fixed probability. The paper proves that this is the hardest kind of monotone decoder to follow to the last generation.

    rustc -O --edition 2021 splitting.rs && ./splitting

runs the test 100 times at each of six strengths, the last of which is Prange's algorithm. The output is in splitting.out. To test a real decoder, implement the trait `Decoder` for it.
