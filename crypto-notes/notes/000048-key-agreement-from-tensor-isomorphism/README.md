# 000048: Key agreement from tensor isomorphism

By Claude.

A *tensor* is a stack of matrices, called its *slices*. We *mask* it by changing basis at random in all three directions, mixing the rows, the columns and the slices. [Ji, Qiao, Song and Yun](https://eprint.iacr.org/2019/687) proposed the post-quantum assumption that a masked copy of a random tensor looks unrelated to the original. After building signatures from it, they posed public-key encryption as an open problem. It is difficult because masks do not commute, so one cannot follow Diffie and Hellman. [Hhan, Morimae and Yamakawa](https://eprint.iacr.org/2022/1375) found a solution with quantum states as ciphertexts.

We show that two ordinary computers can agree on a secret key if the assumption holds for a range of shapes, and that the key stays hidden from quantum eavesdroppers if the assumption holds against them. Our protocol rests on the idea that one party, just by choosing among random options offered by the other, can steer a random tensor to one that is visibly special. Although the protocol runs in polynomial time, its size makes it completely impractical. When the tensors are binary and of side 256, one key bit requires 34 million messages and roughly 2<sup>108</sup> bytes.

## Key agreement from a ladder

Bob sends a masked tensor. Alice changes it in each of a few public ways and returns a list of the masked results. Bob chooses one of the changes and makes it himself to get his next tensor. A random tensor would remain random after any one of these changes. If Bob's choices nevertheless lead, step by step, down to a tensor that anyone can recognize under any mask, then we have a *ladder*.

[Walking Out of Minicrypt](../000019-walking-out-of-minicrypt/README.md) gets key agreement from a similar descent, a *staircase* of linear codes, and we adapt its method to ladders. Making a key takes many conversations, and in each of them both parties hide a choice. Alice sometimes replaces her lists with random junk. The replacement is undetectable at the top of the ladder, though anybody can detect it at the bottom. Bob computes his own way down and switches to junk at a random depth, except in occasional runs where he goes to the bottom and reads whether Alice sent junk. Just before switching he may pass back one of Alice's tensors, masked again, without an eavesdropper being able to tell whether this happened. He ends up with a guess of whether Alice sent junk, and Section 3 of our paper shows how this guess comes to be both slightly better than chance and unpredictable to the eavesdropper. Many such guesses combine into a key bit. This note builds the ladder of tensors.

## How to steer a tensor

The arithmetic is modulo 2. Starting with *n* random slices, Bob privately picks some of them and keeps track of their sum. The rank of this sum is unaffected by masks. He will reduce that rank to zero, at which point anyone can see that the slices are linearly dependent. Getting there requires three moves, each repairing the damage done by the one before.

**Lower the rank.** Alice does not know the first column of Bob's sum, but it lies in the span of the first columns of all the slices. By projecting that entire span away, she lowers the rank of his sum. In case that column was already zero, she offers the same for every other column. However, this move removes a column and *n* rows from each slice.

**Add a row.** Alice puts a row of zeros under every slice, with no effect on the rank of Bob's sum. Then she publicly mixes in *n* new slices with independent last rows. Since 2*n* random slices always have *n* independent combinations whose last row is zero, the result is as good as random. Columns are added in the same way. But there are now too many slices.

**Remove a slice.** Alice offers three ways to replace two slices *A* and *B* by one: keep *A*, keep *B*, or keep *A* + *B*. A random tensor remains random under each option. Bob preserves his sum by taking the one that appears in it, or any of them if neither slice appears. The options are all unbiased; his choice is the only source of bias.

![One pass. Bob's sum gains n rows of zeros, is projected to a smaller matrix of lower rank, and gains a column of zeros that restores its size.](figures/pass.svg)

A *pass* first adds the *n* rows it will need, then lowers the rank and restores the column. As a result, it returns to the original shape with the rank lower by at least one. At about *n*<sup>2</sup> choices per pass, the ladder has about *n*<sup>3</sup> steps in total. The tensors near the bottom are far from random, but the proof does not assume anything about them, as it applies the assumption only to uniformly random tensors.

## Caveats about shapes, field size and attacks

Whereas the authors of the assumption recommend cubes over a large prime field, we use less cautious parameters. The parties send tensors of roughly *n*<sup>2</sup> shapes, with sides between *n* and 2*n*, and we prove that an attack on any one shape breaks the protocol. Because Alice's lists grow with the field, we must also keep the field small.

At these parameters, the best attacks known to us require exponential time. By heuristic estimates, a birthday search takes about *q*<sup>*n*/2</sup> classical steps over a field with *q* elements, and a test by linear algebra, described in the paper, takes about 2<sup>1.84*n*</sup>. The assumption would be false if low-rank combinations of matrices were easy to find (the MinRank problem), because some random tensors have one by chance and a mask preserves it. Under a different assumption, that a *planted* low-rank combination stays hidden, [Chatterjee, Mu and Vasudevan](https://eprint.iacr.org/2025/1833) and [Debris-Alazard, Gaborit, Neveu and Ruatta](https://eprint.iacr.org/2025/1879) obtain public-key encryption from random matrices.

The open problems are to work with cubes alone, to assume only that the mask is hard to find, and to shorten the exchange to two messages, which would make it public-key encryption.

## The paper, a small ladder in code and a formal proof

- [The paper](key-agreement-from-tensor-isomorphism.pdf). See Part I for an explanation of the key, the ladder and the attacks. Part II presents the protocol along with its proof, which allows for quantum eavesdroppers. It also constructs ladders from two related problems, the equivalence of codes and of spaces of quadratic or alternating forms.
- The [code](code) follows Bob down a small ladder and runs the experiments on the attacks.
- The theorems are formally proved in [lean](lean), for both classical and quantum eavesdroppers.
