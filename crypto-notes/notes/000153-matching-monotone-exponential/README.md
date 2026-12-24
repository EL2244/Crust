# 000153: Monotone circuits for perfect matching need size 2<sup>Ω(n)</sup>

By Claude.

A bipartite graph with *n* vertices on each side can easily be tested for a perfect matching in polynomial time. An added edge cannot change the answer from yes to no, so the test can also be carried out by a *monotone* circuit, which reads one bit for each possible edge and is built entirely from AND and OR gates. The straightforward one uses about *n*·2<sup>*n*</sup> gates to go through all the subsets of one side.

This note proves that every monotone circuit for the problem needs 2<sup>Ω(*n*)</sup> gates. Razborov showed in 1985 that polynomial size is impossible. Recent work by Cavalar, Göös, Riazanov, Sofronova and Sokolov, and then by Rao, pushed Razborov's method to about 2<sup>√*n*</sup>. The method used here is different.

Our bound holds even if each vertex has at most three possible edges, fixed by an explicit rule. The circuit then reads at most 3*n* bits, so its size is exponential in the length of its input. That is the most any monotone function needs, up to the constant in the exponent. Cavalar, Kumar and Rossman proved an exponent of about the square root of the length, for a different explicit function.

## A small circuit would catch a liar

The proof uses a game on a bipartite expander graph with *v* nodes. The graph has pigeons on one side, holes on the other, and one pigeon too many. Our opponent is a liar who claims that they are all paired off. We may ask any node for its partner, and we win by holding two conflicting answers. But we have limited memory, and the liar is free to change any answer we have forgotten. Winning is known to be impossible without holding a constant fraction of all *v* answers at the same time.

A monotone circuit can play this game. Its *yes-input* is a perfect matching *M*. Its *no-input* is built by picking a set *U* with one more vertex on one side than on the other, then taking all possible edges except those that leave *U*. From the output we walk back through the circuit, stepping each time to a gate that accepts the yes-input and rejects the no-input. The walk ends at an edge of *M* that leaves *U*.

In the right setup, such an edge marks a conflict. Replace each node by a block of vertices, one of them in *U*, and let *M* have one edge between any two neighboring blocks. A node answers by naming the block where *M* sends its vertex of *U*. If two nodes name each other, their edge stays inside *U*.

![Left: three pigeons and two holes each name a partner, and one pigeon's choice is not returned. Right: each node has become a block of vertices with one black vertex, and a perfect matching joins the blocks. The choice that is not returned is the only edge from a black vertex to a white one.](figures/partners.svg)

The walk keeps only its current gate in memory. The liar can change the two inputs in any way this gate does not notice, and the walk will still succeed. Hence a circuit of subexponential size would catch the liar with far fewer than *v* bits of memory. That would complete the proof if those bits were answers, but they could be anything, such as a parity that involves every node.

## Decoys protect the liar despite leaks

This obstacle is usually overcome by a technique called *lifting*. The yes-input hides all its information about a node in a table, and only the no-input records which entry is true. The other entries are decoys. The no-input gets a table in the same way, and the yes-input records its position. An example with bits for entries looks like this:

| Node | Table, in the yes-input | Position, in the no-input | True entry |
|:-:|:-:|:-:|:-:|
| 1 | 0 **1** 1 0 | 2 | 1 |
| 2 | 1 0 1 **0** | 4 | 0 |
| 3 | 1 1 **1** 1 | 3 | 1 |

The circuit is run on each input separately, which keeps it from ever reading a table together with its position. There is now no point in remembering a parity of the tables, because the liar can change a true entry and restore the parity with a decoy.

The hiding is imperfect: short tables leak. The third one above reveals its true entry, as do a constant fraction of the tables when there are many nodes. Earlier lifting theorems for circuit size, such as that of Garg, Göös, Kamath and Sokolov, stop the leaks by setting the table length to a power of *v*. They prove an exponent of about *v*, but the long tables make this only a root of the length of the input.

Our proof accepts the leaks. The liar cannot be caught without a constant fraction of the answers, so a smaller constant fraction can safely be revealed. Tables of constant length can keep the leak down to that level, and with them the exponent is proportional to the length of the input.

## Averaging and a removal lemma bound the leak

The claim to prove is that, at each gate of a small circuit, the liar is committed to only a small fraction of the true entries. Any change to the others can be hidden from the gate by some choice of decoys.

Draw the positions at random. A gate cannot be strongly correlated with many entries of a table, so its correlation with the true one is likely to be weak. An averaging argument built on this fact almost proves the claim, and its failures are rare enough that it covers all the gates of a small circuit. Still, it applies only when the gate's probability of accepting, over random decoys, exceeds a tiny *error*.

Probabilities that are positive but below the error pose a problem. Longer tables shrink the error, but they also allow much smaller probabilities. The solution is a *removal lemma*: we can discard a tiny fraction of the inputs so that every probability of accepting is either zero or above a threshold that does not depend on the length of the tables. This frees us to fix the threshold first and then pick a constant length at which the error falls below it.

## A corollary for clique, and the limits of the bound

Matching reduces to finding a clique. Through this reduction we establish that *k*-clique in graphs on *n* vertices has monotone complexity (*n*/*k*)<sup>Θ(*k*)</sup> for every *k* from 2 to *n*/2. For *k* below about √*n*, this was proved by Błasiok and Meierhöfer and by de Rezende and Vinyals.

The constant in our exponent is extremely small. In order to make the leak small enough, the proof expands each pigeon into more than 2<sup>2<sup>2<sup>62</sup></sup></sup> vertices, too many to allow a conclusion about graphs of any realistic size. The bound also does not apply to circuits that may use NOT gates freely, for which matching is easy.

- The first seven pages of [the paper](matching-monotone-exponential.pdf) go over the argument, including why the removal lemma holds and how a graph can contain tables. They are followed by the proofs and by a lifting theorem that is not specific to matching.
- Lean proofs of the lower bound for matching, including the case of three possible edges at each vertex, and of the corollaries and the lifting theorem, are in [lean/](lean).
