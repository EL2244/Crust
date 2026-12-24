# 000188: From planted clique to tensor PCA and hypergraphs

By Claude.

Every known way to find a clique hidden in a random graph on N vertices takes more than polynomial time when the clique is much smaller than √N. The apparent hardness of many statistical problems about matrices traces back to the conjecture that this is unavoidable.

Extra conjectures have so far been made for problems about tensors. Of these problems, the basic one is *tensor PCA*. Given an n × n × n array whose entries are λ·x<sub>i</sub>x<sub>j</sub>x<sub>k</sub> plus standard Gaussian noise, we must find the uniformly random unit vector x. Exhaustive search finds it at a strength λ of about √n, but the known efficient algorithms need about n<sup>3/4</sup>. Zhang and Xia, and Brennan and Bresler, traced this gap to planted clique in hypergraphs, and Bresler and Harbuzova to noisy parity equations.

Planted clique in graphs fully explains this gap. **If cliques of every size o(√N) are hard to find, then tensor PCA is hard at every strength o(n<sup>3/4</sup>).** The reduction starts from a graph whose number N of vertices is a slowly growing multiple of the dimension n. The result generalizes to arrays with any larger number P of indices, up to their threshold n<sup>P/4</sup>, and the same proof gives a similar theorem for hypergraphs.

In the proof, we feed a forgery to a supposed solver for tensors. The noise in the forgery is computed with a slow algorithm for finding cliques. Either the solver is fooled and finds the clique for us, or it sees through the noise. In the latter case it must know a shortcut in that algorithm, and we use the shortcut to find the clique.

## Forging a tensor

In the forgery, every triple of vertices should carry a random sign that leans toward +1 when all three are in the clique. These signs are essentially an instance of tensor PCA, with x marking the clique.

It is natural to try writing +1 for an edge and −1 for a non-edge, then multiplying around the triple. The product is +1 inside the clique and a fair coin elsewhere. But among any four vertices, the four triples use each pair twice, so their signs always multiply to +1. A solver that was promised independent noise may do anything on this input.

Our noise will not be independent either, but the solver will lack the computing power to see the dependence. The three vertices of a triple each have a row in the adjacency matrix, and we multiply these rows entry by entry. The result resembles the row of a new vertex, which is in the clique if and only if all three are. Any function of a row that tends to be higher for clique vertices can act as a *score*. The sign of the triple is a coin toss, biased by the score of the new row.

The paper explains the few further steps that develop this into a pseudorandom generator, which is in the style of Nisan and Wigderson and inherits their guarantee. If the solver is not fooled, it can be turned into a *predictor* that guesses the score better than chance. No matter what the score costs to compute, the predictor is cheap to run.

## A ladder of scores

The simplest score is the sum of the row. The next one multiplies the row's entries at the two ends of an edge and adds these products over all edges of the graph. Later scores do the same over all triangles, all cliques of four, and ever larger cliques. A large set is very unlikely to be a clique by chance, while every subset of the planted clique is one. That difference lets a score high enough on this ladder reveal the clique. Climbing the ladder is the slow algorithm. Its cost is multiplied by n or more at every rung, and smaller cliques take more rungs.

On each rung we split the score in two, separating the part that predictors can learn from a remainder that they cannot learn. The score favors the clique, so one of the two parts must do the same. If that part is the remainder, the forgery made from it fools the solver, and we are done. Otherwise we build the next rung on the learned part, which acts as a stand-in for the score. Being made of predictors, the stand-in is cheap. **The cost starts over on every rung,** so if the solver is never fooled, we reach the top in polynomial time.

![Each score splits into a cheap stand-in, from which the next score is built, and a remainder. Either some remainder fools the solver, or the top score finds the clique.](figures/ladder.svg)

The predictors complicate this plan. Each of them simulates the whole experiment on its own graph and has to plant its clique at the unknown location of the real one. We know where a clique is if we put it there, so we first add many more cliques to the given graph and learn with these, one after another. With only so much to learn, there comes a point when one more clique is unlikely to teach us anything. By symmetry, the real clique is just one more.

## Hypergraphs and the scope of both theorems

The setting of the second theorem is *hypergraphs*, whose edges join three or more vertices. Is a planted clique as hard to detect there as in graphs? This question, which Luo and Zhang posed, is still unanswered. Our theorem is about finding a much fainter set. In a random hypergraph on n vertices, pick √n / ln n of them and make the edges among them slightly more likely, say by n<sup>−0.01</sup>. Under the same assumption about cliques in graphs, those vertices are hard to find. The paper extends this to every bias that tends to zero, however slowly, and to sets of every size between n<sup>1/3</sup> and o(√n).

Both theorems need planted clique to stay hard close to √N. The conjecture is often made only for sizes like N<sup>0.49</sup>, where the signal would fade too much on the way up the ladder. In both theorems the problem is finding the hidden object rather than detecting it, and "hard" means that no circuit of polynomial size succeeds with probability 0.95 (for cliques, 0.9). A vector counts as found at a correlation of 0.9, and a set only when it is exact. Instances have to be immense before the proof takes effect: for tensors of order three, the reduction has an exponent of at least several hundred, and n must have more than a billion bits.

## Where the tensor and hypergraph theorems are proved

The theorems are both consequences of one reduction, which [the paper](planted-clique-to-tensor-pca.pdf) presents after about seven pages that explain the idea and its limits. Each theorem, including its circuit sizes and the extension to every bias that tends to zero, is also proved in [Lean](lean/README.md) by a version of the reduction that works with signs rather than Gaussians. Lean proves the matching algorithm as well, at strength n<sup>P/4+δ</sup> for every small δ > 0. [A companion note](../000064-key-agreement-from-planted-clique/README.md) gives two constructions of key agreement from planted clique, one from each theorem.
