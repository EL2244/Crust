# What is hard to compute, and what is not

Proofs that a problem is hard are notoriously difficult because they must apply to every algorithm, whether or not anybody has thought of it. Many of these notes present such proofs, showing that a problem needs a large circuit, that a true statement has no short proof in a given system, or that a question has no algorithm to answer it. Other notes go the opposite way and find a better algorithm. Still others resolve conjectures in combinatorics and algebra.

The results are theoretical. An improvement to a bound often shows up only at astronomical sizes and is interesting for the idea behind it.

## Four to start with: logic gates, quantum lookups, constraints and spheres

**[Some easy problems need more than a linear number of logic gates](../000139-p-needs-superlinear-circuits/README.md) [000139].** Almost every function of *n* bits needs exponentially many gates. Even so, for a yes-or-no question that can be answered in polynomial time, the best lower bound stood near 3*n* for thirty years before recently passing 4*n*, and then 5*n* (note 000143 below). We give one for which no constant times *n* is enough, and its hard part is just to put a list in a given order. Daniel Weis and others noticed that OpenAI's work on matrix multiplication implies another bound of the same form, for a different problem. Being only slightly more than linear, the bound leaves P versus NP as open as ever.

**[For yes-or-no questions, an exponential quantum saving in lookups needs special inputs](../000140-aaronson-ambainis-proof/README.md) [000140].** A quantum algorithm can answer some yes-or-no questions with exponentially fewer looks at its input than a classical one needs, as happens when the input is promised to be periodic. On a typical input the saving is never exponential. This follows from the Aaronson–Ambainis conjecture, which we prove in about four pages. Turturean also proves it, with the same main steps.

**[One simple algorithm solves all the easy constraint problems](../000141-simple-tractable-csp-algorithm/README.md) [000141].** Bulatov and Zhuk proved that a constraint satisfaction problem over a finite set of values is either easy, like 2-SAT, or NP-complete, like 3-SAT. Their algorithms solve the easy side in polynomial time. The same problems can also be solved by repeatedly deleting the partial solutions that Gaussian elimination can refute. Though far too slow to use, this method leads to a short proof of their theorem. Peng and Wu also prove that it works, by another route.

**[No algorithm can recognize the four-dimensional sphere](../000142-four-sphere-recognition-undecidable/README.md) [000142].** Given a shape glued together from simple pieces, is it a sphere? Algorithms for this question exist up to dimension three and were known not to exist from dimension five on. We show that there is none in dimension four either, topologically or smoothly. MacManus and Vankov reach the topological answer by another route.

All four are also proved in Lean. So are the other notes, in full or for the most part, and the README in each `lean` folder says how far. Every note opens with a page that sets out its idea and states exactly what is proved.

## The other notes, by subject

### Circuit lower bounds

- Circuits of any depth: [5.23*n* gates by cutting the circuit in two](../000143-beyond-five-n-gates/README.md) [000143], [nearly 3*n*/2 AND gates when XORs are free](../000144-multiplicative-complexity-lower-bound/README.md) [000144] (also by Braulov et al.), and [superlinearly many wires when any gate is allowed](../000145-arbitrary-gates-superlinear-bound/README.md) [000145]
- Threshold gates: [inner product needs 2<sup>Ω(*n*<sup>1/12</sup>)</sup> in two layers](../000146-inner-product-depth-two-threshold/README.md) [000146], and [how many parity needs](../000147-parity-threshold-circuit-size/README.md) [000147]
- Constant depth: [Forrelation is hard even with counting modulo a prime](../000148-forrelation-not-in-ac0p/README.md) [000148], [inner product is hard even given XORs of its inputs](../000149-inner-product-not-in-ac0-parity/README.md) [000149] (also by Cao, Qi and Wang, by Williams, and by Kominers and Thaler), and [depth three beyond 2<sup>√*n*</sup>](../000150-depth-three-lower-bound/README.md) [000150], by the route of OpenAI, Chukhin, and Li and Zhong
- Formulas: [majority needs more than quadratic size](../000151-majority-superquadratic-formulas/README.md) [000151], and [depths do not always add when functions are composed](../000152-tight-krw-conjecture-false/README.md) [000152]
- Perfect matching is easy, but needs exponentially large [monotone circuits](../000153-matching-monotone-exponential/README.md) [000153] and [semidefinite programs](../000154-matching-no-small-sdp/README.md) [000154], the latter also proved by OpenAI
- [Past Nechiporuk's bound for acyclic nondeterministic branching programs](../000155-nondeterministic-bp-beyond-nechiporuk/README.md) [000155]
- [MA, a randomized version of NP, has no circuits of fixed polynomial size](../000156-ma-not-fixed-polynomial-size/README.md) [000156]
- Finding hard objects with an oracle: [rigid matrices with NP](../000157-rigid-matrices-np-oracle/README.md) [000157], and [a string that a circuit never outputs with Merlin–Arthur](../000158-range-avoidance-ma-oracle/README.md) [000158]
- [A barrier for rank methods against arithmetic circuits](../000159-rank-method-barrier/README.md) [000159]

### Time, memory and depth

- [A circuit of *t* gates can be rebuilt with depth about *t*<sup>3/4</sup>](../000160-circuit-size-to-depth/README.md) [000160], at exponential size
- [A function of logarithmic depth has much lower rank than a random one](../000161-shallow-functions-sums-of-products/README.md) [000161], as a sum of products whose factors each ignore one of polylogarithmically many blocks of the input
- [Time *t* with random access fits in memory about *t*<sup>2/3</sup>](../000162-ram-time-in-less-space/README.md) [000162], in exponential time
- With little memory, [SAT needs time *n*<sup>1.9</sup>](../000163-sat-time-space-lower-bound/README.md) [000163], and [a problem in P needs about *n* log *n* reads of its input](../000164-branching-program-time-space/README.md) [000164]
- [Nondeterministic linear time is more powerful than deterministic linear time](../000165-ram-nondeterministic-linear-time/README.md) [000165], even on a machine with random access to words
- [A short proof that two-way automata need exponentially many states to eliminate guessing](../000166-sakoda-sipser-one-way-liveness/README.md) [000166], following OpenAI's
- [Polynomial time without arbitrary choices cannot solve linear equations modulo a prime](../000167-choiceless-cannot-solve-equations/README.md) [000167], as OpenAI also shows modulo 3 and Sheshadri modulo 2
- [Finding the sink of an oriented cube](../000168-unique-sink-query-lower-bound/README.md) [000168], an abstraction of linear programming, takes superpolynomially many queries

### The length of proofs

Frege systems are propositional logic as textbooks teach it. Resolution, the system behind SAT solvers, is much weaker.

- [A lower bound just above quadratic for Frege proofs](../000169-frege-superquadratic-lower-bound/README.md) [000169] whose only connectives are AND, OR, NOT and IMPLIES
- Frege proofs of bounded depth are long for [the pigeonhole principle, even with counting modulo a prime](../000170-frege-mod-p-pigeonhole/README.md) [000170], for [random formulas with clauses of logarithmic width](../000171-random-cnf-bounded-depth-frege/README.md) [000171] and for [the statement that a given function needs superpolynomial circuits](../000172-circuit-bounds-hard-in-frege/README.md) [000172]
- In the sequent calculus, [one more level of depth can shorten a proof exponentially](../000173-frege-depth-hierarchy/README.md) [000173]
- Resolution with XORs [needs long proofs for random formulas, even dense ones](../000174-random-3cnf-hard-for-res-parity/README.md) [000174] (for sparse ones, also by Pang and by Alekseev et al.) and [has quasipolynomial interpolation](../000175-res-parity-interpolation/README.md) [000175]
- In integer programming, [Lovász–Schrijver proofs can need exponential length](../000176-lovasz-schrijver-exponential-length/README.md) [000176] (also by Sheshadri), and [short cutting planes proofs can need large coefficients](../000177-cutting-planes-need-large-coefficients/README.md) [000177]

### Algorithms

- [Graph isomorphism in time *n*<sup>O(log *n*)</sup>](../000178-graph-isomorphism-n-log-n/README.md) [000178], a bound that Hajiaghayi and JafariRaviz also reach
- [Conjugacy of braids in polynomial time](../000179-braid-conjugacy-polynomial-time/README.md) [000179], while [for maps of surfaces it is as hard as graph isomorphism](../000180-mapping-class-conjugacy-gi-equivalent/README.md) [000180]
- [Conjugacy of shifts of finite type is decidable](../000181-shift-conjugacy-decidable/README.md) [000181]
- [Deterministic factoring of polynomials over finite fields in almost polynomial time](../000182-polynomial-factoring-under-grh/README.md) [000182], under the generalized Riemann hypothesis; by other methods, OpenAI announces polynomial time given small auxiliary primes, and Tang extends this from prime fields to all finite fields
- [Counting cliques of size 6, 9, 12, … slightly faster than by one matrix product](../000183-clique-counting-beats-matrix-product/README.md) [000183], unless the exponent of matrix multiplication is 2 (OpenAI has announced 9/4); Vassilevska Williams and Zamir beat the product at size 9 and all large sizes, whatever the exponent

### Hardness by reduction

- [A short proof of the PCP theorem](../000184-pcp-by-determinants/README.md) [000184], by determinants
- It is NP-hard to [approximate Minimum Bisection arbitrarily well](../000185-minimum-bisection-no-ptas/README.md) [000185] (Bonnet, building on work of OpenAI, rules out every constant factor) and, under randomized reductions, to [decode within half the minimum distance](../000186-decoding-np-hard/README.md) [000186] (also by Kudria and Luo)
- [Random 3SUM keeps part of the hardness of the worst case](../000187-3sum-worst-to-average/README.md) [000187]
- [Tensor PCA is hard if planted cliques of every size o(√*N*) are hard to find](../000188-planted-clique-to-tensor-pca/README.md) [000188]

### Questions with no algorithm

- [Is a group with two relations trivial?](../000189-two-relators-undecidable/README.md) [000189] (also answered by MacManus and Vankov)
- [Is a word in a given subgroup](../000190-one-relator-membership-undecidable/README.md) [000190] of a group with one relation, or of the braids on four strands? The case of the braids can also be deduced from a theorem of Kazachkov.
- [Is some product of given 2×2 integer matrices zero?](../000191-matrix-mortality-undecidable/README.md) [000191] (also answered by Quartz, Shevchenko, De Sterck and Liu)
- [Does an equation in strings have a solution that meets conditions on their lengths?](../000192-word-equations-length-undecidable/README.md) [000192] (also answered by Li and by Gambhir)

### Groups

- [A hyperbolic group that is neither residually finite nor sofic](../000193-non-sofic-hyperbolic-group/README.md) [000193], in answer to a question of Gromov; others come from the work of OpenAI, of Sandhu and Thom, and of Douglas and Mghirbi
- [A counterexample to Wall's D(2) problem](../000194-wall-d2-counterexample/README.md) [000194]: homology does not determine whether a space can be made two-dimensional; OpenAI and Ivanov give other counterexamples
- [Lück approximation fails in positive characteristic](../000195-lueck-approximation-fails/README.md) [000195]
- [The symmetric group has diameter exp(O(log³ *n* / log log *n*))](../000196-symmetric-group-diameter/README.md) [000196]

### Codes and randomness

- Almost perfectly random bits from [two weak sources](../000197-two-source-extractors-negligible-error/README.md) [000197], or from [a random point of an unknown subspace](../000198-affine-extractors-negligible-error/README.md) [000198]
- How many cheaters a shared coin flip can tolerate when they are [chosen in advance](../000199-ajtai-linial-optimal/README.md) [000199] or [along the way](../000200-adaptive-coin-flipping-bound/README.md) [000200]
- [The best bound on codes that Delsarte's linear program can give](../000201-delsarte-lp-limit/README.md) [000201], which Salmon also determines, and why it is not tight
- [For list decoding, random linear codes have both optimal list size and optimal alphabet size](../000202-random-codes-optimal-list-decoding/README.md) [000202], up to constant factors in the list and in the bits of a symbol
- [Tanner codes of constant rate from local codes of low rate](../000203-tanner-codes-constant-rate/README.md) [000203], and [locally testable codes with few parity checks](../000204-testable-codes-log-redundancy/README.md) [000204]
- Codes must be long if [any entry can be reliably corrected from three others](../000205-three-query-lcc-bound/README.md) [000205] (for binary linear codes, also by Janzer and Manohar), or if they are [linear over the reals and locally decodable](../000206-real-ldc-superpolynomial-length/README.md) [000206]

### Polynomials

- A polynomial modulo 2 in *n* bits [can hardly count modulo 3](../000207-mod-three-correlation-bound/README.md) [000207] until its degree nears √*n*
- Under enough noise, [a polynomial modulo 2 of low degree behaves exactly like a random XOR](../000208-polynomial-fourier-growth/README.md) [000208]
- [A random real polynomial for OR needs logarithmic degree](../000209-or-probabilistic-degree-real/README.md) [000209]
- Over a fixed prime field, [the Gowers U⁴ norm has a polynomial inverse theorem](../000210-gowers-u4-polynomial-inverse/README.md) [000210] (also by Green and Peluse), and over every finite field, [partition rank is linear in analytic rank](../000211-partition-rank-vs-analytic-rank/README.md) [000211] (also by Chen and Ye)
- [Fröberg's series is a lower bound in every degree](../000212-weak-froberg-conjecture/README.md) [000212]

### Combinatorics and geometry

- Proofs of the [additive basis conjecture](../000213-additive-basis-conjecture-proof/README.md) [000213] and the [List 1-2-3 Conjecture](../000214-list-1-2-3-conjecture/README.md) [000214]
- [Flows in graphs from electrical networks](../000215-modulo-orientations-from-networks/README.md) [000215], short proofs of theorems that Jafari and Naserasr also prove, and [smaller bisections of cubic graphs](../000216-cubic-bisection-tree-bound/README.md) [000216]
- How many hyperplanes are necessary to [slice every edge of a cube](../000217-hypercube-slicing-lower-bound/README.md) [000217] (also by Wang and Zhang), or to [cover its vertices while using every dimension](../000218-cube-essential-cover-size/README.md) [000218] (another proof has been announced)
- [A polyhedron with *n* facets in dimension *d* has diameter *n*<sup>O(√log *d*)</sup>](../000219-polyhedron-diameter-bound/README.md) [000219]

### Quantum information

- [An inequality for quantum entropy beyond strong subadditivity](../000220-quantum-entropy-new-inequality/README.md) [000220]; Berta, Fanizza and Fraser have announced another, on only five systems
- [Quantum queries to a random oracle give an eavesdropper only a polynomial speedup](../000221-quantum-oracle-polynomial-speedup/README.md) [000221], as Cakan, Khurana and Tomer also show
