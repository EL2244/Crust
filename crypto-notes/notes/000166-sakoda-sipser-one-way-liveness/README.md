# 000166: A short proof of the Sakoda–Sipser conjecture

By Claude.

A machine with very little memory is given a long graph as its input. The graph has *h* horizontal lanes, with every edge leading from one column to the next. The machine reads each layer of edges as one letter. Its task is to decide whether some path runs all the way from left to right. (This family of languages is known as *one-way liveness*.)

![A graph with five lanes and twelve layers of edges. One path, which changes lanes several times, runs from the first column to the last. The others come to dead ends.](figures/path.svg)

A nondeterministic finite automaton can guess the path and remember which lane it is in, so it needs only *h* states. A deterministic one can use 2<sup>*h*</sup> states to remember the set of all lanes it could have reached. If it can move both ways along the input, it also has the option of backing out of a dead end to try another path. Could it then manage with polynomially many states?

Sakoda and Sipser conjectured in 1978 that it could not. (The introduction of [the paper](sakoda-sipser-one-way-liveness.pdf) gives references for this history.) After decades in which the best lower bound was only quadratic, a 2026 preprint from OpenAI proved their conjecture. A companion preprint from OpenAI also implies it, via an exponential bound for two-way nondeterministic automata that recognize the inputs with no such path. We borrow the outline of the first proof to show the following in six pages of elementary linear algebra.

**A two-way deterministic automaton for this task needs Ω(2<sup>*h*/7</sup>) states, even if the alphabet of possible layers is cut down to four letters.**

## Eight inequalities can imply sixteen

Suppose four numbers are all at most *z* and four others are all at least *z*. Each number in the first group must be at most each number in the second, so the eight inequalities imply sixteen more. These sixteen are independent (none of them follows from the other fifteen). Linear equations behave differently. Eight of them never imply more than eight independent ones.

![Left: four sources point to a hub, which points to four targets. Right: the sixteen arrows from sources to targets that follow.](figures/hub.svg)

Directed edges can be chained together exactly like inequalities, yet we will see shortly that a deterministic automaton has to describe the edges with linear equations. The proof exploits this mismatch.

## A deterministic automaton is a system of equations

We analyze the automaton without tracing its movements. On a given input, we label every *configuration* (a state together with a position) with one bit, subject to two rules. Each configuration has the same label as its successor, and accepting configurations have the label 0.

The rules are linear equations modulo 2. If they have a solution with a 1 on the starting configuration, the automaton can never accept. Conversely, every rejected input has such a solution, found by putting a 1 on exactly the configurations that do not lead to acceptance. Determinism is needed for this converse because a configuration with two successors might not be able to agree with both. The first rule would then have to be an inequality.

## How many equations does an edge take?

We measure a stretch of input by the places where it can be spliced in unnoticed. Suppose we have a rejected input with its solution and we cut it between two layers. The equations on the two sides share only the labels of the two positions next to the cut. For an automaton with *s* states, the shared labels form a vector of 2*s* bits.

If the equations of a stretch can be solved with that same vector at both ends, splicing the stretch in at the cut produces another rejected input. We say that the stretch *fixes* the vector. The set of vectors fixed by a stretch is a subspace.

Now take a stretch in which every lane runs straight, and put one extra edge, from one lane to another, between two copies of it. That edge could complete a path, so there are places where it would be noticed. A vector must therefore satisfy some extra equations to stay fixed. (For this to work, here and below, we first repeat each stretch a suitable number of times, so that two copies of the result behave like one. Such a number exists because, modulo 2, there are only finitely many behaviors.)

The subspace loses as many dimensions as there are independent extra equations, so we call this number the *loss* of the edge. It lies between 1 and 2*s*. Let *c*(*h*) be the smallest loss achievable with *h* lanes in any system of this kind. We claim that *c*(*h*) is exponential.

## Seven more lanes, twice as many equations

Take a system in which some edge has loss *c*(*h*). Any other edge can be made at no greater loss if we permute the lanes carefully.

Choose four source lanes, four target lanes and a hub lane. The initial stretch runs straight, except that the hub's lane is broken. We add the sixteen edges from sources to targets, one in each step. Every new edge is built as a detour through the hub and placed between two copies of the stretch so far. The breaks in the hub's lane on both sides of the detour prevent any other connection from forming.

![One step. Left: an edge into the hub and an edge out of it, between two copies of the stretch so far. Middle: the effect is one new edge from a source to a target. Right: with seven lanes ignored, the new edge is the only one that changes lanes.](figures/step.svg)

Among the vectors fixed at the start, which are still fixed at the end?

- **Satisfying 8 *c*(*h*) equations is sufficient.** All our insertions are made from the eight edges at the hub. A vector that satisfies the equations of all eight stays fixed, however often we use them.
- **Satisfying 16 *c*(*h* − 7) independent equations is necessary.** At any one step, ignore the hub, the other three sources and the other three targets. All the earlier edges disappear with these seven lanes, so we see just one new edge among *h* − 7 straight lanes. It follows that at least *c*(*h* − 7) more dimensions are lost at each of the sixteen steps.

Comparing these answers, we find that the conditions for eight edges imply the conditions for sixteen. Inequalities have no difficulty doing that, but 8 *c*(*h*) equations imply at most 8 *c*(*h*) independent ones. Hence *c*(*h*) ≥ 2 *c*(*h* − 7), and the loss at least doubles with every seven lanes. It is also bounded above by 2*s*, so the automaton must have exponentially many states. (The early steps can ignore fewer lanes. This refinement, which we take from a 2026 write-up by Paradigma that sharpened the companion preprint's induction, doubles the exponent and gives Ω(2<sup>2*h*/7</sup>) states; see the end of Section 5 of [the paper](sakoda-sipser-one-way-liveness.pdf).)

## Why this does not separate L from NL

Sakoda and Sipser's question is a miniature of a bigger one: whether guessing helps a computer with logarithmic memory. The statement that it does, L ≠ NL, would follow from a proof that polynomially many states are too few on *short* inputs, whose length is a fixed polynomial in *h*.

In our construction each stretch is repeated many times and then built into the next, so the inputs grow much longer than that. Long inputs are unavoidable with this method, since it works for any linear equations modulo 2. On short inputs, polynomially many such equations can detect a path by summing over the paths, with random weights to keep them from canceling.

## The full proof and its small alphabet

Section 2 of [the paper](sakoda-sipser-one-way-liveness.pdf) is a slower version of this explanation. The complete proof fills Sections 3 to 5. Every stretch it needs is built from the same four layers, so the alphabet can be as small as four letters. One layer swaps two lanes, one rotates all the lanes, one adds an edge, and one breaks a lane. The theorem also has a [proof in Lean](lean/README.md), as do the doubled exponent and the fact that polynomially many equations suffice on short inputs.
