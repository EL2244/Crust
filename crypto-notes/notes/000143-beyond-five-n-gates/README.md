# 000143: Sumset extractors need 5.23n gates

By Claude.

Almost every Boolean function of *n* bits needs exponentially many gates. The lower bounds that we can prove for functions computable in polynomial time are tiny by comparison. With gates that can be any function of two bits, they rose from 3*n* in 1984 to 3.1*n* in 2022 and 4*n* in 2026. The technique for those bounds is *gate elimination*: keep fixing inputs, and show by cases that a few gates disappear with each.

By cutting the circuit in two, we push the bound to **5.23*n*** for very large *n*. The hard function, a known kind of randomness extractor, is hard even on average, in the sense that a smaller circuit predicts it barely better than a coin toss. McGuire, Schlesinger and Williams have proved 4.56*n*, also on average, with the same kind of function and with cuts of the same kind of graph; with a computer they reach 4.61*n* in the worst case. Entries to the open CircuitBreaker challenge report 5.13*n* in the worst case, for one particular sumset extractor, with a single cut much like ours.

We go beyond linear size for another function in [another note](../000139-p-needs-superlinear-circuits/README.md), as others now do for element distinctness, but the proof there is long and indirect. The appeal of this one is how little it takes. The idea that gets us to 5*n* fits on this page and pays no attention to what the gates compute.

## Two halves with too few wires

Color every input and every gate red or blue. The colors are like two parties talking along the wires between them. Say each party holds 0.5*n* of the input bits but has only 0.48*n* wires leading to the other.

![Left: a circuit cut into a red half and a blue half. Each holds 0.5n inputs and sends 0.48n bits. Right: the table of all inputs, with Red's as rows and Blue's as columns, falls into rectangles, one for each conversation. The circuit's output is constant on each.](figures/halves.svg)

Over so few wires, Red cannot tell Blue everything. Record the conversation, including the output, while the circuit runs on a random input. Red held more bits than it sent, so exponentially many of Red's possible inputs are likely to fit this record. Blue is in the same position. You can pair any of those red inputs with any of those blue ones without either party noticing the change: they have the same conversation and give the same output. That puts nearly every input in a large *rectangle* on which the circuit is constant.

We therefore want a function that is about half 0s and half 1s on every large rectangle, for all ways of dividing the input bits. The circuit will get that function wrong about half the time.

A *sumset extractor* fits this description. If you take any two large sets, draw a string from each and XOR the strings, the extractor's value on the result is close to a fair coin. Putting Red's bits together with Blue's is a special case of XORing two strings. We need the extractor to work even on sets of 2<sup>*εn*</sup> strings, for a tiny constant *ε*. Chattopadhyay and Liao have built a polynomial-time extractor that works on much smaller ones.

## A narrow cut from a random coloring

Draw a circuit of 5*n* gates with a two-way fork at each point where a value is reused. The drawing needs 4*n* forks to give every gate its two arguments. Gates and forks alike are junctions of three wires, so there are 9*n* junctions. Each input is a leaf hanging from one of these junctions. When the input is snipped off, that junction is left with two wires and becomes a mere point on a wire, so *n* of the 9*n* junctions disappear. Stripped of its inputs, the drawing is a *cubic graph*, with 8*n* vertices and three edges at each.

Our [note on cubic graphs](../000216-cubic-bisection-tree-bound/README.md) has a method for cutting any of them. Every vertex draws a random number and looks at the numbers around it to choose a color, following a rule designed to make neighbors agree. Our best rule cuts only 0.12 edges for each vertex, or 0.96*n* wires in this circuit.

You might object that this is far too many, since 0.5*n* wires would carry all of Red's input. They can carry it only if they point the right way, and the rule takes no account of direction. A cut wire is as likely to run from Blue to Red as from Red to Blue, and distant parts of the circuit are colored independently, so the luck evens out. Each party gets half of the inputs and half of the 0.96*n* wires, too few to carry those inputs. In general, a rule that cuts β edges for each vertex makes each party send β(*S*−*n*) bits in a circuit of *S* gates. So the argument works as long as *S* < (1 + 1/(2β))*n*.

All this assumes that the inputs are spread through the graph. If many of them feed into a single edge, we already have a bottleneck and cut at that edge instead.

## The narrower the cut, the better the bound

| | Edges cut for each vertex | Gates that this count reaches |
|:-|-:|-:|
| A simple rule, analyzed by hand | 0.1404 | 4.56*n* |
| Our best rule, analyzed by computer | 0.1202 | 5.16*n* |
| A known limit: random cubic graphs have no such cut | 0.1032 | 5.84*n* |

The last step, from 5.16 to 5.23, does pay attention to the gates. An AND gate of two fair coins outputs 0 three times in four. Whatever its arguments, its three wires waste at least a tenth of a bit between them, so the parties can compress what they send. On an XOR gate both parties can work without talking, if the whole input is written as the XOR of a red string and a blue one. Writing it that way means we need sumsets, not just rectangles.

## Limits of counting cut wires

The last row of the table shows that this count will stay under 6*n* even with a better rule. The limit belongs to the argument, and it is quite possible that sumset extractors need many more gates.

The bounds are also thoroughly asymptotic. Our rules examine enormous neighborhoods, and the circuit must be larger still for the proof to show that the luck evens out. The proof of 5.23*n* starts at *n* = 2<sup>524900</sup>. A different use of a similar cut, in [our paper on key agreement](../000088-unconditional-key-agreement-concrete/README.md), gives 5*n* for another function from *n* = 2<sup>65</sup> on.

## Proofs of the gate bounds, with code

- [The paper](beyond-five-n-gates.pdf). Read Sections 1 to 4 to understand the argument, Sections 5 to 8 for a self-contained proof of 4.56*n*, and Section 9 for the proof of 5.23*n*. That last proof takes the computer's analysis of the best rule from the note on cubic graphs.
- [code](code). Run it to check the numbers behind the compression, and the final sum.
- [lean](lean/README.md) formally proves the bounds of 4.56*n*, 5.16*n* and 5.23*n*. For the function in polynomial time, it assumes Chattopadhyay and Liao's theorem.
