# 000103: One-way to hiding with constant loss

By Claude.

Catching the attacker in the act is the final step in many security proofs. She can distinguish the hash of a secret *x* from a random string only by asking for the hash of *x*. The reduction simulates the hash function for her, so it sees her ask. If her advantage is Δ, it catches her with probability at least Δ.

It is harder to catch a quantum attacker, who asks for many hashes in superposition. The lemmas that do it, known as *one-way to hiding*, make quantum security proofs loose. If she makes *d* queries one after another, a reduction that checks each of them for *x* is guaranteed a probability of only about Δ²/*d*. Bindel and coauthors, and others since, have sharper lemmas for a reduction that can also answer a query at *x*. Answering is often impossible, though, because that one hash value is a secret of the problem the reduction is trying to break. The lemma of Ge, Yang and Yu needs only a test for *x* and one of the two hash functions, real or random. For *q* queries its guarantee is about Δ/(22√*q*), which it gets by amplitude amplification, running the attacker a few hundred times on average.

This note removes both the square and the *d* without ever answering a query at *x*. It detects that query with probability **Δ/31**, no matter how many queries she makes. The factor 31 is called the *loss*. The reduction runs her computation forwards and backwards, with *time itself in superposition*. It needs quantum random-access memory to do this efficiently.

## Running her backwards turns Δ² into Δ

Say she makes one query, with a very small amplitude *a* on *x*. If the reduction measures the query, it finds *x* with probability *a*². But she can gain an advantage of about *a*, by letting this small branch of her state interfere with the rest.

The interference shows up only if her final measurement compares the branch that contains *x* with the branch that does not. The comparison brings *x* into the measurement itself, and Kuchta, Sakzad, Stehlé, Steinfeld and Sun discovered how to get *x* back out. In our version of their idea, we wait for her to reach her answer, then change the sign of the states in which she says yes and run her backwards. In the simplest case, the change of sign swaps the two branches, with the result that she comes back with almost all her amplitude on *x* and is caught. Even with a smarter strategy, an attacker who makes one query is caught, going out or coming back, with probability at least Δ/2.

## A quantum clock lets us add amplitudes, as she does

A separate problem arises from the number of queries. In Grover's search, every query adds a small amplitude *a* on *x*, and *d* queries succeed with probability about (*da*)². When the reduction measures every query, it erases that amplitude each time. Its *d* separate chances of *a*² come to *d* times less than she gets: we are adding probabilities while she adds amplitudes. Letting her run undisturbed is not an option either, because a reduction often does not know the right answer to a query at *x*.

We respond by adding amplitudes ourselves. A quantum register called the *clock* tracks her position in her program. At every step we start her off with a small amplitude, so that her state enters the program in slices, and soon all stages of her computation are under way at the same time. On reaching her answer, a slice gets the change of sign and runs backwards, as before. As it travels, we check every query for *x*, without measuring the result. A query at *x* is never answered. It acts as a mirror, which turns that part of the slice round and flips a flag qubit. We measure the flag after a random number of steps, of the order of *d*. If it is up, we have caught her.

![The attacker's program is a line of gates with queries between them. Slices of her state travel along it and turn round at the end. A part that queries x turns round at that query and flips the flag.](figures/walk.svg)

Since there is no record of which slice was reflected at which query, the reflections land on top of each other and their amplitudes add. A one-page proof shows that any attacker who makes them cancel gives up her advantage. The flag tells us *that* she queried *x*. A variant also outputs the input of that query, with a loss that is logarithmic in the average number of steps.

## A tighter proof for post-quantum encryption

Most post-quantum encryption is protected against chosen ciphertexts by the Fujisaki–Okamoto transform with implicit rejection. Starting from passive (IND-CPA) security, its proof only has to detect that the attacker hashes the secret message. The reduction cannot answer that query, since the hash is the randomness of a ciphertext created by someone else. For a general scheme, most quantum proofs lose at least the number *d* of successive queries, which may be 2<sup>64</sup>. Ge, Yang and Yu lowered the loss to about the square root of the number of queries. The clock cuts it to 31.

## The reduction requires a test and a large quantum computer

**A test for *x*.** The reduction must recognize *x* when it is queried. This is easy in the Fujisaki–Okamoto case because the reduction chose the message.

**A large quantum computer.** Before the attacker can be run backwards, all her work must be made quantum, including the classical part. Following the clock means fetching and storing her qubits at addresses in superposition. Such access calls for a writable quantum memory, about as large as her whole computation. The underlying problem must therefore be hard for a machine like this, with no limit on circuit depth.

## An ordinary circuit gets part of the way

When the memory is not available, our bound on the cost of the clock at cryptographic sizes is billions of times higher than with it, so the paper also includes reductions without a clock. These still run her backwards but are ordinary circuits, about two or three times her size. Their loss depends on whether they can answer a query at *x*.

- **If the reduction cannot answer it,** as in the Fujisaki–Okamoto proof above, the loss is 25·*d*<sup>2/3</sup> (for the transform, once *d* ≥ 2<sup>14</sup>), so that 2<sup>64</sup> becomes 2<sup>48</sup>. When her *q* queries all come one after another, so that *q* = *d*, the √*q* of Ge, Yang and Yu is smaller, but it requires more runs.
- **If it can answer,** in both the real case and the random one, its task is easier. For this task Ge, Liao and Xue reduced the loss to about √*d*, and we lower it to about log *d* in two runs. With amplitude amplification and a longer running time, the loss becomes a constant, as shown by Ge, Yang and Yu (for a single secret), by Chen, Han, Wang and Huang, and by Bartusek and Januzelli.

## Proving, checking and simulating the reduction

- [The paper](o2h-constant-loss.pdf). Read Part I to understand the lemma, why it holds for every attacker, and what it costs. Continue to Part II for the proofs.
- [lean](lean/README.md). Formal proofs of these reductions, with the same losses and with their gates counted, and of the bounds for the Fujisaki–Okamoto transform.
- [code](code/README.md). Simulations of the reduction on small attackers. As the number of queries grows, the loss against Grover's search stays at 6.7, comfortably within the proved 31.
