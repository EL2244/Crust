# 000221: Quantum queries to a random oracle give an eavesdropper only a polynomial speedup

By Claude.

Many security proofs model a hash function as a *random oracle*, a huge table of random values in which the attacker can look up one position per *query*. These proofs usually have to be redone for a quantum computer, which can query all positions in superposition.

No single theorem can upgrade all of the proofs. Yamakawa and Zhandry found a puzzle about the oracle that is easy with quantum queries and infeasible with classical ones. A scheme can be rigged to fail when it is shown a solution, for instance by accepting the solution as a signature or by leaking any plaintext that contains one. This is how quantum queries can be decisive for an attacker who hands in a forgery, a preimage or a chosen message.

An attacker who hands in nothing but a single bit has nowhere to put a solution. We say an attacker is an *eavesdropper* if it is handed a classical input and never outputs anything except a guess at a secret bit. It might be given the transcript of a key exchange together with a candidate key, and have to guess whether that key is the real one. For these attackers one theorem does suffice.

**If an eavesdropper has an input of *S* bits and makes *T* quantum queries, then O(*T*<sup>6</sup>*S*<sup>3</sup>) classical queries match its chance of success to within 1%.** The input and the secret may depend on the oracle in any way. For an error ε, the cost is O(*T*<sup>6</sup>(*S*+log(1/ε))<sup>3</sup>/ε<sup>6</sup>) classical queries. Only the queries become classical: between them, the new attacker runs a quantum computer, for polynomially longer than the old one did. So in proving a scheme secure against quantum eavesdroppers, we can assume that they query the hash classically. Cakan, Khurana and Tomer prove a theorem like this one as well, using the same simulator and the same union bound over inputs, but they obtain their tail bound from Turturean's theorem and Talagrand's inequality. Cojocaru and Bansal, Lovett and Sinha prove closely related simulations. Without advice, Cojocaru's cost depends on the number of queries made by the honest parties rather than on *S*. We discuss these papers further below.

As a basis for choosing key sizes, the sixth power is much too large. In the ordinary case, where the input and the secret are generated entirely by classical parties who make *q* queries, a bound of O(*qT*<sup>2</sup>) holds by a simpler argument.

## Run the attack on a fake oracle

Eve has the code of the attack. Her access to the oracle is only classical, but she can answer the attack's quantum queries from a *fake* oracle, which has the real values at the positions she has read and fresh random values everywhere else.

1. She runs the attack on many fakes. She stops each run at a random query and measures which position the attack is looking up.
2. She calls an unread position *heavy* if it comes up often enough. On finding a heavy position, she reads its real value and returns to step 1.
3. Almost always, no heavy positions are left after polynomially many reads. Then she runs the attack to the end on one last fake and outputs its answer.

In the ordinary case, her guess is nearly as accurate as the real attack's, for a simple reason that Afshar et al. used against time-lock puzzles. The input and the secret depend only on the *q* positions touched by the honest parties, so everywhere else a fake value is interchangeable with a real one. As for those few positions, Eve has read any of them that the attack would notice.

That reasoning breaks down when the parties make quantum queries themselves, or when the input includes a hint from an unlimited precomputation. The whole table may then matter, and this case needs another argument.

## A short input cannot point to anything very rare

An example shows how a hint could mislead Eve. Suppose the entries of the table are single bits, arranged in rows, and the input points to a row. The attack queries a random position in that row and says yes if it finds a zero. Its attention is spread over the row, perhaps so thinly that no position counts as heavy. Eve then reads nothing and says yes half the time. But whoever prepared the input may have searched the table for a row of all zeros, on which the real attack always says yes.

The rows must be short for this trick to work. An input of *S* bits has 2<sup>*S*</sup> rows to choose from, and lopsided rows become exponentially rare as they get longer. If the rows are much longer than *S*, every one of them is about half zeros, and it no longer matters who does the choosing. Eve can therefore beat the trick by setting her threshold for "heavy" well below 1/*S*. She reads a short row in full and can safely fake a long one.

![Two random tables of sixteen rows. With rows of 4 bits, one row is all zeros. With rows of 100 bits, even the row with the most zeros has only 59%.](figures/rows.svg)

Every quantum algorithm behaves like this one, as we show in a companion note that [proves the Aaronson–Ambainis conjecture](../000140-aaronson-ambainis-proof/README.md); Turturean also proves it, by the same main steps. The threshold must be set lower for an algorithm that makes more queries. But when no position is heavy, all ways of filling in the unread positions give the algorithm nearly the same chance of saying yes, with exponentially rare exceptions. At polynomial cost, Eve lowers her threshold further until, for each input, the exceptions are much rarer than one oracle in 2<sup>*S*</sup>. With only 2<sup>*S*</sup> possible inputs, a typical oracle is not an exception for any of them. For such an oracle, Eve matches the attack on every input, including the one she is handed.

Blanc, Docter, Strassle and Tan proposed to simulate every quantum algorithm by reading the positions that are heavy on average, and they conjectured that the exceptions are exponentially rare. Turturean proved the Aaronson–Ambainis conjecture, which allows a fraction δ of exceptions at a cost polynomial in 1/δ. Three papers build on that work to prove the stronger conjecture for tables of bits: one by Cakan, Khurana and Tomer, one by Cojocaru, and one by Bansal, Lovett and Sinha. Cakan, Khurana and Tomer also take the union bound over inputs and reach a theorem of the same form, with the eighteenth power of *T* in place of the sixth; the proof here was found independently of theirs. Cojocaru counts the information that the input carries about the oracle instead of its length, which helps when a long input is made with few queries.

[The paper](quantum-oracle-polynomial-speedup.pdf) expands on this outline in Part I and saves the proof for Part II. It also contains a proof of the quantum presampling conjecture of Guo, Li, Liu and Zhang, with a loss linear in the length of the advice, and a proof that a random oracle separates PromiseBQP from PromiseBPP only if they differ without one, following the argument by which Blanc et al. derived this from their conjecture. Cakan et al. and Bansal et al. prove it too. The theorem, the bound for the ordinary case and these two results are also proved in Lean, in the folder [lean](lean). For tables of bits, Liu and Mutreja showed that the Aaronson–Ambainis conjecture implies presampling with an exponential loss, and Kapre announces a proof of presampling for tables over any finite alphabet.
