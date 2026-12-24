# Private proving on one server that the client never checks

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, aims to let a weak device [hire another machine to make its proofs](../../goals.md#r4). But a hired prover ordinarily sees the witness, and the witness of a private payment is just what the payer wants to hide. Can one untrusted server do the proving without seeing it?

Homomorphic encryption is the natural tool. The client encrypts its witness, the server works on the ciphertexts, and the client decrypts a short result and finishes the proof. The trouble is in that last step. A malicious server can compute, still under encryption, a reply that is right if some bit of the witness is 0 and garbage if it is 1. Then it watches whether the client finishes. [Gennaro, Gentry and Parno](https://eprint.iacr.org/2009/547) pointed out that such a *reaction* can leak a bit in every session. The usual cure is *verify-then-decrypt*: the server proves that it evaluated honestly, and the client checks that proof first.

Here we try another cure. We give the client an answer to every reply, so that there is no reaction to watch. We have two ways to do it. For a statement of 500 hashes and an honest server, we put the client's work at between a seventh and two fifths of proving locally. We estimate that the server pays thousands of core-seconds or more.

## Ask the server to find a mistake

Suppose the client wants to prove that it knows a chain of 500 hashes ending in a public value. Computing the chain is cheap, and only proving it is expensive. So the client computes it and uploads all the intermediate values, encrypted. The server's job is to find where the chain is wrong. Under encryption it computes the index of the first bad link, or 1 if there is none. The client decrypts that index, keeps it secret, and proves one small statement in zero knowledge: "the link whose index is in this ciphertext is right."

We arrange that every string decrypts to some index. If the chain is right, the small statement is then true whatever the server sent, and the client always finishes. If the chain is wrong, an honest evaluation points at a bad link, and the client is stuck. So the client's proof, together with a proof from the server that it evaluated honestly, convinces the public of the whole chain. The server's proof is there for soundness alone, and the client never reads it.

We call this the *blind refuter* (Section C). Theorem 2 shows that it is sound even if client and server collude. It also shows that a malicious server, free to replay any step, learns only which requests had a valid witness, the statements of those requests, and which of them were repeats. The client keeps no state beyond its seed. Behind the construction is a general way to flip a protocol that refutes false witnesses into a private proof of true ones (Theorem 1), and Theorem 3 is a partial converse.

## Let the ciphertexts be the commitment

The blind refuter leaves the server to prove a large homomorphic computation. *Fold-decrypt* (Section E) spares it that. Any lattice ciphertext, however it was made, decrypts to some bits under any key. So once the server has committed to ciphertexts and the client to a key, the two have committed to bits. These can serve as the prover's messages in an ordinary proof, whose soundness does not depend on where they came from. The server folds its ciphertexts into a small one by a public linear map, and the client proves that the result decrypts to something that the verifier would accept.

Now a bad reply can make the client's statement false. So the client proves an OR: either the decryption is good, or here is a proof that I made by myself. Normally it simulates the second half, which is much cheaper than proving it. After a bad reply it proves that half for real and fakes the first, and the server cannot tell which happened. Theorem 4 gives soundness and Theorem 5 privacy.

## What it costs, and where it stops

We price a statement of 500 BLAKE3 compressions. Our target is a client that spends a few times what it costs to compute the hashes, and it comes from Conjecture 8 of [our open problems](../../13-open-problems.md). Proving locally means [our hash-based wallet proof](../short-proofs/blake3-leaf-proof.md), with one set of parameters that is faster and one that is shorter. The refuter's client makes its proof in the same system, and we [time both](../../code/zero-knowledge/private-server-proving/client-proofs.out). Rather than the trapdoor of Theorem 2, it uses the one built into that system; the circuits there accept any claim from a prover who knows a preimage of zero under one hash call, a value no one holds. Fold-decrypt is priced with the arguments of Section F, which are those that Theorems 4 and 5 cover. Its column and the servers' rows are [estimates](../../code/zero-knowledge/private-server-proving/costs.out) from counts of operations, timed kernels and a published rate for encrypted gates (Section H). The one-time registration of keys is large and is not counted.

| | Target | Proving locally | Blind refuter | Fold-decrypt |
| --- | --- | --- | --- | --- |
| Client, millions of cycles | 0.5 | 114 or 223 | 43 or 60 | 33 on average with an honest server, 570 at worst |
| Upload | 50 kB | 86 or 71 kB | 87 or 80 kB | 1.9 MB |
| Server's encrypted work, core-seconds | 10 | | 1,600 | 2,600 to 5,000 |
| The same with the server's proof | | | about 45,000, before a wrap | included, before a wrap |
| Messages | | 1 | 3 | 5 |

The refuter's client proves 12 compressions and six blocks of other gates in place of 500 compressions. It saves a factor of 2.7 to 3.7 and no more, because a hiding proof has large fixed costs. Fold-decrypt's client does less, but the simulated local proof is as long as a real one, and the arguments that we can simulate late are long.

Both servers pay about 1,600 core-seconds for the depth of the hash, since one session has too few gates at each level to fill the batches of a bootstrap. The rate that we use is for average noise. The refuter's soundness needs worst-case bounds on noise, which call for larger parameters. The dimensions and moduli that we price do not make up an encryption scheme. The keys under which fold-decrypt's results reach the client meet published guidelines for 128 bits of classical security, counted in the lattice estimator's MATZOV model. Core-SVP, which counts a single sieve call, gives the same keys about 100, or 90 at the quantum rate (Section H).

In both constructions the client must first check its witness in the clear, because a false witness brings the reaction back and can expose the client's key. There is no forward secrecy, and the server can link the sessions of one key. Hiding that link from the public takes a recursive proof, for which we assume extraction.

Fold-decrypt has two further limits. A lazy server can force the local proof and go unpunished, so the client needs the memory and the latency of that proof, which is slower than the wallet proof. And a client that is rolled back in the middle of a session can be made to reveal its key.

Privacy rests on the circular IND-CPA security of a lattice-based homomorphic scheme, with standard symmetric tools and zero-knowledge proofs. Soundness rests on hash-based arguments, whose errors the theorems take as hypotheses. The refuter's also needs a binding commitment, and decryption that is correct for every well-formed key. Our proofs are for classical attackers, except that the hiding bounds of Theorems 1 and 2 extend to quantum ones, as Section A explains.

The [Lean files](../../lean/zero-knowledge/private-server-proving/) check the logic of Theorems 1 and 2, with zero knowledge taken as ideal. All-keys correctness is a hypothesis wherever soundness needs it. For Theorem 1 they take well-formed keys, sessions that run one after another and refuters that are sound against every prover, and they prove parts (1) and (2), up to extraction, and the removal of aborts in part (3). For Theorem 2 they prove the deterministic core of part (1), and game 2 of part (2) for a stateless client whose MAC is a random function. The attacks of Propositions B.1 and C.1 win in the same games. The files also check Theorem 3(b), for $\lambda\ge 4$, and Corollary D.1(i) with ideal sessions, and separate algebraic steps of Lemmas E.1 to E.4. The reductions to encryption and the other primitives, the extractors, Theorem 1(4) and Theorems 4 and 5 are argued on paper.

We build on a lively line of work that runs a prover under encryption. [Garg, Goel and Wang](https://eprint.iacr.org/2023/1609) show how to delegate a zkSNARK privately to a single server, and [Gama et al.](https://eprint.iacr.org/2024/1684) make the approach concrete, with a proof of decryption that lets anyone verify the result. Their proof of soundness (Theorems 7 to 9) extracts the committed key and decrypts the committed ciphertexts, as ours for fold-decrypt does. They also remark that a dishonest server calls for a check by the client and a key that is not reused, because the public proof shows whether decryption went well. This is the reaction that we remove. [Aranha, Costache, Guimarães and Soria-Vazquez](https://eprint.iacr.org/2023/1949) likewise place the verifier's checks on the plaintexts while the prover computes on ciphertexts. [Zhang et al.](https://eprint.iacr.org/2025/302), [Peshawaria, Liu, Fisch and Tromer](https://eprint.iacr.org/2025/2285) and [Huang, Guo, Qu and Zhang](https://eprint.iacr.org/2026/487) design provers that are well suited to running under encryption.

## A. The model

Privacy has to survive a server that tampers with its replies, and also one that tampers with the client's inputs. A wallet gets part of its witness from the network, such as the Merkle path of the coin that it spends. An attacker can therefore hand it a false witness and watch what happens, so our definitions say exactly what a false witness may leak.

An advantage is the absolute difference of two acceptance probabilities, taken over adversaries whose time covers the whole experiment. We write $\oplus$ for addition of bit strings, and $`[\ell]=\{1,\ldots,\ell\}`$.

### Sessions and witnesses

Let $R(x,w)$ be a relation with $n$-bit witnesses, which takes time $T_R$ to evaluate in the clear. The public parameters $`pp=(pp_R,pp_{\Pi})`$, for the relation and for the protocol, are drawn from public randomness. A client $C$ holds a 256-bit seed and may publish a reusable *registration message* $rk$. The server can link all sessions of one $rk$.

In a *session*, $C$ holds $(x,w)$ and talks to a server $S$, which outputs a proof $\pi$ for a public algorithm $\mathsf{Verify}(pp,x,\pi)$. Put $b=R(x,w)$. The session is *true* if $b=1$ and *false* otherwise. Client, server and verifier run in times $T_C$, $T_S$ and $T_V$, where $T_C$ is the worst case over servers and inputs unless we say otherwise.

The witness $w=(w_K,w_C,w_P,w_D)$ has four parts, according to who supplies them.

- $w_K$ is a long-term key, fixed once per client.
- $w_C$ is made or checked by the client.
- $w_P$ is sent by the adversary for this session, such as the root of a tree.
- $w_D$ is fetched privately from a table that the adversary chooses, such as a path in that tree. The secret position lies in $w_C$ or $w_K$.

All of $w$ is fixed before the client's first message. An adversary who supplies $w_P$ or $w_D$ can make sessions false at will.

### Hiding

An environment $\mathcal{Z}$ plays both the user and the server. It fixes $w_K$ once per client, independently of the seed. (If $w_K$ is derived from the seed on a separate PRF branch, one more PRF hop makes it independent.) It chooses $x$ and the rest of $w$ adaptively after seeing $pp$ and $rk$, schedules sessions concurrently, and sends whatever server messages it likes. It sees all client messages, their times, and whether the client finished, refused to start or aborted.

In the ideal world a straight-line simulator, one that never rewinds $\mathcal{Z}$, makes $`pp_{\Pi}`$, $rk$ and the client's messages. It sees the server's messages, the client's name, $w_P$ and a *leak*. The hiding error $\varepsilon$ is the advantage of $\mathcal{Z}$ between the two worlds. In a true session the leak is $(x,1)$. What happens in a false session gives four *grades* of hiding.

| Grade | In a false session | In words |
| --- | --- | --- |
| T | The game ends and $\mathcal{Z}$ outputs 0 | Privacy holds as long as every session is true |
| S | The leak is $(x,0,w_C,w_D)$ | That session's secrets may be lost |
| B | The leak is $(x,0)$ | The server learns which statement failed |
| B0 | The leak is the bit 0 | The server learns only that a session failed |

Grade B or B0 is needed whenever the adversary supplies part of $w$. Every client step below must be implemented to run in a time fixed by public lengths, which makes the times trivial to simulate. Faults and corruption of the seed are outside all our games.

**Separation condition.** The relation, any commitment inside $x$, and the making of $x$ use only $pp_R$, which is honest in both worlds. They use no oracle that the simulator observes or programs, though the simulator may query the oracles that they do use. Without this condition a simulator could read $w$ off $x$, and sending $w$ in the clear would count as hiding.

**Stateless game.** If the client is a deterministic function of its seed and the request, we let $\mathcal{Z}$ send any request of any step, in any order and any number of times. This covers clients that are cloned, rolled back or restored, and messages that are replayed. Such a client answers equal requests equally, so the leak of a true first step also names the earliest equal request $(x,w)$ to the same key.

**Quantum attackers.** Honest algorithms and all messages are classical. The hiding bounds of Theorem 1(3), Theorem 1(4) and Theorem 2(2) come from reductions that run the environment once and read none of its oracle queries. By the [one-run lift](../../12-quantum-proofs.md), which carries such proofs over, they hold for a quantum environment too. Each advantage, and the refuter's error, must then be taken against quantum adversaries with access to the proof's oracle, and in Theorem 1 the proof's simulator must neither observe nor program that oracle. Where an assumption's game has no such oracle, the reduction can supply it by a $2q$-wise independent function, for $q$ queries in all, which adds time quadratic in $q$.

The lift does not apply to the extractors of Theorems 2 and 4, which read a log of queries. Nor does it apply to Theorem 5, whose simulator programs points that are fixed during the run, or to Lemma F.1, which counts classical guesses. So fold-decrypt has no quantum bound, for soundness or for privacy.

### Completeness, soundness and non-malleability

**Completeness.** In a true session with the honest server, after any history, $\pi$ is accepted except with probability $\delta_c$.

**Knowledge soundness.** For every efficient $`P^{*}`$, which plays client and server together, an efficient extractor outputs $w'$ with $`\Pr[\mathsf{Verify}(pp,x,\pi)=1,\ R(x,w')=0]\le\delta_k`$. The extractor may observe the queries of $`P^{*}`$, and may make $`pp_{\Pi}`$ with a trapdoor if the distribution is exactly the honest one. Those of Theorems 2 and 4 only observe. It is handed $pp_R$ and programs no oracle of $R$, since otherwise it could open a commitment inside $x$ to anything.

**Non-malleability.** The server should not be able to turn a client's messages into a proof of something else. Split $\mathcal{Z}$ into a user and a server $\mathcal{A}$ that may talk to each other, where only $\mathcal{A}$ queries the protocol's oracles. In the ideal world $\mathcal{A}$ outputs $(x',\pi')$, where $x'$ is the statement of no true session, and an extractor that reads the oracle queries of $\mathcal{A}$ outputs $w'$. Then $`\delta_{nm}`$ bounds the probability that $\pi'$ is accepted and $R(x',w')=0$. Acceptance in the real world is at most $\varepsilon$ more likely. So whoever can prove a new statement can compute its witness from the leaks and from what the user says.

### Two lemmas for the converse

Let $\mathsf{Com}$ be a commitment with binding advantage $`\mathrm{Adv}_{\mathrm{bind}}`$, hiding advantage $`\mathrm{Adv}_{\mathrm{hide}}`$ and time $`T_{\mathrm{com}}`$. For a predicate $\varphi$, the *commitment relation* $`R_{\varphi}(x,(u,\rho))`$ holds exactly when $x=\mathsf{Com}(u;\rho)$ and $\varphi(u)=1$.

**Lemma A.1 (false inputs are rejected).** Run the honest client for $`R_{\varphi}`$ on $x=\mathsf{Com}(u;\rho)$ with $\varphi(u)=0$, against any efficient server. A proof is accepted with probability at most $`\delta_k+\mathrm{Adv}_{\mathrm{bind}}`$.

*Proof.* Client and server together form an efficient $`P^{*}`$. Except with probability $\delta_k$, acceptance yields $(u',\rho')$ with $x=\mathsf{Com}(u';\rho')$ and $\varphi(u')=1$. Then $u'\ne u$, and the two openings break binding. The reduction can run the extractor because the extractor takes $pp_R$ as given. ∎

**Lemma A.2 (fresh keys).** Suppose that sessions share no client secret or state, that $w_K$ is empty, and that a session's $rk$, if it has one, is sent with its first message, after $(x,w)$ is fixed. Then grade T implies grade S with the same $\varepsilon$.

*Proof.* The new simulator learns $b$ before it must show any part of a session, keys included. It runs the old simulator on true sessions. In a false session it knows $w=(w_C,w_P,w_D)$, so it runs the real client, answering that client's oracle queries as it answers those of $\mathcal{Z}$. From $\mathcal{Z}$ build an environment $\mathcal{Z}'$ that computes $b$, runs false sessions itself with the real client, and relays true ones. It starts no false session. Its real and ideal worlds are those of $\mathcal{Z}$, because false sessions touch nothing shared. ∎

### Homomorphic encryption

Key generation outputs a secret key $s$ and an evaluation key $evk$. Evaluation $\mathsf{Eval}$ is deterministic. Decryption $`\mathsf{Dec}_s`$ is deterministic and *total*: it maps every string into the stated output range. We write $`\mathrm{Adv}_{\mathrm{cpa}}`$ for the multi-message IND-CPA advantage given $evk$. If $evk$ holds a key cycle, assuming it small is a circular assumption.

A well-formedness relation $\mathrm{WF}(evk,c;s,v,\xi)$ says that $evk$ matches $s$ and that $c$ encrypts $v$, with noise $\xi$ inside exact $`\ell_{\infty}`$ bounds. Honest keys and ciphertexts satisfy it except with probability $`\delta_{wf}`$.

A cheating client picks its own keys and noise, and could pick them so that decryption goes wrong. So soundness in Sections B and C needs correctness in the worst case. *All-keys correctness* for a class $\mathcal{F}$ of circuits means that $\mathrm{WF}(evk,c;s,v,\xi)$ implies $`\mathsf{Dec}_s(\mathsf{Eval}(evk,F,c))=F(v)`$ for every $F\in\mathcal{F}$. Fold-decrypt does not need it.

## B. The flip lemma

A *refuter* is a protocol in which a prover convinces a verifier that a witness is false. Both know the witness, and the point is that the verifier can be much faster than evaluating $R$. For the hash chain, a refutation is the index of a bad link, and the verifier computes one hash.

To flip a refuter, let the server run its prover under encryption, and let the client prove that the refutation failed. The two guarantees then trade places. That a false witness is always refuted becomes soundness. That a true witness can hardly ever be refuted becomes privacy, because the server can then hardly ever make the client fail.

Formally, a refuter for $R$ is a pair $(P',V')$. The verifier draws randomness $\rho$, which always lies in a set $\mathcal{R}$, and sends a query $\chi=\chi(\rho,x,w)$. The prover's answer $P'(x,w,\chi)$ is deterministic. We ask for two things.

- If $R(x,w)=0$, then $V'(x,w,\rho,P'(x,w,\chi))=1$ for every $\rho\in\mathcal{R}$.
- If an efficient $`P^{*}`$ picks $(x,w)$ with $R(x,w)=1$, receives $\chi$ for a fresh $\rho$ and answers $\eta$, then $V'(x,w,\rho,\eta)=1$ with probability at most $\sigma$.

In the *flipped protocol* the client sends $x$, $evk$ and $`c=\mathsf{Enc}_s(w,\chi)`$. The server returns $`c^{*}=\mathsf{Eval}(evk,P'(x,\cdot),c)`$. The client then sends one non-interactive zero-knowledge proof $m$ of

```math
\Phi(x,evk,c,c^{*}):\quad\mathrm{WF}(evk,c;s,(w,\chi(\rho,x,w)),\xi),\quad\rho\in\mathcal{R},\quad V'(x,w,\rho,\mathsf{Dec}_s(c^{*}))=0,
```

with witness $(s,\xi,w,\rho)$, or aborts if this witness fails. The public proof $\pi$ holds $`(evk,c,c^{*},m)`$ and an argument, sound up to $`\delta_{ev}`$, that $`c^{*}`$ is the evaluation. For the proofs $m$, let $`\mathrm{Adv}_{\mathrm{zk}}`$ be the multi-theorem zero-knowledge advantage on true statements and $`\delta_{\mathrm{ext}}`$ the extraction error.

**Theorem 1 (flip lemma).** Assume all-keys correctness for the circuits $P'(x,\cdot)$, and let there be $Q$ sessions of one client.

1. If $`c^{*}`$ is the evaluation, every witness of $\Phi$ has $R(x,w)=1$. Hence $`\delta_k\le\delta_{ev}+\delta_{\mathrm{ext}}`$.
2. If $R(x,w)=1$, the client's witness satisfies $\Phi$ against every efficient server, even one that holds $s$, except with probability $`\sigma+\delta_{wf}`$.
3. With one key and a fresh $\rho$ per session, grade T holds with $`\varepsilon\le Q(\sigma+\delta_{wf})+\mathrm{Adv}_{\mathrm{zk}}+\mathrm{Adv}_{\mathrm{cpa}}`$. If $V'$ never accepts for a true $(x,w)$, the same holds with $\sigma=0$ and a reused $\rho$.
4. With one $\rho$ for all sessions and fresh keys per session, grade T holds with $`\varepsilon\le Q(\sigma+\delta_{wf}+Q\,\mathrm{Adv}_{\mathrm{cpa}})+\mathrm{Adv}_{\mathrm{zk}}`$.

*Proof.* (1) Let $(s,\xi,w,\rho)$ satisfy $\Phi$, and suppose that $R(x,w)=0$. All-keys correctness gives $`\mathsf{Dec}_s(c^{*})=P'(x,w,\chi)`$. Since $\rho\in\mathcal{R}$, the verifier $V'$ accepts this, which contradicts the third clause of $\Phi$. The bound follows by extracting from $m$.

(2) Let $`P^{*}`$ submit $(x,w)$, receive $\chi$, make the keys, encrypt, run the server and output $`\mathsf{Dec}_s(c^{*})`$. It is efficient, so the third clause fails with probability at most $\sigma$. The first fails with probability at most $`\delta_{wf}`$.

(3) At grade T all sessions are true. In game 1 we simulate the proof when the client's witness satisfies $\Phi$, and abort otherwise. This costs $`\mathrm{Adv}_{\mathrm{zk}}`$. In game 2 we always simulate. The two games are identical until a witness first fails, so they differ by at most $\sum_i\Pr[\text{the witness of session }i\text{ fails in game 2}]$. In game 2 the randomness $\rho_i$ enters only through $\chi_i$. A prover as in (2) can therefore run the whole game, and each term is at most $`\sigma+\delta_{wf}`$.

Now the key $s$ is used only to make $evk$ and the ciphertexts, so one IND-CPA hop replaces every plaintext by zero. The resulting game uses only the statements, and is the simulator. If $V'$ never accepts for a true $(x,w)$, the third clause never fails, whatever $\rho$ is.

(4) Go to game 2 as before, and fix $i$. Whether $V'$ accepts in session $i$ can be computed from $`(s_i,\rho,c_i^{*})`$. Replace $c_j$ by an encryption of zero for each $j\ne i$. The reduction never needs $s_j$, so this moves the probability by at most $`(Q-1)\mathrm{Adv}_{\mathrm{cpa}}`$. Now $\rho$ enters only through $\chi_i$, and the probability is at most $\sigma$. Summing over $i$ and adding $Q$ final hops gives $`Q^2\mathrm{Adv}_{\mathrm{cpa}}`$. ∎

So the client may reuse its key or its randomness. In general it may not reuse both, because the server can then combine two sessions under encryption.

**Proposition B.1 (one key with reused randomness leaks).** There is a refuter with small $\sigma$ for which one key and one $\rho$ leak a chosen predicate of the witness per session, once the server has two true sessions whose witnesses differ in a coordinate that it knows.

*Proof.* Let $R$ hold exactly when $\varphi(w)=1$, for a polynomial $\varphi$ of degree $d\ge 1$ over a field $\mathbb{F}$. The verifier picks a line through $w$ that meets a random point $r$ at a secret place $\alpha$. That is, $\rho=(r,\alpha)$ is uniform with $\alpha\ne 0$, and $\chi=(r-w)/\alpha$. The prover sends the restriction $\eta(X)=\varphi(w+X\chi)$. The verifier accepts a polynomial of degree at most $d$ exactly when $\eta(\alpha)=\varphi(r)$ and $\eta(0)\ne 1$. Every false witness is refuted. Since $\chi$ is independent of $\alpha$, a polynomial other than the restriction agrees with it at $\alpha$ with probability at most $\sigma=d/(|\mathbb{F}|-1)$.

Now take true witnesses $w,w'$ with $`w_i\ne w'_i`$, and their queries $\chi,\chi'$. Both lines reach $r$ at $\alpha$, so the polynomial $`\delta(X)=(w_i-w'_i)+(\chi_i-\chi'_i)X`$ has $\delta(\alpha)=0\ne\delta(0)$. Under one key the server can compute $\eta+h(w)\delta$ blindly, for a bit $h(w)$ of its choice. The client aborts exactly when $h(w)=1$. ∎

## C. The blind refuter

The refuter that names a bad link uses no randomness and never refutes a true witness, so its flip has $\sigma=0$ and one key can serve every session. We add three things to make it fit for a wallet.

The first is a *pad*. Homomorphic ciphertexts are bulky, so the client encrypts only a short key $K$ homomorphically, and does so once. It uploads each witness as $n$ bits, under a pad derived from $K$ and a nonce, and the server removes the pad under encryption. [Katsumata, Nishimaki, Yamada and Yamakawa](https://eprint.iacr.org/2019/623) likewise pair a padded witness with a short proof, in their compact zero-knowledge arguments.

The second is the client's own check. Theorem 1 protects true sessions only, so the client evaluates $R$ in the clear and refuses to start a false one.

The third is an *echo*. The client remembers nothing between its two messages, so the server sends the first one back, and the client must recognize it as one that it has checked. For this the nonce is also a MAC of the statement and the witness, as in the SIV mode of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221). The proof's randomness is derived from the request, as in the resettable zero knowledge of [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022), so a replayed request gets the same bytes.

### Ingredients

**Segments.** We cut the relation into $\ell$ small *segments*, $`R(x,w)=\bigwedge_{j\in[\ell]}R_j(x,w|_{I_j})`$, where segment $j$ reads only the positions $I_j$ of the witness. To make this possible, $w$ consists of the original witness $w_0$ and of *checkpoints*, the intermediate values that the client computes from $(x,w_0)$ during its check. The segments check the checkpoints too, so any $w$ that satisfies them all contains a valid $w_0$.

**Names.** A protocol name $pid$, from a list fixed in the client's code, determines the construction (this one or fold-decrypt), the network, the relation, the sets $I_j$, all parameters and the client's algorithms.

**Symmetric tools.** $F$ is a PRF with 256-bit keys, injectively encoded inputs and outputs of any length. $G$ is a PRG from 256 to $n$ bits, and $G_0$ is a PRG from 256 to 512 bits. Their advantages are $`\mathrm{Adv}_{\mathrm{prf}}`$, $`\mathrm{Adv}_G`$ and $`\mathrm{Adv}_{G_0}`$. The pad for a nonce $\nu$ is $`\mathsf{pad}_K(\nu)=G(F(K;\nu))`$.

**Trapdoor proofs.** The client's proofs use a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) (FOCS 1990; SIAM J. Comput. 1999). The parameters $`pp_{\Pi}`$ are a uniform 512-bit string $y_0$, and a *trapdoor proof* of $\Psi$ under a label is a non-interactive argument, with a random oracle $O$, for "$`\Psi`$, or $G_0(t)=y_0$". Nobody generates a secret, since $y_0$ is a public constant. Whoever found a preimage $t$ could forge proofs, but a uniform $y_0$ almost certainly has none. The simulator picks a $y_0$ that has one.

We require the argument to be perfectly complete and witness indistinguishable, with advantage $`\mathrm{Adv}_{\mathrm{wi}}`$ over many proofs. Every oracle query of a proof starts with its *prefix*, the pair (label, statement). A straight-line extractor reads only the logged queries with that prefix and returns a witness of the disjunction, except with probability $`\delta_{\mathrm{ext}}`$.

### The protocol

**Registration.** The client derives an account key $ak=F(\mathrm{seed};pid,pp,\mathrm{account})$. From separate inputs of $F(ak;\mathrm{reg},\cdot)$ it derives $(s,evk)$, a 256-bit key $K$, the ciphertext $`c_K=\mathsf{Enc}_s(K)`$, the commitment $cm=\mathsf{Com}(s,K;\rho)$ and all their randomness. It publishes $`rk=(evk,c_K,cm,\pi_{wf})`$. Here $`\pi_{wf}`$ is a trapdoor proof, under the label $(\mathrm{reg},pid)$ and with randomness from the same source, that $cm$ opens to $(s,K)$ and that $\mathrm{WF}(evk,c_K;s,K,\xi)$ holds.

The inputs of $ak$ matter. The parameters $pp$ must be fixed in the client's code or authenticated by it, and never taken from the server. If $ak$ did not depend on them, one seed under two values of $y_0$ would use the same witness and the same randomness for two statements, where witness indistinguishability promises nothing. And if $pid$ did not name the construction, the rollback attack on our fold-decrypt, in Proposition G.1(3), would reveal the refuter's $K$ too.

**A session.**

1. The client evaluates $R$ and refuses if it fails. Otherwise it sends $(x,\nu,d)$, where $\nu=F(ak;\mathrm{mac},x,w)$ has 256 bits and $`d=w\oplus\mathsf{pad}_K(\nu)`$.
2. The server computes $`c^{*}=\mathsf{Eval}(evk,\mathsf{FF}_{x,\nu,d},c_K)`$. The *fault finder* $`\mathsf{FF}_{x,\nu,d}(K)`$ removes the pad and returns the least $j$ with $`R_j(x,(d\oplus\mathsf{pad}_K(\nu))|_{I_j})=0`$, or 1 if there is none. Decryption maps every string into $[\ell]$.
3. The server sends $`(x,\nu,d,c^{*})`$, which echoes step 1. The client puts $`w=d\oplus\mathsf{pad}_K(\nu)`$ and aborts unless $\nu=F(ak;\mathrm{mac},x,w)$. It then sends a trapdoor proof $m$ of the statement $`\Phi(cm,x,\nu,d,c^{*})`$: that $cm$ opens to $(s,K)$, and that $`R_j(x,(d\oplus\mathsf{pad}_K(\nu))|_{I_j})=1`$ for $`j=\mathsf{Dec}_s(c^{*})`$. The proof has the label $(\mathrm{ses},pid,x)$ and the randomness $`F(ak;\mathrm{coin},\nu,c^{*})`$. A client that has $d$ streamed to it twice must authenticate the second pass as well, before any output.
4. The server outputs the *open proof* $`\pi^{\circ}=(rk,\nu,d,c^{*},m,\pi_{ev})`$, where $`\pi_{ev}`$ is a perfectly complete argument for step 2, with soundness error $`\delta_{ev}`$. Or it outputs the *wrapped proof*, a perfectly complete zero-knowledge SNARK that $`\pi_{wf}`$ and $m$ verify and that $`c^{*}`$ is the evaluation.

The open proof is long and shows $rk$, which lets everyone link the client's proofs. The wrapped proof hides $rk$, but it verifies random-oracle proofs inside a circuit, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for general computations that query the oracle. So we assume extraction, as is usual for [recursive proofs](../../07-recursion.md).

**Extraction assumption.** The SNARK of the wrapped proof has an extractor with error $`\delta_{ev}`$, and the extractor for the inner proofs still works on what it returns. For non-malleability both extractors must be straight-line, read only the view and the queries of $\mathcal{A}$, and keep their errors beside simulated client proofs. This is because the reductions in that proof run the extractors, but lack the clients' secrets and cannot rewind. The open proof needs no such assumption.

### Security

**Theorem 2 (the blind refuter).** Assume all-keys correctness for the circuits $\mathsf{FF}$. Take one honest $pp$, $n_c$ clients, $n_k$ registered keys and $Q$ requests.

1. The completeness error is at most $`\delta_{wf}+2\mathrm{Adv}_{\mathrm{prf}}`$, and in a true session $m$ verifies for every $`c^{*}`$. The knowledge error of $\pi^{\circ}$ is at most $`\delta_{ev}+2\delta_{\mathrm{ext}}+\mathrm{Adv}_{\mathrm{bind}}+2^{-256}`$.

2. In the stateless game, grade B0 holds with

   ```math
   \varepsilon\le(n_c+2n_k)\mathrm{Adv}_{\mathrm{prf}}+\mathrm{Adv}_{G_0}+\mathrm{Adv}_{\mathrm{wi}}+n_k(\delta_{wf}+\mathrm{Adv}_{\mathrm{hide}}+\mathrm{Adv}_{\mathrm{cpa}})+Q\,\mathrm{Adv}_G+\frac{Q}{2^{256}}+\frac{Q^2}{2^{257}}.
   ```

   The simulator reads no part of $w$, sets only $y_0$, and neither observes nor programs $O$.

3. In the same game, $\pi^{\circ}$ is non-malleable with $`\delta_{nm}\le\varepsilon+\delta_{ev}+2\delta_{\mathrm{ext}}+n_k\mathrm{Adv}_{\mathrm{hide}}+3\mathrm{Adv}_{\mathrm{bind}}+2^{-256}`$, where $\varepsilon$ covers the extractor's time.

4. Under the extraction assumption, (1) and (3) hold for the wrapped proof. With the honest server, the wrapped proof can be simulated from $x$ alone, by the SNARK's zero knowledge.

Notice what each bound lacks. Soundness has no term for the secrecy of the encryption, and hiding has none for the soundness of the server's proof.

*Proof of (1).* After step 1 every segment holds, and $`\mathsf{Dec}_s`$ is total, so $\Phi$ is true for every string $`c^{*}`$. The proof $`\pi_{wf}`$ exists whenever the keys are well formed. Two PRF hops make their randomness uniform, and then they fail with probability at most $`\delta_{wf}`$.

For soundness, at most $2^{256}$ of the $2^{512}$ strings have a preimage under $G_0$, and we discard the event that $y_0$ is one of them. Extract $(s,K,\rho,\xi)$ from $`\pi_{wf}`$ and $(s',K',\rho')$ from $m$. Both open $cm$, so $(s,K)=(s',K')$ unless binding breaks. Output $`w'=d\oplus\mathsf{pad}_K(\nu)`$. Except with probability $`\delta_{ev}`$, the ciphertext $`c^{*}`$ is the evaluation, and all-keys correctness gives $`\mathsf{Dec}_s(c^{*})=\mathsf{FF}_{x,\nu,d}(K)`$. If $R(x,w')=0$, this is the index of a violated segment, which contradicts $\Phi$.

*Proof of (2).* The client uses its secrets to test the echo and to make its proofs. We remove these two uses in turn. After that nothing is decrypted, and ordinary IND-CPA security applies.

A false first step is refused before any secret is used and before $x$ is sent. Call $(x,w)$ *released* under $ak$ once step 1 has answered it, and call that answer *logged*.

In game 1 we replace $F(\mathrm{seed};\cdot)$ and then each $F(ak;\cdot)$ by random functions, at cost $`(n_c+n_k)\mathrm{Adv}_{\mathrm{prf}}`$. Distinct keys and branches are now independent. So are any keys of the same seed under another $(pid,pp)$, which a reduction can run by itself without changing the bounds. Write $f$ for the $\mathrm{mac}$ branch.

In game 2, step 3 aborts exactly when $(x,\nu,d)$ is not logged. A logged triple decrypts to its own $w$ and passes the real test. So take an unlogged triple that passes the real test, with $`w'=d\oplus\mathsf{pad}_K(\nu)`$. If $(x,w')$ had been released with the answer $(\nu_0,d_0)$, then $\nu=\nu_0$ and $`d=w'\oplus\mathsf{pad}_K(\nu_0)=d_0`$, and the triple would be logged. Hence $(x,w')$ is unreleased. In game 2 the value $f(x,w')$ is then independent of $K$ and of the view so far, and equals $\nu$ with probability $2^{-256}$. The games are identical until this happens, so the cost is $Q2^{-256}$. The rule for aborting no longer uses $K$.

In game 3 we halt when two released pairs of one key share $\nu$, at cost $Q^2/2^{257}$. Now $\nu$ determines $(x,d)$, and $ak$ fixes $(pid,pp,cm)$. So each distinct statement is proved with its own uniform randomness, and a repeated request repeats its bytes.

In game 4 we set $y_0=G_0(t)$ for a uniform $t$, at cost $`\mathrm{Adv}_{G_0}`$. In game 5 we make every $`\pi_{wf}`$ and $m$ with the witness $t$. When all keys are well formed, both witnesses are valid for every statement, by (1). A reduction that outputs 0 otherwise shows that the cost is $`\mathrm{Adv}_{\mathrm{wi}}+n_k\delta_{wf}`$. Nothing is decrypted any more.

The secrets can now be peeled away. In game 6 each $cm$ becomes $\mathsf{Com}(0;\rho)$, since $\rho$ is used nowhere else. In game 7 each $c_K$ becomes $`\mathsf{Enc}_s(0)`$, since $s$ is used only for $evk$ and $c_K$. In game 8 each $F(K;\cdot)$ becomes a random function, since $K$ is used nowhere else. These cost $n_k$ times $`\mathrm{Adv}_{\mathrm{hide}}`$, $`\mathrm{Adv}_{\mathrm{cpa}}`$ and $`\mathrm{Adv}_{\mathrm{prf}}`$. The pads of distinct released pairs now have independent uniform seeds, and in game 9 we replace them one at a time by uniform strings, at cost $`Q\,\mathrm{Adv}_G`$.

In game 9 a new true request gets a uniform $(\nu,d)$, an equal request gets the old answer, and step 3 uses only the log and $t$. This is the simulator.

*Proof of (3).* Work in game 9, and view $\mathcal{Z}$ and the simulator as one oracle machine. Primes mark the parts of the forged proof. Call a prefix *fresh* if no honest proof uses it. All queries with a fresh prefix were made by $\mathcal{A}$, so the extractor can run on the log of $\mathcal{A}$. The prefix of $m'$ is fresh, because $(pid',x')$ belongs to no true session. The prefix of $`\pi'_{wf}`$ is fresh if $cm'$ is not an honest commitment, because $cm'$ is part of its statement. Discard the two extraction failures.

Let $T$ be the event that extraction on a fresh prefix returns a preimage of $y_0$. It can be computed from the view and the queries of $\mathcal{A}$, which every reduction in games 3 to 9 can see. It has probability at most $2^{-256}$ in game 3, and so at most $2^{-256}+\varepsilon$ in game 9. Discard $T$.

Suppose that $cm'$ is an honest commitment. Extraction from $m'$ opens it. An opening to a nonzero value breaks binding, since the reduction knows the opening to zero. For an opening to zero, switch all honest commitments to a fixed nonzero value, at cost $`n_k\mathrm{Adv}_{\mathrm{hide}}`$. The event can still be tested, and now it breaks binding. If $cm'$ is not an honest commitment, both proofs yield real witnesses, and the argument of (1) gives $w'$ at cost $`\mathrm{Adv}_{\mathrm{bind}}+\delta_{ev}`$.

*Proof of (4).* The assumption supplies $`(rk,\nu,d,c^{*},m)`$ and the witnesses of the inner proofs, and the arguments above turn them into a witness of $R$. The honest server holds a valid witness of the wrapped relation, so zero knowledge applies. ∎

### What still leaks

Theorem 2 lets the server see refusals and repeats, and each can carry a secret bit. Suppose the client fetches a path privately from a table. If the adversary corrupts every entry at an odd position, a refusal tells it that the client's position is odd. [Colombo et al.](https://eprint.iacr.org/2023/297) study this kind of selective failure in private information retrieval. The fetch must therefore be authenticated, or checked against a verified root, with an outcome that does not depend on the secret position.

Repeats leak in a similar way. If an entry has two valid encodings, the adversary can switch encodings at the odd positions between two attempts, and see whether the request repeats. So $w_D$ must be unique given $x$, $w_P$ and the position, as a path under an authentic root is. Alternatively, a client with a source of randomness can append to $w_0$ a salt of 256 fresh bits that $R$ ignores, which makes equal requests unlikely.

Without the client's own check, or the echo test that ties step 3 to it, our protocol would leak far more.

**Proposition C.1 (the check and the echo are needed).** Suppose that step 3 runs on an unchecked $w$ with exactly one violated segment $j_0$, which the server knows, that $\ell\ge 2$, and that evaluation is correct on circuits that select an index by one bit of $K$. Then 256 requests reveal $K$, and with it the witness of every session of $rk$.

*Proof.* The client can prove $\Phi$ exactly when $`\mathsf{Dec}_s(c^{*})\ne j_0`$. In request $i$, the server evaluates on $c_K$ a circuit that outputs $j_0$ exactly when bit $i$ of $K$ is 1. ∎

So beyond grade T the check cannot be dropped, and in this protocol $T_C\ge T_R$.

### Comparison with verify-then-decrypt

Here is a sketch of the usual route. The server sends an encryption of $b$ with a succinct proof of evaluation. The client verifies that proof, and then proves that the ciphertext decrypts to 1. Such a client needs no check of its own, and should reach grade B in time $\tilde{O}(n)+\mathrm{poly}(\lambda,\log N)$, for $N$ gates and security parameter $\lambda$. Our page on [proofs of encrypted computation](encrypted-run-proofs.md) credits the prior work. Its Theorem 2 is a form of this for leveled evaluation, given its proof tools and a circuit fixed in the client's code. There a false session leaks only the bit 0 and repeats, and the client's time grows with the depth. Its server is cheap only for shallow, wide circuits, which hash chains are not.

The blind refuter's client is asymptotically slower, since it evaluates $R$. In return its privacy does not rest on the soundness of a SNARK, its download is small, and the server's proof can wait to be batched with others.

Finding a violation under encryption has another role in the literature, as a tool for proving succinct arguments sound. See [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967) and [Jin, Kalai, Lombardi and Mathialagan](https://eprint.iacr.org/2024/2015).

## D. The converse

A refuter gives private delegation. Does private delegation give a refuter? In a weak sense it does, by the trick of the classic proof that two graphs are not isomorphic. To be convinced that $\varphi(z)=0$, secretly run the client either on $z$ or on an input known to be true, and ask the server which it was. If $z$ is false, the server can tell by whether it ends up with a valid proof. If $z$ is true, hiding says that it can only guess. This is part (a) of the theorem below. It follows [Chung, Kalai and Vadhan](https://eprint.iacr.org/2010/241), and [Applebaum, Ishai and Kushilevitz](https://doi.org/10.1007/978-3-642-14165-2_14) (ICALP 2010), who turn secrecy into soundness in the same spirit.

Part (b) says that the client can even make the server compute for it in secret. It guesses the value $y$ of $\varphi(z)$ and asks for a proof that the guess is right. Whether a proof comes out tells it the answer. But a wrong guess makes a false session, which may leak $z$. So the client splits $z$ into shares, any one of which is harmless, and starts over with a fresh sharing after each wrong guess. The result is a *private evaluation*: the client learns $\varphi(z)$, and the view of a server that follows the protocol can be simulated without $z$.

Throughout this section the opening $(u,\rho)$ of a commitment relation lies in $w_C$, the separation condition holds, and $`\mathrm{Adv}_{\mathrm{hide}}`$ covers the time of the simulator. The client is cut off at time $T_C$, registration included. Put $`\delta=\max(\delta_c,\delta_k+\mathrm{Adv}_{\mathrm{bind}})`$. By completeness and Lemma A.1, the bit $a$ that says whether the honest server's proof is accepted equals $b$, except with probability $\delta$.

**Theorem 3 (converse).** (a) Take a delegation for $`R_{\varphi}`$ with grade-T error $\varepsilon$ over $\lambda$ clients, and a known $u_1$ with $\varphi(u_1)=1$. Then "$`\varphi(z)=0`$" has an interactive argument, given $pp$ as a common string. It has verifier time $`\lambda(T_C+T_{\mathrm{com}})`$, prover time $\lambda(T_S+T_V)$, completeness error $\lambda\delta$ and soundness error $`2^{-\lambda}+\varepsilon+\lambda\mathrm{Adv}_{\mathrm{hide}}/2`$.

(b) Let $z$ be shared as $(z_1,\ldots,z_k)$, $k\ge 2$, where the distribution of each single share does not depend on $z$. Let $\varphi(z)=\mathsf{Rec}(\varphi_1(z_1),\ldots,\varphi_k(z_k))$, with one-bit functions $\varphi_i$. Take a delegation for the relation "$`x=(i,\mathsf{Com}(z_i,y;\rho))`$ and $\varphi_i(z_i)=y$", with $w=w_C$ and grade-S error $\varepsilon$ over $\bar{Q}=\lambda 2^{k+1}$ sessions. Then $\varphi$ has a private evaluation with privacy error $`\varepsilon+\bar{Q}(\delta+\mathrm{Adv}_{\mathrm{hide}})`$ and correctness error $\bar{Q}\delta+2^{-\lambda}$. Outside an event of probability $\bar{Q}\delta$, it runs as a process with at most $2^k-2$ sessions on average, plus one evaluation of $\varphi_k$ in the clear. By Lemma A.2, grade T suffices if each session runs a fresh client, which registers after its input is fixed.

*Proof of (a).* In each of $\lambda$ runs the verifier draws a bit $\beta$, puts $u=u_1$ if $\beta=1$ and $u=z$ otherwise, and runs a fresh client on $x=\mathsf{Com}(u;\rho)$. The prover plays the server, runs $\mathsf{Verify}$ and returns $a$. The verifier accepts if $a=\beta$ in every run. If $\varphi(z)=0$ then $b=\beta$, which gives completeness.

If $\varphi(z)=1$, all sessions are true, and we pass to the ideal world at cost $\varepsilon$. There $\rho$ is used only in $x$. Replace each $x$ by $\mathsf{Com}(u_1)$. This changes nothing when $\beta=1$, and so costs $`\mathrm{Adv}_{\mathrm{hide}}/2`$ per run. The prover's view is now independent of the bits $\beta$.

*Proof of (b).* The client shares $z$. For $i=1,\ldots,k-1$ it draws a uniform bit $y_i$, runs a session on $(z_i,y_i)$ and receives $a$. If $a=0$ it restarts with a fresh sharing. After $k-1$ acceptances in a row it sends $z_k$ in the clear, receives $\varphi_k(z_k)$ and outputs $`\mathsf{Rec}(y_1,\ldots,y_{k-1},\varphi_k(z_k))`$. It gives up after $\bar{Q}$ sessions.

Game $H_1$ steers by $b$ instead of $a$, at cost $\bar{Q}\delta$. There each $b$ is a uniform bit, independent of the past and of all shares, because $y_i$ is. So we may draw $b$ first and set $y_i=\varphi_i(z_i)\oplus b\oplus 1$. A finished run has $y_i=\varphi_i(z_i)$ and is correct. Let $e_j$ be the mean number of uniform bits drawn until $j$ ones come in a row. Then $e_0=0$ and $`e_j=e_{j-1}+1+e_j/2`$, so $`e_{k-1}=2^k-2`$. By Markov's inequality a block of $2^{k+1}$ bits holds $k-1$ ones in a row with probability at least $1/2$, and $\lambda$ independent blocks all fail with probability at most $2^{-\lambda}$.

Game $H_2$ is the ideal world for the environment that runs $H_1$ with the honest server, and costs $\varepsilon$. Game $H_3$ commits to zero in true sessions, whose $\rho$ is used only in $x$. Since $b$ is drawn first, this costs $`\bar{Q}\mathrm{Adv}_{\mathrm{hide}}`$. In $H_3$ a sharing enters the view through at most one share: that of its false session, or else $z_k$. The index of this share depends only on the bits $b$, which are independent of the sharing. So the share can be taken from a sharing of zero without changing the distribution. ∎

Polynomials of low degree and table lookups both have sharings of the kind that (b) needs. Below, the *formal* degree of a circuit is the degree of its polynomial before any simplification by $X^2=X$.

**Corollary D.1 (polynomials and lookups).** (i) Let a circuit compute a polynomial $`\hat{\varphi}\in\mathbb{F}_2[X_1,\ldots,X_n]`$ of formal total degree at most $d$. Then Theorem 3(b) applies with $k=d+1$ and shares of $tn$ bits, where $2^t\ge d+2$.

(ii) Take a two-party distributed point function, such as that of [Boyle, Gilboa and Ishai](https://eprint.iacr.org/2018/707), with key-privacy advantage $`\mathrm{Adv}_{\mathrm{dpf}}`$. Then Theorem 3(b) applies to looking up one entry in a table of bits, with $k=2$ and extra error $`\bar{Q}\mathrm{Adv}_{\mathrm{dpf}}`$. If the client reads only a digest of the table, and all communication is below the table's size, this is single-server private information retrieval. That implies oblivious transfer, by a theorem of [Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10).

*Proof.* (i) The shares are points on a random line through $z$. Take distinct nonzero $`a_1,\ldots,a_{d+1}\in\mathbb{F}_{2^t}`$ and a uniform vector $v$ over that field, and put $z_i=z+a_iv$, which is uniform. The polynomial $\hat{\varphi}(z+Xv)$ has degree at most $d$, so $\hat{\varphi}(z)=\sum_il_i\hat{\varphi}(z_i)$ with Lagrange coefficients $l_i$. To get bits, pick $\vartheta$ of trace 1 and put $\varphi_i=\mathrm{Tr}(\vartheta l_i\hat{\varphi})$. Since $`\hat{\varphi}(z)\in\mathbb{F}_2`$, these bits sum to it.

(ii) The shares are the two keys of the point function, whose expansions are bit vectors that sum modulo 2 to the unit vector at the secret position. Let $\varphi_i(z_i)$ be the inner product modulo 2 of the table with the expansion of $z_i$. The last step in the proof of (b) now replaces one key per sharing, at cost $`\mathrm{Adv}_{\mathrm{dpf}}`$ each. ∎

Part (a) says that a client which hides its input from malicious servers is a verifier of refutations, even if it never verifies the server's evaluation. It is a converse to Theorem 1 in kind only, since its refuter is interactive and imperfectly complete. An honest refutation involves false sessions, so under grade T each key is used once.

Both parts are informative only when the client's total time is below the time to evaluate $\varphi$. That excludes our two constructions, whose clients check the witness themselves. In (b) the total includes $\mathsf{Rec}$ and $2^{k-1}$ sharings on average, and the server's time is that of the delegation for the $\varphi_i$. Neither part bounds the server's cost from below. And Corollary D.1(i) takes about $2^{d+1}$ sessions, so it is vacuous for hash functions, whose formal degree is enormous.

## E. Fold-decrypt, with a local proof in reserve

A lattice ciphertext is a pair $(a,b)$ modulo $q$, and its *phase* under a key $s$ is $b-as$. In the encryption that we use, the plaintext is the parity of the phase, taken between $-q/2$ and $q/2$. Every pair has a phase under every key, honest or not. So a hash commitment to some ciphertexts, together with a commitment to any key, is a commitment to a string of bits.

The server runs the prover of an ordinary interactive proof under encryption. In each round it commits to the resulting ciphertexts, and hashes the commitment to get the challenge. If the verifier of this *inner proof* would accept the committed bits, its soundness gives us a witness, however the ciphertexts were made. So nobody has to prove the evaluation, or even that the keys are well formed.

It remains to show that the verifier would accept. We take an inner proof whose verifier needs only three linear forms of the bits. Phases are linear in the ciphertext, so the server can apply these forms to the ciphertexts themselves. We call the result the *fold*. The server proves that it folded the committed ciphertexts correctly, which is only a linear statement. The client proves, in zero knowledge, that the fold decrypts under the committed key to values that satisfy the verifier. The decrypted values appear in public only under random masks, with rejection sampling so that they reveal nothing.

There are two difficulties. The first is that $q$ is odd, so a sum of phases loses its parity when it wraps around. Take $q=17$, with phases from $-8$ to 8. The phases 3 and 4 encrypt 1 and 0, and their sum 7 encrypts 1, as it should. The phases 7 and 6 also encrypt 1 and 0, but their sum 13 wraps to $-4$, which encrypts 0. So the proof must also show that all the phases are small. For this the fold includes random subset sums of the phases, which are unlikely all to be small if any one phase is large, as in the proofs of shortness of [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759).

The second difficulty is the reaction. The server can make the client's statement false, and can make that depend on a secret bit. So the client's last message is an OR of two *branches*: the *decryption proof* $\mathsf{B}$ just described, and a *local proof* $\mathsf{A}$ that the client could make without help. The client tests its statement in private, proves $\mathsf{B}$ if it can, and otherwise proves $\mathsf{A}$. Either way it fakes the other branch, and answers after the same delay.

To let the client fake one branch but not both, we hash each branch's transcript to get the other's last challenge. The client finishes the transcript of the real branch first, and so learns the other's challenge in time to fake it. This is the sequential OR of [Abe, Ohkubo and Suzuki](https://doi.org/10.1007/3-540-36178-2_26), which [Fischlin, Harasser and Janson](https://eprint.iacr.org/2020/271) analyze and [Abe et al.](https://eprint.iacr.org/2021/135) generalize. [Fouque et al.](https://eprint.iacr.org/2023/334) and [Abe et al.](https://eprint.iacr.org/2024/1766) give OR compositions for proofs with many rounds. [Goel, Hall-Andersen, Kaptchuk and Spooner](https://eprint.iacr.org/2022/1419) build such an OR, through a partially binding commitment, on a fact that we also use: simulating a short proof can be much faster than proving it. They apply it to Aurora and to a variant of Fractal, among others.

### E.1 Objects

**Fields and lifts.** Let $q$ be an odd prime and $`\mathbb{E}=\mathbb{F}_{q^3}`$. For $v$ over $`\mathbb{Z}_q`$, write $\tilde{v}$ for its centered lift to the integers, $`\Vert v\Vert=\Vert\tilde{v}\Vert_{\infty}`$ for its norm, and $\mathrm{Par}(v)=\tilde{v}\bmod 2$ for its parity.

The inner proof works over the binary field $`\mathbb{K}=\mathbb{F}_2[T]/(f)`$, where $f\in\mathbb{Z}[T]$ is monic of degree $\lambda$ and irreducible modulo 2. To apply its linear forms to ciphertexts, we lift them to the integers too. For $\alpha\in\mathbb{K}$, write $[\alpha]$ for the integer polynomial with the same bits $\alpha^{(a)}$ as coefficients. We identify polynomials of degree below $\lambda$ with their coefficient vectors. As indices, $a,b,n$ run over coefficients, $i$ over rows and $k$ over columns.

Two constants measure how large a product of lifts can be after reduction by $f$. Let $`\phi_{c,n}`$ be coefficient $n$ of the remainder $`T^c\ \mathrm{rem}\ f`$ over $\mathbb{Z}$, and put

```math
w_1=\max_n\sum_{a,b<\lambda}|\phi_{a+b,n}|,\qquad w_2^2=\max_n\sum_{a,b<\lambda}\phi_{a+b,n}^2.
```

**Rows.** A *row* is one ciphertext, a pair $`(a,b)\in(\mathbb{Z}_q^{n'})^2`$. Its $n'$ phases under $`s\in\mathbb{Z}_q^{n'}`$ are $b-\mathrm{Rot}(a)s$. Here $\mathrm{Rot}$ is a fixed linear map from vectors to matrices, which for Ring-LWE gives the matrix of multiplication by $a$. The phases of $M$ rows form a matrix $\mu$.

**Round-by-round errors.** Challenges will come from a hash, so a cheater can retry any round, and we need to bound its luck in each round separately. We use the definition of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). A public-coin protocol has *knowledge error* $\epsilon$ if there is a set of *doomed* partial transcripts with three properties. The empty transcript is doomed. A full doomed transcript is rejected. And for a doomed transcript and any next message, either a uniform challenge keeps it doomed except with probability $\epsilon$, or an efficient extractor outputs a witness from the transcript and the message. *Soundness error* is the case with a false statement and no extractor.

**The inner proof.** $\mathsf{P}$ is a public-coin protocol for $R$ with knowledge error $\epsilon_P$. Its messages are the rows of a bit matrix $`W\in\mathbb{F}_2^{M\times n'}`$, sent in rounds, with a challenge after each round. From $x$ and the challenges the verifier computes a constant $c_0\in\mathbb{K}$ and vectors $`\alpha_{jl},\gamma_{jl}`$ over $\mathbb{K}$, which weight the rows and the columns. They define three linear forms,

```math
v_j(W)=\sum_{l,i,k}\alpha_{jli}\gamma_{jlk}W_{ik},\qquad j=1,2,3,
```

in each of which at most $L$ values of $l$ give a nonzero weight to any one cell $(i,k)$. The verifier accepts exactly when $v_1v_2+v_3+c_0=0$.

**Committed vectors.** Server and client each commit to a vector and prove statements about it. A commitment scheme here consists of strings that the verifier reads at a few positions, an efficient total map $\mathrm{val}$ from strings to vectors over $`\mathbb{F}_q`$, and a public-coin argument for statements about $\mathrm{val}$. Think of Reed–Solomon codewords, with $\mathrm{val}$ as the decoder.

The server's scheme $\mathsf{SC}$ need not hide anything, and has soundness error $\epsilon_S$. The client's scheme $\mathsf{B}$, whose argument is the decryption proof, is hiding. It has error $`\epsilon'_B`$ in its early rounds and $\epsilon_B$ in the last.

Since $\mathrm{val}$ has a single value, we work within the unique-decoding radius. Beyond it a string decodes to a list. An out-of-domain sample would then have to single out one candidate for each commitment, or every error would grow by the sizes of the lists, and our theorems do not cover that case.

**The local proof.** $\mathsf{A}$ is an argument of the same kind for a *local relation* $R_A(x,w_A)$ on the same statement $x$. Its knowledge error is $`\epsilon'_A`$ in the early rounds and $\epsilon_A$ in the last. In fold-decrypt a session is true when $R_A(x,w_A)=1$, and the errors $\delta_k$ and $`\delta_{nm}`$ of Theorem 4 refer to the disjunction of $R$ and $R_A$.

$R_A$ may be $R$ itself. We let it differ so that each prover can use a form of the claim that is cheap for it, since what is cheap under encryption need not be cheap for the client. But a proof shows only a witness for one relation or the other. If they used different hashes, a commitment in $x$ could be opened under either, and binding would have to hold across the two. So an application needs both to use the same hash. We price $R_A=R$, with BLAKE3 for both provers.

**The oracle.** $H$ is a random oracle that neither relation calls. Every query starts with $x$ and a type. Strings are committed by Merkle trees whose queries name their position, and transcripts are hash chains. Digests have 256 bits, and an input holds at most two of them. Section H prices $H$ as BLAKE3, which both relations compute. To treat its calls under other labels as an independent oracle is [an assumption](../../conventions.md#hashes).

A challenge is one answer of $H$, of whatever length, and is exactly uniform on its range. Suppose instead that it has $a$ integers, each reduced from a string with $t$ more bits than its range needs. No value is then more than $(1+2^{-t})^a$ times as likely. So each round error in Theorem 4 and Lemma E.5 grows by at most that factor, which is below 1.004 for $a=218$ and $t=16$. The proof of Lemma F.1 holds for each value of the challenges, so privacy loses nothing.

**Faking a branch.** A proof in branch $`\mathsf{X}\in\{\mathsf{A},\mathsf{B}\}`$ has three parts. The first is a transcript $tr_X$, whose early challenges come from $H$ and which ends in a fresh 256-bit salt, even when the proof is faked. The second is a last challenge $c_X\in[n_X]^{\theta_X}$, a list of $\theta_X$ positions to query. The third is the opening of those positions. We require the last check to be *local*, so that each position passes or fails by itself: $tr_X$ and its strings fix a set $J\subseteq[n_X]$, and $c_X$ is accepted exactly when it lies in $J^{\theta_X}$.

The two branches are faked in different ways. The client need not start $\mathsf{A}$ until it knows whether to fake it, so it can simulate from the statement and the last challenge alone. But it commits to its key under $\mathsf{B}$ in its first message, before it can know whether its statement will be true. So it must be able to start $\mathsf{B}$ honestly and *equivocate* late, finishing an accepting proof whether or not the statement holds.

We call $\mathsf{A}$ *$`\zeta_A`$-equivocable* if there is an algorithm $`\mathsf{Sim}_A(x,c)`$, which queries $H$ without programming it, with two properties. It always outputs an accepting proof. And for a true $(x,w_A)$ and a uniform $c$, the advantage between this proof and the real proof with last challenge $c$ is at most $\zeta_A$.

We call $\mathsf{B}$ *strongly $\zeta_B$-equivocable* if, for any statement, its prover makes all the early messages without knowing $c$, an algorithm $`\mathsf{Eqv}_B(c)`$ completes them to an accepting proof, and the advantage between the following two worlds is at most $\zeta_B$. In both, the adversary picks a vector $u$ and receives a commitment $cm$. It then picks one statement $X$, the value of the hash chain, and a flag, which may be 0 only if $X(u)$ holds. The challenge $c$ is uniform.

- World 0 commits to $u$. It returns the real proof if the flag is 0, and $`\mathsf{Eqv}_B(c)`$ if the flag is 1.
- World 1 commits to zero and always returns $`\mathsf{Eqv}_B(c)`$.

Section F proves both properties for an argument of Ligero type.

### E.2 The protocol

The client must show that the fold decrypts well without showing the result, which depends on its witness and its key. So it publishes each secret integer under a mask. To hide a number between $-1$ and 1, say, add a mask that is uniform in $[-11,11]$, and release the sum only if it falls in the *box* $[-10,10]$. Whatever the number was, each of the 21 values in the box comes from exactly one of the 23 masks. Neither the sum nor a rejection says anything about it.

Four vectors are hidden in this way. The first two make up the fold.

| Secret vector | What it is for | Intended bound | Sent as | Bound of its box |
| --- | --- | --- | --- | --- |
| $z$: subset sums of the phases | To show that the phases are small | $\beta_1$ | $t=z+y$ | $B_1$ |
| $Z$: the three linear forms, over the integers | Its parities are $v_1,v_2,v_3$ | $\beta_3$ | $t'=Z+p+2h$ | $B_3$ |
| $\Delta$: the inner verifier's test, over the integers | It is even when the test passes | $\beta_4=4w_1+3$ | $\omega=\Delta+2h'$ | $B_4$ |
| $\Gamma(h,h')$: subset sums of two masks | To show that those masks are small | $\beta_e$ | $e=\Gamma(h,h')+y'$ | $B_2/2$ |

The mask of $Z$ is split into bits $p$, which hide its parities, and an even part. The mask of $\Delta$ is even, so that everyone can see from $\omega$ that $\Delta$ is. The last line is needed because 2 is invertible modulo $q$, so an unbounded $h'$ could turn any $\Delta$ into an even $\omega$.

The masks $h$ and $h'$ have bounds $B_h$ and $`B_{h'}`$, with $B_3+\beta_3\le 2B_h$ and $`B_4+\beta_4\le 2B_{h'}`$. The bounds $B_2$ and $B_4$ are even, and every bound is below $q/2$. A rejection would send even an honest session to the local proof, so the client may bring $\bar{k}$ independent *mask sets* and use the first that works.

**Registration.** The client publishes $`rk=(evk,\mathsf{Enc}_s(K))`$, derived from $ak$ as in Section C but under a $pid$ of its own, with no proof that the keys are well formed. Here $evk$ includes keys for packing many values into one ciphertext. The server's results end up under one part of the secret key, a vector in $`\mathbb{Z}_q^{n'}`$ that we also write as $s$. Each session uses fresh randomness, each step answers once, and a client runs one session at a time.

**Step 0.** The client holds $w$ and all of $w_A$. It evaluates $R_A$ and refuses if that fails. It sets a private bit $\mathsf{Fail}=0$, which will record whether it needs the local proof.

**Message 1: the client commits.** The client sends $x$, a uniform 256-bit $\nu$, the padded witness $d=w\oplus F(K;\nu)$, and a $\mathsf{B}$-commitment $cm$ to $s$ and the mask sets. A set holds the uniform integer vectors

```math
y\in[-B_1-\beta_1,B_1+\beta_1]^{\kappa},\qquad p=(p_1,p_2,p_3)\in\{0,1\}^{3\lambda},\qquad h\in[-B_h,B_h]^{3\lambda},
```

```math
h'\in[-B_{h'},B_{h'}]^{\lambda},\qquad y'\in[-B_2/2-\beta_e,B_2/2+\beta_e]^{r_e},
```

where $\kappa$ and $r_e$ count the two kinds of subset sums. It also holds the remainder $`p_{12}`$ and the quotient $`p'_{12}`$ of the polynomial $p_1p_2$ by $f$, with $\lambda$ and $\lambda-1$ coefficients.

Hashing the commitment gives each set a bit matrix $\Gamma$ of size $r_e\times 4\lambda$, and the client computes $e=\Gamma(h,h')+y'$ over $\mathbb{Z}$. It sends $e$ if $\Vert\Gamma(h,h')\Vert\le\beta_e$ and $\Vert e\Vert\le B_2/2$. Otherwise it sends a uniform $e$ from the same box, and privately *flags* the set. It never restarts.

**Message 2: the server proves and folds.** The server removes the pad and runs the prover of $\mathsf{P}$ under encryption, by any means that it likes. It commits to the rows of each round with $\mathsf{SC}$, and draws the challenges from the hash chain that starts at message 1.

One more query gives bit vectors $`u_j,u'_j`$ for $j\le\kappa$, which pick the subsets, and signs $`\eta_i,\eta'_k,\sigma_{ia},\sigma'_{kb}\in\{\pm 1\}`$. Signs change no parity, but random ones make a sum grow only about as the square root of its length. With *coefficient signs* they are all independent. With *row signs*, a simpler choice that needs a larger $q$, we take $`\sigma_{ia}=\sigma_i`$ and $`\sigma'_{kb}=\sigma'_k`$. Over any ring, define

```math
z_j(\mu)=\sum_{i,k}u_{ji}u'_{jk}\eta_i\eta'_k\mu_{ik},\qquad Z_{j,n}(\mu)=\sum_{i,a,k,b}\sigma_{ia}\sigma'_{kb}\,\phi_{a+b,n}\Big(\sum_l\alpha_{jli}^{(a)}\gamma_{jlk}^{(b)}\Big)\mu_{ik}.
```

Here $`Z_{j,n}`$, for $j=1,2,3$ and $`n<\lambda`$, is coefficient $n$ of the form $v_j$, written out bit by bit with signs inserted. By linearity $`(z,Z)(\mu)=b^{*}-A^{*}s`$, a vector of $\kappa'=\kappa+3\lambda$ entries, where $`(A^{*},b^{*})`$ can be computed without the key. The matrix $`A^{*}`$ is large, so the server sends in its place the *advice*, a packed ciphertext of $(z,Z)$ that nobody checks. It also sends the value $st$ of the hash chain and the constant $c_0$.

**Message 3: the client decrypts and masks.** The client decrypts the advice to centered integer vectors $(\hat{z},\hat{Z})$. For each set it computes, over $\mathbb{Z}$,

```math
t=\hat{z}+y,\qquad t'=\hat{Z}+p+2h,\qquad\tau=t'\bmod 2,
```

```math
\Delta=\big((\tau_1+p_1)(\tau_2+p_2)-\tau_3-p_3-[c_0]\big)\ \mathrm{rem}\ f,\qquad\omega=\Delta+2h'.
```

Modulo 2 we have $`\tau_j+p_j=\hat{Z}_j`$, which should be $v_j$, and then $\Delta$ is the inner verifier's $v_1v_2+v_3+c_0$. A set is *ok* if $\Vert\hat{z}\Vert\le\beta_1$, $\Vert\hat{Z}\Vert\le\beta_3$, $\Delta$ is even, and $t,t',\omega$ lie in their boxes. The client sends $(\iota,t,t',\omega)$ for the first ok set $\iota$.

If no set is ok, the client sets $\mathsf{Fail}=1$ and makes up a message that looks the same: uniform $t$ and $t'$ and a uniform even $\omega$ in their boxes, and the index $\iota\in[\bar{k}]$ with probability

```math
\psi_{\iota}=\frac{(1-a_0)^{\iota-1}a_0}{1-(1-a_0)^{\bar{k}}}.
```

The constant $a_0$, given in Lemma E.4, is the probability that a set is ok when the advice is good.

A flagged set is of no use for a real proof, since its $e$ was made up. The client follows one of two rules.

- *Rule 1.* Flags do not affect message 3. If set $\iota$ is flagged, the client sets $\mathsf{Fail}=1$.
- *Rule 2.* Flagged sets are not ok, so a spare set can replace them. In $\psi$, the constant $a_0$ becomes $a_0a_e$, with $a_e=((B_2+1)/(B_2+2\beta_e+1))^{r_e}$.

**Message 4: one equation for the fold.** The advice proves nothing, so $(t,t')$ must still be tied to the committed rows. Now that they are fixed, one random combination of the $\kappa'$ equations will do. The chain absorbs $c_0$ and message 3 and gives $g\in\mathbb{E}$. With $\vec{g}=(1,g,\ldots,g^{\kappa'-1})$, the server sends $`a'=\vec{g}^{\top}A^{*}`$ and $`b'=\vec{g}^{\top}b^{*}`$. The chain absorbs these and forks. One continuation serves the argument of $\mathsf{SC}$. The other starts $tr_B$, which also absorbs $cm$ and $e$.

The server's statement $X_S$ is that $(a',b')$ is this fold of the committed rows. The client's statement $X_B$ has four clauses, about $s$ and set $\iota$, all modulo $q$.

1. The masked values match the fold: $\langle a',s\rangle-\langle\vec{g},(y,p+2h)\rangle=b'-\langle\vec{g},(t,t')\rangle$.
2. The masks are as claimed: $p\circ p=p$, where $\circ$ is the entrywise product, and $e=\Gamma(h,h')+y'$.
3. The committed product is right: $`p_1p_2=p_{12}+fp'_{12}`$ in $`\mathbb{F}_q[T]`$. The argument $\mathsf{B}$ tests this at a random point of $\mathbb{E}$, in an early round whose error $(2\lambda-2)/q^3$ is counted in $`\epsilon'_B`$.
4. The vector $\omega$ masks $\Delta$: with $\tau=\mathrm{Par}(t')$, we have $`\omega=(\tau_1\tau_2+\tau_1p_2+\tau_2p_1)\ \mathrm{rem}\ f+p_{12}-\tau_3-p_3-[c_0]+2h'`$.

The client tests $X_B$ exactly, and sets $\mathsf{Fail}=1$ if it is false.

**Message 5: the OR.** The last challenges are crossed: $c_A=H(x,\mathsf{A},tr_B)$ and $c_B=H(x,\mathsf{B},tr_A)$. If $\mathsf{Fail}=0$, the client finishes $tr_B$, runs $`\mathsf{Sim}_A(x,c_A)`$ and opens $\mathsf{B}$ at $c_B$. If $\mathsf{Fail}=1$, it makes a real $tr_A$, runs $`\mathsf{Eqv}_B(c_B)`$ and opens $\mathsf{A}$ at $c_A$. Either way it sends both branches after a fixed delay, at least the time $T_A$ of a real local proof, and reports that it finished. Nothing else that it does may depend on $\mathsf{Fail}$.

**The public proof.** The proof $\pi$ holds the five messages without the advice, and the server's $\mathsf{SC}$ commitments with its argument for $X_S$. The verifier recomputes the chain and $c_0$, and checks all three arguments. It also checks that $t,t',\omega$ and the $e$ of set $\iota$ lie in their boxes, and that $\tilde{\omega}$ is even. It rejects unless $\iota\in[\bar{k}]$ and every field has its stated length and range. The client refuses a server message that fails such a test, which reads public data only, so the simulator can refuse it too.

### E.3 Lemmas

The first three lemmas lead from the verifier's checks, made modulo $q$, to the inner verifier's equation modulo 2. We start by showing that subset sums catch a large entry, even when the subset is a rectangle of rows and columns, as in $z_j$.

**Lemma E.1 (projections).** Fix $`y\in\mathbb{Z}_q`$. (a) If $\Vert v\Vert>2C$, a uniform bit vector $u$ has $\Vert\langle u,v\rangle+y\Vert\le C$ with probability at most $1/2$. (b) If $\Vert\mu\Vert>4B$, then for any fixed signs, $\Vert z_j(\mu)+y\Vert\le B$ with probability at most $3/4$.

*Proof.* The centered norm is symmetric and obeys the triangle inequality. For (a), fix $u$ outside a coordinate $i$ with $\Vert v_i\Vert>2C$. The two possible sums differ by $v_i$, so at most one has norm at most $C$.

For (b), absorb the signs into $\mu$ and take $`\Vert\mu_{ik}\Vert>4B`$. By (a) with $C=2B$, entry $k$ of $u_j^{\top}\mu$ has norm above $2B$ with probability at least $1/2$. Then (a) with $C=B$ applies to $`u'_j`$. So the norm exceeds $B$ with probability at least $1/4$. ∎

If the phases are small, we can compute $Z$ over the integers, where it has the right parities and stays far below its worst case.

**Lemma E.2 (the fold).** For every $\mu$ we have $`Z_j(\tilde{\mu})\bmod 2=v_j(\mathrm{Par}\,\mu)`$ and $Z(\tilde{\mu})\bmod q=Z(\mu)$. If $\Vert\mu\Vert\le 4B_1$ and $r>0$, then

```math
\Vert Z(\tilde{\mu})\Vert_{\infty}\le B_Z=4r^2\sqrt{Mn'}\,L\bar{w}B_1,
```

except with probability $\epsilon_Z=6\lambda(n''+1)\exp(-r^2/2)$ over the signs. Here $(\bar{w},n'')$ is $(w_1,n')$ for row signs and $(w_2,\lambda n')$ for coefficient signs.

*Proof.* Division by a monic polynomial commutes with ring maps, and signs are 1 modulo 2. So modulo 2 the sum over $a,b$ is coefficient $n$ of $`\sum_l\alpha_{jli}\gamma_{jlk}`$ in $\mathbb{K}$.

For the bound, write $`Z_{j,n}(\tilde{\mu})=\sum_{I,J}\sigma_I\sigma'_Jc_{IJ}`$ with independent signs and $n''$ values of $J$. For each $J$, Hoeffding's inequality gives $`|\sum_I\sigma_Ic_{IJ}|\le r\Vert c_{\cdot J}\Vert_2`$ except with probability $2\exp(-r^2/2)$. Given these, a second use over $\sigma'$ bounds the whole sum by $r^2\Vert c\Vert_2$. For row signs each of the $Mn'$ entries of $c$ has size at most $4B_1Lw_1$. For coefficient signs $`|c_{(i,a),(k,b)}|\le 4B_1L|\phi_{a+b,n}|`$, so $\Vert c\Vert_2\le 4B_1Lw_2\sqrt{Mn'}$. Take a union over the $3\lambda$ coefficients. ∎

The next lemma is the heart of soundness. Its two inequalities say that $q$ is too large for $t'$ or $\omega$ to wrap around. Its three events are the ways in which a cheater can be lucky with a challenge.

**Lemma E.3 (parity).** Let $`B_Z+2B_2+B_3+1<q`$ and $`\beta_4+2B_2+B_4<q`$. Fix any $s$, masks and rows, and put $`W=\mathrm{Par}\,\mu`$. Suppose that the verifier's checks on boxes and parity pass, that $X_S$ and $X_B$ hold, and that none of the following occurred.

- $`U_{\Gamma}`$: some set has $\Vert(h,h')\Vert>B_2$ and $\Vert\Gamma(h,h')+y'\Vert\le B_2/2$.
- $U_z$: either $\Vert\mu\Vert>4B_1$ and some set has $\Vert z(\mu)+y\Vert\le B_1$, or $\Vert\mu\Vert\le 4B_1$ and $`\Vert Z(\tilde{\mu})\Vert_{\infty}>B_Z`$.
- $U_g$: the vector $D=(t,t')-(z(\mu)+y,Z(\mu)+p+2h)$ is nonzero and $\langle\vec{g},D\rangle=0$.

Then the verifier of $\mathsf{P}$ accepts $W$. Over their challenges, the three events have probabilities at most $\bar{k}2^{-r_e}$, $\max(\bar{k}(3/4)^{\kappa},\epsilon_Z)$ and $(\kappa'-1)/q^3$.

*Proof.* The probabilities follow from Lemma E.1, applied to independent subsets with a union over mask sets, from Lemma E.2, and from counting roots. The second is a maximum because $\mu$ decides in advance which case of $U_z$ applies.

By $X_S$ we have $b'-\langle a',s\rangle=\langle\vec{g},(z,Z)(\mu)\rangle$. So clause 1 says that $\langle\vec{g},D\rangle=0$, and hence $D=0$. Then $\Vert z(\mu)+y\Vert\le B_1$, so $\Vert\mu\Vert\le 4B_1$ and $`\Vert Z(\tilde{\mu})\Vert_{\infty}\le B_Z`$. Clause 2 makes $p$ binary, since $q$ is prime, and gives $\Vert(h,h')\Vert\le B_2$. The integer vectors $\tilde{t}'$ and $Z(\tilde{\mu})+p+2\tilde{h}$ agree modulo $q$ and differ by less than $q$, so they are equal. By Lemma E.2, $\tau_j+p_j\equiv v_j(W)\pmod 2$.

Division by the monic $f$ over $`\mathbb{F}_q`$ is unique and $`\deg p_{12}<\lambda`$. So clause 3 makes $`p_{12}`$ the integer remainder of $p_1p_2$, reduced modulo $q$, and we need no bound on $`p'_{12}`$. Clause 4 then reads $\omega\equiv\Delta+2h'\pmod q$, for the integer $\Delta$ of message 3. This $\Delta$ is a signed sum of four reduced products of bit polynomials and three bit polynomials, so $`\Vert\Delta\Vert_{\infty}\le 4w_1+3=\beta_4`$. The second inequality gives $\tilde{\omega}=\Delta+2\tilde{h}'$ over $\mathbb{Z}$. So $\Delta$ is even, which says that $v_1v_2+v_3+c_0=0$. ∎

For privacy, the client's masked values must have one distribution whatever the server sent, and whether or not the client failed.

**Lemma E.4 (boxes and index).** (a) For every $\Gamma,h,h'$, the $e$ that the client sends is uniform in its box, over $y'$ and the client's randomness. If $\Vert\Gamma(h,h')\Vert\le\beta_e$, the set is unflagged with probability $a_e$, independently of $e$.

(b) Fix any $(\hat{z},\hat{Z},c_0)$, and let each set's $(y,p,h,h')$ be uniform. Under Rule 1, the index in message 3 has distribution $\psi$, and independently of it $(t,t',\omega)$ is uniform among the values in the boxes with $\omega$ even. Here

```math
a_0=\Big(\frac{2B_1+1}{2B_1+2\beta_1+1}\Big)^{\kappa}\Big(\frac{2B_3+1}{4B_h+2}\Big)^{3\lambda}\Big(\frac{B_4+1}{2B_{h'}+1}\Big)^{\lambda}.
```

(c) For fixed matrices $\Gamma$ and uniform masks, some set has $\Vert\Gamma(h,h')\Vert>\beta_e$ with probability at most $\epsilon_e=2\bar{k}r_e\exp(-\beta_e^2/(2V))$, where $`V=\lambda(B_h+\frac{1}{2})^2+\lambda(B_{h'}+\frac{1}{2})^2/3`$.

*Proof.* (a) If the norm is at most $\beta_e$, each $e$ in the box comes from exactly one $y'$, so $e$ is uniform when the set is unflagged. When it is flagged, $e$ is uniform by construction.

(b) Since $\tau+p\equiv\hat{Z}\pmod 2$, the parity of $\Delta$ depends only on $(\hat{Z},c_0)$. So the first three conditions for a set to be ok do not depend on its masks. If one of them fails, the whole message is made up, and has the stated distribution.

Otherwise fix an allowed $(t,t',\omega)$. Exactly one $y$ gives $t$. The map $(p,h)\mapsto p+2h$ is a bijection onto $[-2B_h,2B_h+1]^{3\lambda}$, so exactly one pair gives $t'$. This fixes an even $\Delta$ of norm at most $\beta_4$, and then exactly one $h'$ gives $\omega$. So the sets are ok independently with probability $a_0$, and an ok set gives uniform values. Counting both real and made-up messages, the index is $\iota$ with probability $`(1-a_0)^{\iota-1}a_0+(1-a_0)^{\bar{k}}\psi_{\iota}=\psi_{\iota}`$.

(c) For $Y$ uniform on the integers of $[-B,B]$, the mean of $\exp(xY)$ is $\sinh(x(B+\frac{1}{2}))/((2B+1)\sinh(x/2))$. This is at most $\exp(x^2(B+\frac{1}{2})^2/6)$, because $y\le\sinh y\le y\exp(y^2/6)$ for $y\ge 0$. Chernoff's bound and a union over the $\bar{k}r_e$ sums finish the proof. ∎

The last lemma deals with the OR, where a cheater has a new move. It can hash many transcripts $tr_B$, collect their challenges $c_A$, and then build one false $tr_A$ that answers several of them. The single challenge $c_B$ hashed from that $tr_A$ now gets several chances, one for each such $tr_B$. Because the last check is local, we can bound how many.

**Lemma E.5 (few answers).** Take $q_H$ independent uniform values in $[n]^{\theta}$, and put $n_0=\lfloor n\epsilon^{1/\theta}\rfloor$. The probability that $N$ or more of them lie in $J^{\theta}$, for some $J\subseteq[n]$ with $(|J|/n)^{\theta}\le\epsilon$, is at most $\binom{n}{n_0}(\mathrm{e}q_H\epsilon/N)^N$. This is at most $2^{-\lambda}$ for $N=\max(n+\lambda,\lceil 2\mathrm{e}q_H\epsilon\rceil)$.

*Proof.* Every such $J$ lies in a set of size $n_0$. For one set the probability is at most $\binom{q_H}{N}\epsilon^N\le(\mathrm{e}q_H\epsilon/N)^N$. With the stated $N$, the union is at most $2^n2^{-N}$. ∎

### E.4 Soundness and privacy

**Theorem 4 (soundness).** Assume the inequalities of Lemma E.3. Let $q_H$ count all oracle queries, the verifier's included. Let $N_A$ and $N_B$ make the bound of Lemma E.5 at most $2^{-\lambda}$ for $(n_A,\theta_A,\epsilon_A)$ and $(n_B,\theta_B,\epsilon_B)$, and put

```math
\epsilon_{\mathrm{pre}}=\max\big(\epsilon_P,\ \bar{k}2^{-r_e},\ \bar{k}(3/4)^{\kappa},\ \epsilon_Z,\ (\kappa'-1)/q^3,\ \epsilon_S,\ \epsilon'_A,\ \epsilon'_B\big).
```

Even if client and server collude, a straight-line extractor outputs a witness of $R$ or of $R_A$, with

```math
\delta_k\le q_H\max(\epsilon_{\mathrm{pre}},N_A\epsilon_B,N_B\epsilon_A)+2^{1-\lambda}+\frac{3q_H^2}{2^{257}}.
```

The same bound holds for $`\delta_{nm}`$, with the simulator of Theorem 5.

The upload $d$, the key $K$, the registration, the noise and the origin of the rows play no part. The factors $N_A$ and $N_B$ are what our proof pays for the OR. With $\mathsf{B}$ alone and $c_B=H(x,tr_B)$, it would give a witness of $R$ with error $`q_H\max(\epsilon_{\mathrm{pre}},\epsilon_B)+3q_H^2/2^{257}`$.

*Proof.* We read the committed values off the log of queries, call a query *bad* if its answer is lucky for a cheater, and show that cheating takes a bad query.

Sample the oracle lazily. Discard the event that two digests collide, or that a fresh digest equals one of the two digests in an earlier input. Its probability is at most $q_H^2/2^{257}+2q_H^2/2^{257}$. Now each digest in a query has a unique tree or chain below it among the earlier queries, and no later query extends it. So every query for a challenge determines, before it is answered, a partial transcript with all its committed strings. Absent leaves can never be opened, and we read them as a default symbol outside $J$. Applying $\mathrm{val}$ gives $s$, the masks and the rows. The queries of an accepted proof were made in the order of the chain, and determine its transcript.

For every $s$ and all rows, $W=\mathrm{Par}(b-\mathrm{Rot}(a)s)$ is a bit matrix. The commitment $cm$ precedes the first challenge of $\mathsf{P}$, and the rows of each round precede that round's challenge. So each such query determines a transcript and a next message of $\mathsf{P}$. A query other than the crossed ones is bad if its answer causes $`U_{\Gamma}`$, $U_z$ or $U_g$, or rescues a doomed transcript of $\mathsf{SC}$ or $\mathsf{B}$ for a false statement, or rescues a doomed transcript of $\mathsf{P}$ or $\mathsf{A}$ on which the extractor fails. Each such query is bad with probability at most $`\epsilon_{\mathrm{pre}}`$.

For the crossed queries, call $tr_X$ *stuck* if it is doomed before its last message and, in the case of $\mathsf{A}$, extraction fails. Its set $J$ then has $(|J|/n_X)^{\theta_X}\le\epsilon_X$, since full doomed transcripts are rejected. A *candidate* for the query $(x,\mathsf{B},tr_A)$ is a stuck $tr_B$ whose query $(x,\mathsf{A},tr_B)$ came earlier and had its answer in $J(tr_A)^{\theta_A}$. The query is bad if it has at most $N_A$ candidates and its answer lies in $J(tr_B)^{\theta_B}$ for one of them. These sets are fixed before the answer, so the probability is at most $N_A\epsilon_B$. The other crossed type is symmetric.

Each query has one type, so the probability of any bad query is at most $q_H$ times the maximum in the theorem. The answers to the crossed queries of one type are independent and uniform, whatever the adversary asks, so Lemma E.5 applies to each type, at cost $2^{1-\lambda}$ in all. Discard these events too.

Our extractor runs those of $\mathsf{P}$ and $\mathsf{A}$ at every round of the accepted proof. Suppose that they all fail. Then $tr_A$ is stuck, and the full transcript of $\mathsf{P}$ is doomed, so $W$ is rejected. The statement $X_S$ is true, since $\mathsf{SC}$ accepts. By Lemma E.3, $X_B$ is false, and so $tr_B$ is stuck too. By symmetry, let $(x,\mathsf{B},tr_A)$ be the later of the two crossed queries. Then $tr_B$ is a candidate for it, there are fewer than $N_A$ candidates by Lemma E.5, and $c_B\in J(tr_B)^{\theta_B}$. So the query is bad, a contradiction.

For non-malleability, the simulator queries and programs only points that start with the statement of a true session. Run the argument on those queries of $\mathcal{A}$ whose first part is not yet such a statement. Their answers are fresh and uniform, and the verification of $x'$ uses only such points. ∎

**Theorem 5 (completeness and hiding).** Let $\mathsf{A}$ be $\zeta_A$-equivocable and $\mathsf{B}$ strongly $\zeta_B$-equivocable.

Suppose that the three arguments are complete, that $X_S$ is true, and that the server sends the correct $st$ and $c_0$. Then every true session gives an accepted $\pi$, whatever the rows and the advice.

Against any server, take $n_c$ clients, $n_k$ keys, $Q$ sessions and $q_H$ oracle queries by all parties. If the clients use fresh randomness, and none crashes or is rolled back inside a session, grade B0 holds under Rule 1 with

```math
\varepsilon\le(n_c+2n_k)\mathrm{Adv}_{\mathrm{prf}}+n_k\mathrm{Adv}_{\mathrm{cpa}}+Q(\zeta_A+\zeta_B)+\frac{2Qq_H}{2^{256}}+\frac{Q^2}{2^{257}}.
```

Rule 2 adds $Q\epsilon_e$. The simulator reads no part of $w$.

*Proof.* Every masked value that the client sends lies in its box, and $\omega$ is even. At $\mathsf{Fail}=0$ the statement $X_B$ was tested and is true, and at $\mathsf{Fail}=1$ the client holds a true $w_A$. The faked branch always verifies. This gives completeness.

For hiding, we remove every use of $\mathsf{Fail}$ and of the decrypted values, so that IND-CPA security applies. False sessions are refused before any secret is used. In game 1 we make the randomness of registration uniform, at cost $`(n_c+n_k)\mathrm{Adv}_{\mathrm{prf}}`$.

In game 2 we draw $c_A$ and $c_B$ at the start of each session, and program the two crossed points when the client would query them. Each point holds a digest taken over a fresh salt, and an earlier query equals the salted input or the crossed point with probability $2^{-256}$, since its type fits only one of the two. So the cost is $2Qq_H2^{-256}$. Now each branch is made from its own challenge, drawn in advance. Later reductions lay the programmed points over their oracle, which is safe because no prover or simulator of a branch queries them.

In game 3 we use $`\mathsf{Sim}_A`$ at $\mathsf{Fail}=1$ too, session by session, at cost $Q\zeta_A$. In game 4 we commit to zero and always use $`\mathsf{Eqv}_B`$. The reduction knows $s$ and the masks, computes $e$, message 3 and $\mathsf{Fail}$ itself, and asks for the real proof only when $X_B$ is true. So the cost is $Q\zeta_B$. Message 5 now depends only on public data, and $\mathsf{Fail}$ is unused.

Under Rule 1, $y'$ and the flags now affect only $e$, so by Lemma E.4(a) we can draw each $e$ uniformly. Then $(y,p,h,h')$ are used only in message 3, and can be drawn after message 2. By Lemma E.4(b) we can draw message 3 from its fixed distribution. Under Rule 2 the flags affect the index as well. But in game 4 each $\Gamma$ is independent of the masks. So by Lemma E.4(a) and (c), at cost $\epsilon_e$ per session, we can take $e$ uniform and leave each set unflagged independently with probability $a_e$. The count in (b) then holds with $a_0a_e$.

Nothing is decrypted any more. IND-CPA security removes $K$ from each $rk$, a PRF hop replaces each $F(K;\cdot)$, and each $d$ is uniform unless two nonces collide. The last game needs only $x$, and is the simulator. ∎

The proof $\pi$ is computed from the server's view, so it hides $w$. But $a'$ and the opened rows are functions of $rk$, and may link one client's proofs. To publish it unlinkably, the server needs a zero-knowledge SNARK around it, under the extraction assumption of Section C.

## F. Arguments for fold-decrypt

Theorems 4 and 5 take the arguments $\mathsf{A}$, $\mathsf{B}$ and $\mathsf{SC}$ and the inner proof $\mathsf{P}$ as given. Here we build the three arguments in the manner of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), and $\mathsf{P}$ as a sumcheck. With them, every round error in Theorem 4 has a formula. Letters introduced in this section are local to it, and we write $n,\theta$ for $n_X,\theta_X$.

Ligero suits us because it is easy to fake late. Its last message is a few polynomials, which the verifier checks in two places: on a fixed set $\Omega$, where they express the statement, and at the queried points, where they must match the commitment. A prover who knows the queried points in advance can add a polynomial that vanishes on them and repairs the values on $\Omega$.

### The client's argument

**Commitment.** Fix disjoint sets $`\Omega,\Lambda\subset\mathbb{F}_q`$ of sizes $\ell_0$ and $n$, and a degree bound $D\ge\ell_0+\theta$. Cut the vector $u$ into *pieces* $`u_1,\ldots,u_{N_0}\in\mathbb{F}_q^{\Omega}`$, and encode $u_r$ as a uniform polynomial $Y_r$ of degree below $D$ with these values on $\Omega$. Add three masks over $\mathbb{E}$, each uniform in its space: $M_0$ of degree below $D$; $M_1$ of degree below $D+\ell_0-1$, with sum zero on $\Omega$; and $M_2$ of degree below $2D-1$, vanishing on $\Omega$. A *column* holds the values of all these polynomials at one point of $\Lambda$. Each Merkle leaf hashes a column with a 256-bit salt.

**Statements.** A *system* is a list of $N_1$ linear equations $`\sum_r\langle\Theta_{\nu r},u_r\rangle=\varsigma_{\nu}`$, with public data over $\mathbb{E}$, and of $N_2$ *triples*, which require $`u_{a_{\nu}}\circ u_{b_{\nu}}=u_{c_{\nu}}`$.

**Messages.** The verifier sends a uniform *batching challenge* $(\varrho_0,\varrho_1,\varrho_2)\in\mathbb{E}^3$. Let $\Xi_r$, of degree below $\ell_0$, interpolate $`\sum_{\nu=1}^{N_1}\varrho_1^{\,\nu}\Theta_{\nu r}`$ on $\Omega$. The prover forms one combination to test the encoding, one for the equations and one for the triples:

```math
Y^{(0)}=\sum_{r=1}^{N_0}\varrho_0^{\,r}Y_r,\qquad Y^{(1)}=\sum_r\Xi_rY_r,\qquad Y^{(2)}=\sum_{\nu=1}^{N_2}\varrho_2^{\,\nu}(Y_{a_{\nu}}Y_{b_{\nu}}-Y_{c_{\nu}}).
```

Its last message is the three polynomials $V_j=M_j+Y^{(j)}$ and the transcript's salt. The verifier checks that each $V_j$ meets the degree bound of its mask, that $`\sum_{\Omega}V_1=\sum_{\nu}\varrho_1^{\,\nu}\varsigma_{\nu}`$, and that $V_2$ vanishes on $\Omega$. Then it opens $\theta$ columns and checks $V_j=M_j+Y^{(j)}$ at each, which is a local check.

**The system for $X_B$.** Clauses 1 and 4 and the equation for $e$ are linear. The bits $p$ of each mask set fill pieces of their own, padded with zeros, so $p\circ p=p$ is a triple $(a,a,a)$ for each such piece of set $\iota$.

For clause 3 the client needs to multiply $p_1(\xi)$ by $p_2(\xi)$ at a challenge $\xi\in\mathbb{E}$, without committing to anything new. So it commits in advance to uniform $r_1,r_2\in\mathbb{E}$ and their product. In a basis $\vartheta_1,\vartheta_2,\vartheta_3$ of $\mathbb{E}$ over $`\mathbb{F}_q`$, write $`r_j=\sum_ir_{ji}\vartheta_i`$. The factors $`r_{1i}`$ and $`r_{2i'}`$ and the nine products $`r_{ii'}^{\times}`$ fill aligned cells of further pieces, also padded with zeros, and triples and copy equations force $`r_{ii'}^{\times}=r_{1i}r_{2i'}`$. After $\xi$, and before the batching challenge, the client sends $A_j=p_j(\xi)+r_j$ for $j=1,2$. These two equations join the system, and clause 3 at $\xi$ becomes a third that is also linear:

```math
A_1A_2-A_1r_2-A_2r_1+\sum_{i,i'}r_{ii'}^{\times}\vartheta_i\vartheta_{i'}=p_{12}(\xi)+f(\xi)\,p'_{12}(\xi).
```

The honest vector satisfies the whole system when $X_B$ holds.

### Late equivocation

**Lemma F.1 (equivocation).** As $\mathsf{B}$, this argument is strongly equivocable with $\zeta_B\le 2q_H2^{-256}$. As $\mathsf{A}$, over any large enough field, it is equivocable with $\zeta_A\le q_H2^{-256}$, by a simulator that runs in about the verifier's time.

*Proof.* Let $\Sigma\subseteq\Lambda$ be the queried set and $`Z_{\Sigma}`$ its vanishing polynomial, which has no root on $\Omega$. For $j=1,2$, the algorithm $`\mathsf{Eqv}_B`$ sends $`V'_j=V_j+C_jZ_{\Sigma}`$. Here $C_j$, of degree below $\ell_0$, is interpolated so that the condition on $\Omega$ holds, and is zero if it already holds. The added term has degree below $D$ and changes nothing on $\Sigma$, so the proof verifies. For a true statement it is the real proof. The masks add nothing to the conditions on $\Omega$, so $C_j$ depends only on $Y^{(j)}$, $\Sigma$ and public data.

To compare the two worlds, draw $c$ first, and replace the digests next to the opened paths by uniform strings. A query names a position, and must guess a hidden salt or child digest to notice, so this costs $q_H2^{-256}$ per world. Now $cm$ depends only on the columns on $\Sigma$. Since $D\ge\ell_0+|\Sigma|$, the values $`Y_r|_{\Sigma}`$ are uniform and independent of the committed vector, $r_1$ and $r_2$ included, and $`M_j|_{\Sigma}`$ does not depend on that vector either. So $A_1$ and $A_2$ are uniform given the past.

Given all the $Y_r$, the challenges and $`M_j|_{\Sigma}`$, the mask $M_j$ is uniform among the polynomials of its space with these values. Hence each polynomial sent is uniform among those that meet its degree bound, meet its condition on $\Omega$, and equal $M_j+Y^{(j)}$ on $\Sigma$. For every challenge, that set depends only on opened columns and public data. So the view has the same distribution for all vectors and both flags. The simulator $`\mathsf{Sim}_A`$ samples this distribution directly, by drawing the opened columns and the neighboring digests and interpolating. ∎

### Round errors

We first say which vector a string commits to. At each point of $\Lambda$, a string gives a column $`(y_1,\ldots,y_{N_0},m_0,m_1,m_2)\in\mathbb{F}_q^{N_0}\times\mathbb{E}^3`$ or an *erasure*, which stands for an absent or ill-typed leaf and fails every query. Fix an integer $`n^{*}\le n`$ with $`2n^{*}\ge n+D`$. The string is *close* if some polynomials $`\hat{Y}_1,\ldots,\hat{Y}_{N_0}\in\mathbb{F}_q[X]`$ of degree below $D$ equal $`y_1,\ldots,y_{N_0}`$ on a common set of at least $`n^{*}`$ unerased points. They are unique, since two such sets share at least $D$ points.

For a close string, $\mathrm{val}$ is the list of their values on $\Omega$, and otherwise it is 0. It is efficient: in a close string each $y_r$ has at most $(n-D)/2$ wrong or erased entries, so unique decoding finds $`\hat{Y}_r`$, and a count tests the common set. For a last message, $J$ is empty if a check on degrees or on $\Omega$ fails, and otherwise it is the set of unerased points at which all three equations hold.

Our tool is *mutual correlated agreement*: if a random combination of words matches a low-degree polynomial on a large set, then each word matches one on that same set, unless the challenge is one of a few bad values. Here there will be at most $E_0=\frac{343}{3}N_0n^2/(D-1)$ of them.

**Lemma F.2 (round errors).** Let $n\ge 2D-1$ and $`n^{*}=\lfloor n/2\rfloor+D`$.

(a) Fix a string and a system such that the string is not close or $\mathrm{val}$ violates the system. Except for a fraction of at most $(E_0+\max(N_1,N_2))/|\mathbb{E}|$ of the batching challenges, every last message has $`|J|<n^{*}`$.

(b) As $\mathsf{B}$, the argument for $X_B$ has the errors

```math
\epsilon'_B=\frac{\max(2\lambda-2,\ E_0+\max(N_1,N_2))}{q^3},\qquad\epsilon_B=\Big(\frac{n^{*}-1}{n}\Big)^{\theta}.
```

(c) As $\mathsf{A}$, replace $`\mathbb{F}_q`$ by any finite field that contains $\Omega$ and $\Lambda$, and $\mathbb{E}$ by a finite extension of it. Let $x$ fix a system whose solutions and the witnesses of $R_A$ can be computed efficiently from each other. Then the knowledge errors are $`\epsilon'_A=(E_0+\max(N_1,N_2))/|\mathbb{E}|`$ and $`\epsilon_A=((n^{*}-1)/n)^{\theta}`$.

*Proof.* We have $2\le D\le n-1$, $`D\le n^{*}\le n`$ and $`2n^{*}-n\ge 2D-1`$. Also $`n^{*}>(n+2(D-1))/2\ge\sqrt{2n(D-1)}>\frac{7}{6}\sqrt{n(D-1)}`$.

(a) Read erased entries as 0. Apply parts 1 and 2 of [the theorem on mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md) to the words $`m_0,y_1,\ldots,y_{N_0}`$ over $\mathbb{E}$, with its $m=3$, degree at most $D-1$ and threshold $`n^{*}`$. At most $E_0$ values of $\varrho_0$ are bad. Take any other value, and a last message with $`|J|\ge n^{*}`$. Since $`V_0=m_0+\sum_r\varrho_0^{\,r}y_r`$ on $J$, each $y_r$ equals on $J$ a polynomial of degree below $D$, which lies in $`\mathbb{F}_q[X]`$ by interpolation at $D$ points of $J$. So the string is close, and $`y_r=\hat{Y}_r`$ on $J$. This settles strings that are not close. For the rest, put $u=\mathrm{val}$ and fix one member of the system that $u$ violates.

The masks $m_1$ and $m_2$ are not in that test, but the string determines them anyway. For $j=1,2$, at most one $`\hat{M}_j\in\mathbb{E}[X]`$ of degree below $2D-1$ equals $m_j$ on $`n^{*}`$ points, because two such sets share at least $2D-1$ points. Let $\hat{Y}^{(j)}$ be $Y^{(j)}$ formed from the $`\hat{Y}_r`$. The polynomial $V_j-\hat{Y}^{(j)}$ has degree below $2D-1$, as $\ell_0\le D$, and equals $m_j$ on $J$. So $`\hat{M}_j`$ exists and $`V_j=\hat{M}_j+\hat{Y}^{(j)}`$. The checks on $\Omega$ now read

```math
\sum_{\Omega}\hat{M}_1+\sum_{\nu}\varrho_1^{\,\nu}\Big(\sum_r\langle\Theta_{\nu r},u_r\rangle-\varsigma_{\nu}\Big)=0,\qquad\hat{M}_2|_{\Omega}+\sum_{\nu}\varrho_2^{\,\nu}(u_{a_{\nu}}\circ u_{b_{\nu}}-u_{c_{\nu}})=0.
```

If the violated member is an equation, the first left side is a nonzero polynomial in $\varrho_1$ of degree at most $N_1$. If it is a triple, the second left side, at a violated point of $\Omega$, is a nonzero polynomial in $\varrho_2$ of degree at most $N_2$. The coefficients are fixed before the challenge, so these roots and the bad $\varrho_0$ give the stated fraction.

(b) Let $X_B$ be false for $\mathrm{val}$. After $\xi$, call the transcript doomed if $\mathrm{val}$ violates the system for all $A_1,A_2$. After the batching challenge, call it doomed if every last message has $`|J|<n^{*}`$. A full transcript is doomed if $c\notin J^{\theta}$, and is then rejected.

If clause 1, 2 or 4 fails, every $\xi$ leaves the transcript doomed. Otherwise $`p_1p_2-p_{12}-fp'_{12}`$ is nonzero, of degree at most $2\lambda-2$. A vector that satisfies the system has $`p_1(\xi)p_2(\xi)=(A_1-r_1)(A_2-r_2)=p_{12}(\xi)+f(\xi)p'_{12}(\xi)`$, so $\xi$ must be a root. Part (a) bounds the second round. In the last round $`|J|\le n^{*}-1`$, and the $\theta$ positions are independent and uniform.

(c) The first message is the string, and the later transcripts are doomed as in (b). If $\mathrm{val}$ satisfies the system, the extractor outputs the witness that it gives. Otherwise (a) applies, and the last round is as in (b). ∎

### The server's argument

The statement $X_S$ is linear and needs no hiding, so we take $D=\ell_0\ge 2$, a divisor of $n'$, and use no masks or salts. Each round of $\mathsf{P}$ has one string, over the same $\Omega$ and $\Lambda$. It holds the halves $a_i,b_i$ of that round's rows, cut into pieces, and $\mathrm{val}$ is applied to each string alone. All the strings together have $N_0=2Mn'/\ell_0$ pieces.

Let $G[i,k]\in\mathbb{E}$ be the coefficient of $`\mu_{ik}`$ in $\langle\vec{g},(z,Z)(\mu)\rangle$. Then $X_S$ says that $`b'=\sum_{i,k}G[i,k]\,b_{ik}`$, and that $`a'_{k'}=\sum_{i,k}G[i,k]\,\mathrm{Rot}(a_i)_{kk'}`$ for each $k'\in[n']$. Writing out the table $G$ would be slow. But $G$ is a sum of products of a row weight and a column weight, so its multilinear extension $G^{\mathrm{ml}}$ is much cheaper to evaluate at one point, and a sumcheck needs no more. We pad tables with zeros to powers of two in both indices, and write $\mathrm{eq}$ for the multilinear Lagrange weight. All challenges before the queries are uniform in $\mathbb{E}$.

1. The verifier sends $\varrho$. Put $\vec{\varrho}=(\varrho,\ldots,\varrho^{n'})$ and $`\Psi[i,k]=b_{ik}+(\mathrm{Rot}(a_i)\vec{\varrho}\,)_k`$. The claim is now $`\sum_{i,k}G[i,k]\Psi[i,k]=b'+\langle a',\vec{\varrho}\,\rangle`$.
2. A sumcheck on $G^{\mathrm{ml}}\Psi^{\mathrm{ml}}$, with round polynomials of degree at most 2, ends at a point $(\upsilon,\upsilon')$. The prover sends $\varsigma\in\mathbb{E}$, and the verifier checks that $`G^{\mathrm{ml}}(\upsilon,\upsilon')\,\varsigma`$ is the last claim.
3. The remaining claim $\Psi^{\mathrm{ml}}(\upsilon,\upsilon')=\varsigma$ is the single equation $\sum_i\mathrm{eq}(\upsilon,i)(\langle\varpi',b_i\rangle+\langle\varpi,a_i\rangle)=\varsigma$. Here $`\varpi'_k=\mathrm{eq}(\upsilon',k)`$, and $\varpi\in\mathbb{E}^{n'}$ is the vector of the linear form $`a\mapsto\langle\varpi',\mathrm{Rot}(a)\vec{\varrho}\,\rangle`$. Let $\Xi_r$ interpolate the weights of piece $r$ in this equation. The verifier sends $\varrho_0$, and the prover sends $V_0=Y^{(0)}$ of degree below $D$ and $V_1=Y^{(1)}$ of degree below $2D-1$. The verifier checks $`\sum_{\Omega}V_1=\varsigma`$, and checks both polynomials against all the strings at $\theta_S$ independent uniform points.

**Lemma F.3 (fold argument).** Let $`n\ge n^{*}\ge\max\big((n+D)/2,\ 2D-1,\ \frac{7}{6}\sqrt{n(D-1)}\big)`$, and take $E_0$ at these $N_0,n,D$. The argument is perfectly complete, with soundness error

```math
\epsilon_S=\max\Big(\frac{n'}{q^3},\ \frac{E_0}{q^3},\ \Big(\frac{n^{*}-1}{n}\Big)^{\theta_S}\Big).
```

Let $L'\ge 1$ be the number of pairs $(j,l)$ in the three linear forms. Given $g$, the vectors $`\alpha_{jl},\gamma_{jl}`$ and the bits and signs of message 2, the verifier finds $G^{\mathrm{ml}}(\upsilon,\upsilon')$ with at most $(\kappa+\lambda L')(M+n')$ signed additions and $O(M+n'+\kappa+\lambda^2L')$ further operations in $\mathbb{E}$.

*Proof.* Completeness is linearity. For soundness, let $X_S$ be false for the values of the strings, and define $\Psi$ from these values. The two sides of the claim in step 1 differ by a nonzero polynomial in $\varrho$ of degree at most $n'$. In step 2 a transcript is doomed if a test has failed or the running claim is false, and as usual each challenge rescues it with probability at most $2/q^3\le n'/q^3$. If the last claim is false and the test on $\varsigma$ passes, the equation of step 3 is false.

After $\varrho_0$, a transcript is doomed if a test has failed or every last message has $`|J|<n^{*}`$, where $J$ holds only points that no string erases. Since $D\le n-1$, correlated agreement applies as in the proof of Lemma F.2(a), with $m_0=0$ and the pieces of all the strings. If $\varrho_0$ is not bad and $`|J|\ge n^{*}`$, every string is close and $`y_r=\hat{Y}_r`$ on $J$. Then $V_1$ and $\hat{Y}^{(1)}$ have degree below $2D-1$ and agree on $J$, so they are equal, and $`\sum_{\Omega}V_1=\varsigma`$ is the false equation. The last round is as before.

For the cost, expand $`G^{\mathrm{ml}}(\upsilon,\upsilon')=\sum_{i,k}\mathrm{eq}(\upsilon,i)\,\mathrm{eq}(\upsilon',k)\,G[i,k]`$ in the letters of message 2. The part from $z_j$ is its power of $g$ times the product of $`\sum_iu_{ji}\eta_i\,\mathrm{eq}(\upsilon,i)`$ and $`\sum_ku'_{jk}\eta'_k\,\mathrm{eq}(\upsilon',k)`$. The part from $Z_j$ is $`\sum_{l,a,b}\Phi_{j,a+b}S_{jla}S'_{jlb}`$, with $`S_{jla}=\sum_i\sigma_{ia}\alpha_{jli}^{(a)}\,\mathrm{eq}(\upsilon,i)`$ and $`S'_{jlb}=\sum_k\sigma'_{kb}\gamma_{jlk}^{(b)}\,\mathrm{eq}(\upsilon',k)`$. Here $`\Phi_{j,c}`$ sums the coefficients of $`T^c\ \mathrm{rem}\ f`$, weighted by the powers of $g$ that belong to $Z_j$. Every sum over $i$ or $k$ has coefficients in $`\{0,\pm 1\}`$. ∎

The verifier also computes $\varpi$, which is one polynomial product when $\mathrm{Rot}$ is multiplication in $`\mathbb{Z}_q[X]/(X^{n'}+1)`$. For each query it reads $N_0$ field elements and spends $O(n'+N_0)$ operations.

These arguments are simple rather than short. Their size grows as the square root of the committed data, and in Lemmas F.2 and F.3 a query gives at most one bit of soundness. The verifier of $\mathsf{A}$, and so $`\mathsf{Sim}_A`$, must also evaluate the $\Xi_r$, which takes time linear in the circuit unless the circuit is uniform. Can the [shorter hash-based proofs](../../06-short-proofs.md), such as FRI and BaseFold, be made equivocable too? We leave that open.

### The inner proof

The inner proof is a zero-check on AND gates, arranged so that its verifier makes a single test. Let the first message be a bit matrix $W_0$. Let $x$ fix $2^{m_P}$ constraints $a_yb_y=c_y$, for $`y\in\{0,1\}^{m_P}`$ and $m_P\ge 2$, where $a_y$ and $b_y$ are linear forms in the bits of $W_0$ and $c_y$ is an affine one. Let solutions and witnesses of $R$ be efficiently computable from each other. Constants cost nothing in $c_y$, and they reach $a_y$ and $b_y$ through a bit $u$ with the constraint $u\cdot u=1$. Write $\tilde{a},\tilde{b},\tilde{c}$ for the multilinear extensions over $\mathbb{K}$, and $\Pi=\tilde{a}\tilde{b}+\tilde{c}$.

After $W_0$ the verifier sends a uniform $r\in\mathbb{K}^{m_P}$, and the claim is $s_0=0$. In round $j=1,\ldots,m_P$ the prover sends a row whose first $2\lambda$ bits are the coefficients $g_{j1},g_{j2}\in\mathbb{K}$ of $X$ and $X^2$ in

```math
g_j(X)=\sum_{y'\in\{0,1\}^{m_P-j}}\mathrm{eq}(r_{>j},y')\,\Pi(r'_1,\ldots,r'_{j-1},X,y').
```

The verifier sends a uniform $r'_j\in\mathbb{K}$, and the claim becomes $`s_j=s_{j-1}+(r_j+r'_j)g_{j1}+(r_j+r_j^{\prime 2})g_{j2}`$. At the end it accepts exactly when $`\tilde{a}(r')\tilde{b}(r')+\tilde{c}(r')+s_{m_P}=0`$. Here $v_1=\tilde{a}(r')$ and $v_2=\tilde{b}(r')$ are linear forms in $W$, and $`\tilde{c}(r')+s_{m_P}`$ is a linear form $v_3$ plus a constant $c_0$.

**Lemma F.4 (inner proof).** The protocol is perfectly complete, with knowledge error $\epsilon_P\le m_P/2^{\lambda}$.

*Proof.* Let $`t_j=\sum_{y'}\mathrm{eq}(r_{>j},y')\,\Pi(r'_1,\ldots,r'_j,y')`$ be the true value after round $j$. Then $t_j=g_j(r'_j)$ and $t_{j-1}=(1+r_j)g_j(0)+r_jg_j(1)$, which in characteristic 2 says that the constant coefficient of $g_j$ is $t_{j-1}+r_j(g_{j1}+g_{j2})$. So for any message, $s_j$ is the value at $r'_j$ of the polynomial $\hat{g}_j$ of degree at most 2 that has the coefficients sent and $(1+r_j)\hat{g}_j(0)+r_j\hat{g}_j(1)=s_{j-1}$. For a solution $t_0=0$, and honest messages keep $s_j=t_j$.

Call the empty transcript doomed, and a later one doomed if $s_j\ne t_j$. If $W_0$ is a solution, the extractor outputs its witness. Otherwise $t_0$ is a nonzero multilinear polynomial in $r$, which vanishes with probability at most $m_P/2^{\lambda}$. If $s_{j-1}\ne t_{j-1}$ then $\hat{g}_j\ne g_j$, and they agree at $r'_j$ with probability at most $2/2^{\lambda}$. A full transcript with $`s_{m_P}\ne t_{m_P}=\Pi(r')`$ is rejected. ∎

For a chain of hashes the three forms have $L=1$. Index a constraint by a pair (copy of the hash, gate), and a column by a pair (copy, lane), with $n'$ a multiple of the number of copies. Each copy has one bit for every AND gate, for every fresh input, for $u$ and for every output, and the constraint on an output bit says that it equals a linear form times $u$. The outputs have rows of their own, and $a$ and $b$ read them only as inputs of the next copy. The last link has the bits of $x$ in place of its outputs. Unused copies have the constraints $0\cdot 0=0$, and the output bits of one of them hold the start of the chain.

In each form, a cell then has the weight $\mathrm{eq}(r',\text{copy})$, or that of the next copy, or zero, times a weight that depends only on its row and lane. Which of these applies depends only on the copy and on whether the row holds outputs. So two terms for each lane make up the form on $W_0$, and no cell lies in two. The bit $u$ gets a term of its own in $v_1$ and $v_2$, so that constants such as a counter may differ between copies. The row of round $j$ has one term in $v_3$, which weights its bits by powers of $T$. With $n_{\mathrm{ln}}$ lanes, $L'=6n_{\mathrm{ln}}+m_P+2$.

## G. Four attacks on fold-decrypt

The first three attacks below show why our client must keep a local proof in reserve, check its witness, and never be rolled back. The fourth works on our protocol as it stands. Call advice *clear* if the part that multiplies the key is zero.

**Proposition G.1 (attacks).** Assume that the entries of $s$ are small, that clear advice decrypts to the value that the server put in it, and that the server can compute advice homomorphically from $`\mathsf{Enc}_s(K)`$.

1. If the client aborts at $\mathsf{Fail}=1$, each true session leaks a bit of the server's choosing.
2. Without step 0, false sessions reveal $s$.
3. A client rolled back to its state after message 1 is a decryption oracle, and reveals $K$.
4. A server that commits to arbitrary rows, sends advice that is out of range and proves a true fold obtains a valid $\pi$ with no homomorphic work, while the client pays $T_A$.

*Proof.* (1) The server picks a bit $\varphi(w)$, and adds an encryption of $(2\beta_1+1)\varphi(w)$ to one coordinate of $z$ in honest advice. If $\varphi(w)=1$, this pushes the coordinate out of its range and the client aborts. Otherwise the client aborts only at the honest failure rate.

(2) The server sends the clear advice $(\hat{z},\hat{Z})=0$ and $c_0=0$. As $a'$ it sends the $j$-th unit vector, and as $b'$ a guess for $s_j$. When set $\iota$ is ok and unflagged, clause 1 reads $s_j=b'$ and the other clauses hold. In a false session the client cannot prove $\mathsf{A}$, so its proof then verifies exactly when the guess is right.

(3) Two answers $t_1,t_2$ from the same ok set share the mask $y$, so $`t_1-t_2=\hat{z}_1-\hat{z}_2`$. Let the first advice encrypt bits of $K$, and let the second be clear.

(4) This is the completeness of Theorem 5. ∎

By (1), the client cannot even punish the lazy server of (4) by taking its business elsewhere, since that would be a reaction to $\mathsf{Fail}$. For the same reason, a client that crashes or runs out of memory during the local proof leaks a chosen bit.

Here is a sketch of a partial remedy. The client demands a public proof of evaluation in a random share of its sessions, chosen independently of $\mathsf{Fail}$. The outcome is a function of the server's view, so Theorem 5 should be unaffected. But such spot checks deter only with a penalty, at least the price of 24 jobs if 4% are checked, and they do not catch a false message 4.

Attack (3) is where fold-decrypt falls short of the blind refuter, whose client can be rolled back freely. Finding a form of fold-decrypt that is safe under rollback is open.

## H. Parameters, costs and state

We price a chain of 500 BLAKE3 compressions, 5.2 million AND gates. The witness is the start, 32 fresh bytes for each link and the checkpoints, 32 kB in all. The target is a client that spends 0.5 million cycles and uploads 50 kB, with a server that spends 10 core-seconds.

[One script](../../code/zero-knowledge/private-server-proving/costs.py) computes the figures of this section, and [its output](../../code/zero-knowledge/private-server-proving/costs.out) lists them. It reads the times of [our kernels and proofs](../../code/zero-knowledge/private-server-proving/), taken on one core of a Xeon Platinum 8488C, and converts them at a nominal $3\cdot 10^9$ cycles per core-second. Checking the chain takes $T_R=0.14$ million cycles. Proving it with [the wallet proof](../short-proofs/blake3-leaf-proof.md), at a round error of $2^{-128}$, takes 114 million cycles at 86 kB, or 223 million at 71 kB.

### Hashing under encryption

Both servers expand the pad and evaluate the chain. We take $F$ and $G$ from BLAKE3, with 32 bytes of pad from each compression. So the server evaluates one compression for the pad's seed, then 1,000 side by side for the pad, then 500 for the links.

[Bae, Cheon, Kim and Stehlé](https://eprint.iacr.org/2024/767) evaluate batches of $2^{16}$ encrypted gates at 17.6 µs a gate, or 1.15 s a batch, when one bootstrap is spread over 20 levels of gates. We charge this for AND gates only. XOR can be done by plain addition and cleaned up later, as in the AES evaluations of [Niu et al.](https://eprint.iacr.org/2025/074), [Bae, Cheon, Kang and Kim](https://eprint.iacr.org/2025/1865) and [Shokri and Tsoutsos](https://eprint.iacr.org/2026/1385). We charge nothing for it or for moving bits between slots, which favors the server.

With ripple-carry adders a compression has 10,416 AND gates and depth 626. In full batches the whole evaluation would take 275 core-seconds. But the batches of one session are far from full, and sessions under different keys cannot share them. Parallel-prefix adders have 37,296 gates and depth 308. With the better adder at each stage, the evaluation takes 1,368 batches, or about 1,600 core-seconds.

A pad from AES is shallower but has more gates. Shokri and Tsoutsos take about 54 s on 32 cores for 1,024 blocks of AES-128, and at that rate our 2,000 blocks would take about 3,400 core-seconds.

### The blind refuter

**Client.** We [built the proof of $\Phi$](../../code/zero-knowledge/private-server-proving/client-proofs/) in the wallet proof's system. The server's result ends under a binary key of dimension 2,048, modulo $2^{22}$, and the top nine bits of the rounded phase name the segment, with the twelve spare values naming the first. Rounding a ciphertext to this modulus moves the phase by at most 1,024.5 of the 4,096 that decryption allows. The circuit makes 12 compressions: five to open $cm$, one for the pad's seed, three for the pad, one for the link, one to bind the result to $cm$, and one for the trapdoor. Six more blocks of gates decrypt the index and select $`d|_{I_j}`$ in private. The ciphertext, $x$, $d$ and $\nu$ are constants of the circuit, whose digest starts the transcript.

The proof takes 36 million cycles at 55 kB, or 53 million at 48 kB, and laying out the circuit for a session's constants takes 7 million. The digest also covers the system's fixed matrices, at 20 million cycles. We leave these out, because they can be hashed once for all sessions if the session's constants are hashed last. The check, two MAC passes, two pads and the decryption add 0.21 million. So the client spends 43 or 60 million cycles, and uploads 87 or 80 kB with $d$. It downloads 5.6 kB, plus the 32 kB echo if it has no cache.

Most of this is the fixed cost of a hiding proof, which reserves 64 blocks for its masks. In place of $G_0$, the program uses that system's own trapdoor, a preimage of zero under one compression, and it uses seeded randomness. Theorem 2 is stated for $G_0$, and for perfectly complete proofs whose oracle queries all start with the prefix of Section C. The wallet proof can abort, with probability below $2^{-184}$ for uniform challenges. Its calls for its trees do not start with the prefix, so our proof of part (3) does not cover it. ([Theorem 5 of its page](../short-proofs/blake3-leaf-proof.md#an-adversary-who-sees-honest-proofs) extracts beside honest proofs without such prefixes, for true randomness.) Links that are not all alike would need a universal circuit for $R_j$.

With this trapdoor, soundness also assumes that the compression function resists free-start preimages, and the simulator is given a preimage as advice. The reductions of games 6 to 9 then hold this advice too, about the compression function that also gives $F$, $G$ and $cm$. The calls that make and bind $cm$ put its salt or a digest in the compression's key, so $`\mathrm{Adv}_{\mathrm{bind}}`$ refers to free-start collisions. By [the wallet proof's bound on hiding](../short-proofs/blake3-leaf-proof.md#what-a-wallet-proof-hides), one proof in these two shapes adds at most $2^{-121.1}$ or $2^{-120.3}$ to $`\mathrm{Adv}_{\mathrm{wi}}`$, and $2^{40}$ proofs add $2^{-101.1}$ or $2^{-100.3}$, before the term for seeded randomness.

**Server.** Finding the first bad link adds 19 batches to the evaluation, for 1,600 core-seconds in all. The proof $`\pi_{ev}`$ costs far more. For leveled operations, [our other page](encrypted-run-proofs.md#the-server) estimates that a proof with range checks on every digit takes 27 to 29 times as long as evaluation alone. A bootstrap is made of the same operations, so at that ratio the total is about 45,000 core-seconds. All-keys correctness would also need parameters sized for worst-case keys and noise.

### Fold-decrypt

**Sizing the modulus.** The inner proof of Section F has $m_P=23$, with 512 copies, 8 lanes and $n'=4096$. A copy has 10,929 bits, so $M=1{,}390$ with the rows for the rounds, and $Mn'=2^{22.4}$. Take $\lambda=135$ and $f=T^{135}+T^{11}+1$, so that $\epsilon_P\le 2^{-130.4}$, $w_1=w_2^2=279$ and $\beta_4=1119$. For errors of $2^{-128}$ we need $(\kappa,r_e)=(309,128)$ with one mask set, and $(311,129)$ with two. To make $\epsilon_Z$ equally small we take $r^2=208$ for row signs and 218 for coefficient signs. At $q\approx 2^{62.3}$ the event $U_g$ has probability at most $2^{-177}$, where a quadratic extension would give only $2^{-115}$.

Rounding a row to the modulus $q$ under a ternary key gives phases of standard deviation $2^{4.9}$, and we allow $2^{5.9}$. A sum $z_j$ takes in about a quarter of the phases, and we set $\beta_1=2^{18.4}$, five deviations. With coefficient signs, five deviations of the widest coefficient of $Z$ give $\beta_3=2^{22.5}$. In [a simulation](../../code/zero-knowledge/private-server-proving/fold_norms.out) at this size, $\Vert z\Vert$ was at most $2^{18.0}$, and $\Vert Z\Vert$ at most $2^{21.8}$ with coefficient signs and $2^{23.2}$ with row signs. For row signs we take $\beta_3=2^{24}$. Without signs the two norms were $2^{19.9}$ and $2^{27.5}$.

We put $`B_{h'}=B_h/8`$. Under Rule 1 a large $\Gamma(h,h')$ only flags a set, and $\beta_e=69B_h$ gives $\epsilon_e\le 2^{-16}$. Rule 2 needs $\epsilon_e\le 2^{-128}$, which takes $\beta_e=161B_h$. The bound of each box is 218 times its dimension times its $\beta$, so that $B_1\approx 2^{34.5}$ and each box rejects 0.46% of the time. The box of $\omega$ is far wider than this, so only three boxes count. Lemma E.3 then asks for the following moduli, with $\bar{k}=2$.

| Signs | Rule | $\log_2B_Z$ | $\log_2B_3$ | $\log_2(2B_2)$ | Least $\log_2q$ | Local proofs, $\bar{k}=1$ | Local proofs, $\bar{k}=2$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| row | 1 | 63.5 | 40.4 | 62.3 | 64.0 | 1.4% | 0.47% |
| coefficient | 1 | 59.5 | 38.9 | 60.8 | 61.3 | 1.4% | 0.47% |
| coefficient | 2 | 59.5 | 38.9 | 62.0 | 62.3 | 1.4% | 0.019% |

The last two columns give the share of honest sessions that box rejections send to the real local proof. They assume that evaluation is correct and that the advice decrypts exactly to $(z,Z)$. For that the server multiplies the fold and its modulus by $2^{20}$ before packing, and the client rounds the packing noise away. Gaussian tails beyond $\beta_1$ and $\beta_3$ add about 0.04%, which no spare mask set can remove.

We price the last row, with two mask sets and a prime of 63 bits. The evaluation must then end with noise as low as $2^{-57}$ of the modulus.

**The last round.** Take $q_H=2^{128}$ in Lemma E.5. At the lengths below, $\log_2N_A=11.5$ and $\log_2N_B=8.8$. To keep both products in Theorem 4 at $2^{-128}$, the last round needs 137 bits in $\mathsf{A}$ and 140 in $\mathsf{B}$. Every round error is then at most $2^{-128}$, as [our profile P1](../../conventions.md#security-bounds) asks. The bound of Theorem 4 reaches $1/2$ near $q_H=2^{128}/3$, which is 126.4 bits, and exceeds 1 at $q_H=2^{128}$ itself.

**The client's arguments.** For $\mathsf{A}$ we commit over $`\mathbb{F}_{2^{16}}`$ with challenges from $`\mathbb{F}_{2^{176}}`$, to three elements for each AND gate. A point of $\Omega$ is a pair of a copy and one of 16 places. The circuit is uniform, so $`\mathsf{Sim}_A`$ can evaluate $Y^{(1)}$ at a queried point with one product for each committed element of a single copy. In both arguments $V_2$ is sent divided by the vanishing polynomial of $\Omega$.

| | $\ell_0$ | $n$ | Pieces | Queries | Early error | Size | Millions of cycles |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $\mathsf{A}$ | 8,192 | 57,344 | 1,985 | 218 | $2^{-140}$ | 1,690 kB | 14 simulated, 553 real |
| $\mathsf{B}$ | 256 | 8,192 | 33 | 163 | $2^{-158}$ | 133 kB | 18 |

The second mask set lengthens the vector under $\mathsf{B}$ by 29%. The check, the pad, the advice, the masks and the test of $X_B$ add 0.9 million cycles. With an honest server the total is 33 million on average. A real local proof brings it to $T_C\approx 570$ million cycles and needs 233 MB for its codewords, and message 5 always waits that long. The upload is 1,864 kB. The download is 97 kB for $a'$ and 50 kB for the advice.

Theorem 5 takes the client's randomness to be true and exactly uniform on its ranges. A session draws 2 to 4 MB, and we price most of it at the rate of AES-256 in counter mode. Expanding it from a fresh seed adds $Q$ times the generator's advantage, by one hop per session before game 1. Counter mode never repeats a block, so under one key per session that advantage has a term of up to $2^{-93}$, far above the $\epsilon_e\le 2^{-128}$ of Rule 2. BLAKE3 has no term of that size, and at 32 bytes a call would add about 0.7 million cycles to an honest session.

The argument $\mathsf{B}$ needs about 10,400 uniform elements of $`\mathbb{F}_q`$. Reducing 16 bytes modulo $q$ for each could add up to $2^{-53}$ per session. Rejection from 63-bit draws is exact and takes about 13 bytes an element on average, or fewer for a larger prime. Its number of draws is independent of the values kept.

The length of $\mathsf{A}$ is the price of late simulation. If the 71 kB wallet proof could serve as $\mathsf{A}$, simulated in the 6.5 million cycles that it takes to verify, the client would spend 26 million cycles and upload 246 kB. That proof queries its oracles in several rounds and works beyond unique decoding, so Theorems 4 and 5 do not apply to it.

**Server.** After the 1,600 core-seconds for the hashes, the server runs the sumcheck on 5.3 million constraints. It computes the first seven rounds from products of bits, by the method of [Bagad, Domb and Thaler](https://eprint.iacr.org/2024/1046), and the rest from products in $\mathbb{K}$. One of those takes $29\cdot 5\cdot 6=870$ products of bits, through the subfields of $2^9$ and $2^3$ elements. The total is 158 million products, in full batches. As bootstrapped gates they take 2,800 core-seconds. They have depth one, so a key switch may do for each batch, at 10 core-seconds in all, with 400 more to clean the sums that feed them.

The rows must then be brought to low noise. Bae, Cheon, Kim and Stehlé report 8.5 bits of precision after a bootstrap, with primes of 30 bits. The cleaning step that they use takes two levels and turns an error $e$ into about $3e^2$, so 57 bits take at least three steps. We charge one gate per level for each bit of $W$, or 600 core-seconds, and nothing for the larger scale that the last two steps need. The second of the three reaches 29 bits, which a scale of 30 bits cannot keep clear of the noise of rescaling, and the third needs a scale of at least 60 bits. The work in the clear, on the commitments, the fold, the advice and the argument of Lemma F.3, adds about 20. The total is 2,600 to 5,000 core-seconds, before $\pi$ is wrapped in a short proof.

**Verifier.** Take the server's argument with $L'=73$, $\ell_0=n'$ and $n=8n'$. Evaluating $G^{\mathrm{ml}}$ takes about 10 million additions in $\mathbb{E}$, counting only nonzero weights. An error of $2^{-128}$ takes 155 queries, whose columns hold 3.4 MB. Their paths and the two polynomials add 1.3 MB, and the client's part of $\pi$ 1.9 MB.

### Lattice sizes

The dimensions and moduli above fix only the keys under which results reach the client. They do not make up an encryption scheme, since the evaluation starts from a much larger modulus. For 128-bit classical security with ternary secrets, the guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463) allow 106 bits at degree 4,096. That leaves fold-decrypt 23 bits for the special modulus of its packing keys. [Our estimator](../../code/shared/lattice_size.py) gives this instance the block size 341, below the 423 of ML-DSA-44. That is about 100 bits by core-SVP, a more conservative count than theirs. The refuter's short key reaches 440 if its switching key has a modulus of at most 44 bits. At the quantum rate, 341 and 440 give 90 and 117 bits.

These block sizes do not fall with four times as many samples as the dimension. They count the primal attack alone, and [dual and hybrid attacks](../../conventions.md#the-two-formulas) take 4 to 13 bits off our other instances with narrow secrets. They are also for one key, while Theorems 2 and 5 multiply $`\mathrm{Adv}_{\mathrm{cpa}}`$ by $n_k$. Our rate for gates comes from a set with degree $2^{16}$, a modulus of 1,598 bits and sparse secrets, of Hamming weights 256 and 32. Its authors give it about 128 bits by the lattice estimator, and [Hou and Jiang](https://eprint.iacr.org/2026/366) (Table 5.1) about 125 for the first weight.

### State

The blind refuter's client keeps no state. The server's data can be rebuilt from $rk$, which the seed regenerates byte for byte. A fold-decrypt client may be cloned between sessions, but must not be rolled back inside one (Proposition G.1).

The message $rk$ is large. In the parameter set of Bae, Cheon, Kim and Stehlé, a switching key at the full modulus has $2\cdot 3\cdot 2^{16}$ coefficients of 1,598 bits, or 79 MB, and a bootstrap needs a key for each rotation that it uses. The refuter's $`\pi_{wf}`$ must bound the noise in all of them, and its open proof holds them all. A public seed for the uniform halves would halve the size, with the expansion modeled as a random oracle in $`\mathrm{Adv}_{\mathrm{cpa}}`$.

Either construction makes proofs of its own format, which shows who delegated and so splits the users into two groups, unless one circuit wraps delegated and local proofs alike.
