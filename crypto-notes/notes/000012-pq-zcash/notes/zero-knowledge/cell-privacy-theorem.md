# A privacy theorem for the cell design

[The cell design](../systems/cell-design.md) is a shielded pool that builds each transaction from identical cells, each with two inputs and two outputs. We want its payments to stay private as wallets are really used: restored from backups, cloned, fed stale chains, made to reuse randomness, and asked to hand some keys to a server. Some of this does leak, so the first difficulty is to say what privacy means.

In the Zerocash game of [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), the adversary submits pairs of requests and tries to tell the two sides apart. A written rule bars pairs that differ in public. With our many keys and commands, we let the challenger compute that rule. It runs both requests *symbolically*, writing a serial number for each value derived under a key that the adversary lacks, and accepts the pair if the outputs show the same pattern.

Take a one-cell payment between accounts whose keys are all hidden, and look only at its two nullifiers and two commitments. Paying Bob reads $(1,2,3,4)$, and so does paying Carol twice as much, so the design must hide the difference. Now let the payment be dropped and built again from the same note. That note's nullifier repeats, and the retry reads, say, $(1,5,6,7)$. A payment from another note would read $(5,6,7,8)$. The game refuses this pair: the link between a payment and its retry is a leak that the design accepts.

Here we prove Theorem 5 of [the specification](../systems/cell-specification.md), in the design's keyed-data hash mode. The theorem bounds the adversary's advantage on the pairs that pass. It covers classical attackers, and quantum ones in a smaller game. Whether a key is revealed is decided when it is made, and we assume that the symbolic wallet captures the real one's branches and flow of data.

The proof turns on its order. Commitments and nullifiers are BLAKE3 hashes computed in a circuit, and we cannot replace them by random strings while an honest proof attests to them. So we start with the keys that no circuit uses, then make the proofs independent of their witnesses, and only then treat commitments and nullifiers as PRF outputs.

In the resulting bound, forging a proof or a signature helps only while wallets are running. It is of no use to someone who records the chain and attacks it later. With BLAKE3 idealized, we estimate the terms for guessing keys at 211 classical and 103 quantum bits, against 125 and 62 for forged spends. The KEM's terms come on top, and revealing some values lowers the figures (Section 7).

## 1. Model and interfaces

### The objects

A transaction has $m$ cells. A cell has two *actions*, $j=0,1$, each of which spends a note, possibly a dummy, and creates one. An action publishes a nullifier $nf$, a commitment $cm$ and an encrypted value $hdr$. The cell adds a 24-byte nonce $N$, a KEM ciphertext $c$, a sender's record $out$ and a memo $mem$. An action's *label* $ad$ is a hash of $(nf,N,j)$. An output is either a payment or an *own* output, which returns to the builder.

A *device* holds the seed and signs the transaction's digest, the *sighash* $sh$. Its *host* selects the *plan* of a payment, builds it, keeps a log of approvals and proves. A *version* is one proved instance of a transaction, with a 16-byte salt $s$ and an *anchor*, the root of the note tree that it spends from.

We work in the keyed-data hash mode (Appendix A.12 of [the design](../systems/cell-design.md)), where the circuit computes these BLAKE3 hashes for a note of value $v$ at tree leaf $\lambda$:

```math
ow=H_{ow}(nk,pol),\quad pk=H_{pk}(ow,bl),\quad cm=H_{cm}(v,\rho,rcm,pk),\quad nf=H_{nf}(nk,rcm,\lambda,bl).
```

Here $ow$ names the owner and $pk$ the address, $nk$ is the nullifier key, $bl$ and $rcm$ are blinding values, and $\rho$ makes the note unique. The policy $pol$ hashes the account's threshold and the root $kr$ of a tree of its members' verification keys $ak$. That tree's last leaf has a secret preimage $lf$. Adjacent cells share a link $lk$, which hashes their running state with a secret $salt$.

The other keys are used only outside the circuit, in the hashes $H_2$, $G$ and $B_2$ and in the PRF $F$ built from $H_2$.

| Key | Role |
|-|-|
| $fvk$ | The full viewing key, holding the account's index $idx$ and each member's secret view bytes. It gives the view seed $vs$, and so $nk$, $lf$ and $vr$. |
| $vr$ | Gives $iv$, $chg$ and $ovk$. |
| $iv$ | Gives $dk$, which derives an address's diversifier $d$ and its $bl$, and the detection key $dt$, which derives its tag $sg$ and KEM key $ek$, and decrypts. |
| $chg$ | Derives own outputs and dummies. |
| $ovk$ | Derives a payment's KEM seed $\mu_s$ and masks $out$. A fresh secret $fs$ is mixed in if no record is wanted. |
| $k$, $km$ | A note's key, which gives $rcm$ and masks $hdr$, and its memo key. For a payment, $k=G(\text{note};\mu_s,ad,d,pk)$. |
| $r$ | A build's randomness: a hash of the host's random bytes $z$, secret hedge keys $hk$ and the plan's digest $V$. |
| $e$ | The same for proving: a hash of random bytes $z'$, the hedge keys and what is to be proved, including the running states and the signatures. It gives $s$, the link salts and the seeds of proofs. |

A wallet scans with three *trials*: In for receipts, Own for own outputs and Out for its recorded payments. Each finds a candidate $k$ and runs Open, which unmasks $hdr$ and recomputes $cm$.

### The assumptions

**M0.** $H_2$, $G$, $B_2$, the block header hash and the call $X_0=XK(seed)$ that derives transparent keys are random oracles, and no circuit evaluates them. BLAKE3 is a concrete function. The adversary $A$ makes $T_1$ *online* queries, which are all those before the last step of the challenger $C$, and $T$ in all, in a *depth* of $D\le T$ rounds. $C$ makes $l$ classical calls. We write $p=2^{-256}$. Honest parties' channels are ideal, and $C$ speaks only in answer to a command, with the time as an argument (compare rule DK4 of the specification).

**TD′ and EC.** Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), the circuit has a *simulation trapdoor*. It checks a statement and witness, and that its public input is that statement's digest, but waives the last check given an $`s^*`$ with $`H_{td}(s^*)=0`$. The target is a public constant, so nobody generates a secret, and whoever found a preimage could forge proofs. TD′ says that $`s^*`$ exists. EC says that one valid statement and witness $`(x^*,w^*)`$ are public, so that $`(x^*,w^*,s^*)`$ is a witness for every statement digest.

**WI.** With true randomness, $n$ proving attempts, aborts included, are witness indistinguishable up to $d_W=\sqrt{2n\kappa}$. This is Theorem 4 of [the hiding proof system](hiding-binary-iop.md) with Theorem C.1 of [unlinkable re-proofs](unlinkable-reproofs.md). In the keyed-data mode [the cell's proof](../recursion/cell-leaf-extraction.md) has *sealed* Merkle leaves, which mask a leaf's digest rather than its contents; for these see D2, D3 and the remark on hiding after Theorem A of [the pinned folding level](../recursion/pinned-folding-level.md). With $40\cdot2^{13}$ leaves that proof has $\kappa=40\cdot2^{13}p=2^{-237.7}$. The prover actually expands a seed through a cascade of hashes. Its PRF advantage $`e_{coin}`$ is taken with one $(x,w)$ per seed and over all the attempts made from that seed.

**PRFs.** $e_P$ is the sum of the multi-user PRF advantages for five kinds of key:

- $salt$ in $`H_{lk}`$;
- $rcm$ in $`H_{cm}`$, where it spans two blocks, and in $`H_{nf}`$;
- $bl$ in $`H_{pk}`$, and in $`H_{nf}`$ on distinct $\lambda$;
- $nk$ in $`H_{ow}`$ and $`H_{nf}`$, for up to $2q+2n$ calls (Section 2 defines the counts);
- the six values from $lf$ up the key tree to $kr$, each used once, in the hash above it.

The largest probability of any one value is $spr$ for $`H_{cm}`$ over $rcm$, $spk$ for $`H_{pk}`$ over $bl$, and $spn$ for a dummy's nullifier over $bl$, with $\lambda$ varying with $bl$.

**S0.** The seed enters only $H_2$ and $XK$. The key $ak$ and the signatures are functions of $sk=H_2(seed;\text{tag},\text{path},\text{ver})$, the message, one firmware build and the device's randomness, and honest signatures verify. The *upgrade word* $uw$, reserved for a later change of signature scheme, is $H_2$ of the seed and path under a tag of its own. $`P_{sig}`$ is the probability that two values $ak$ or $uw$ from distinct calls are equal, or that two runs give one signature.

**The KEM.** $`e_{DK}`$ is the advantage in game DK2′ of [the labeled KEM](../delivery/cell-labeled-kem.md), whose Theorem A bounds it for wrapped ML-KEM. Theorem 1 and Appendix L of [the second page on our diversified KEM](../delivery/lwe-diversified-addresses.md) do so for its parameter set L34. The adversary has addresses issued and learns their *classes*, meaning which share an $ek$. It obtains challenges $(c,k)$, and may query a re-encrypting Dec on anything. In the ideal world, classes are uniform with independent keys, $c$ is a filler made by the algorithm Fill, and $k$ is uniform. Only its owner accepts a challenge $(ad,c)$. Otherwise acceptance by an address is a test that ignores its owner, and at most one address passes. Both $e_P$ and $`e_{DK}`$ are taken against adversaries that hold $`s^*`$.

Dec accepts a filler with probability at most $fil$, and $e_f$ bounds decryption failures. The last field of $c$ is $x_c=d\oplus G(\text{mask};\mu_s,ad)$. A memo is encrypted in SIV mode, with the 16-byte tag $F(km;ad,cm,\text{text})$ and the pad $F(km;\text{tag})$, and request ids have 32 bytes.

### Closing oracle inputs

Our main tool is Lemma K3 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md), a relative of the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). The challenger may *close* a set of inputs to the oracle $H$, such as the *row* of all inputs with a given tag and key. In the lemma's ideal world $R$, its calls on closed inputs go to a private oracle $H'$. The adversary still sees $H$, except at points that the challenger *releases*. The closed and released sets are $Cl$ and $Rel$.

To notice the change, the adversary must query a closed input, after it is closed or before. Let $\alpha_i$ be the probability in $R$ that round $i$ of its queries meets $Cl\setminus Rel$, and $\beta_j$ the probability that the new points of close $j$ meet $Db$, the record of earlier queries. For quantum queries, $Db$ is the compressed database of [Zhandry](https://eprint.iacr.org/2018/276). The worlds differ by at most $\sum\alpha_i+\sum\beta_j$ classically, and by $2\sqrt{D\sum\alpha_i}+\sum\sqrt{2\beta_j}$ in general. A *coined* close, whose set is chosen by randomness drawn at that moment, also has a sharper bound.

## 2. The game

In the game $\mathrm{PRIV}^b$, $C$ holds the honest seeds, devices and logs. $A$ sends pairs of commands $(cmd_0,cmd_1)$, and $C$ runs $cmd_b$. After the last pair $C$ falls silent, and $A$ eventually outputs 1 with probability $P_b$. Its advantage is $\mathrm{Adv}=\lvert P_0-P_1\rvert$. The commands follow Sections 6 to 8 of the specification:

- Seed, Enrol, Account and Host make a seed, enroll a shared account, make an account and give a host some level of keys.
- Addr issues an address and *hands* it to $A$. Only if $A$ has $dt$ may the address be withheld instead, and then for good. With $dt$ shown, $d$ is never redrawn to choose a class.
- Build, Log, Approve, Prove and Release make a transaction, and Mint makes a coinbase output. Log runs the device's checks D1–D3 and the retry rules Y1–Y4, and writes an entry.
- Share sends a co-signer the plan, cells, signing scope, request id and Y3 bit. A joint step advances a payment with several payers, whose nonces are drawn separately from $z$.
- Delegate hands cells to a prover, and Shadow makes *shadows*, off-chain cells that attest to a payment or an address. Both count as sending $N$ and $hdr$.
- Scan reads a chain, and Disclose opens an output. Tell gives $A$ a predicate of the plaintext and sent strings in a host's result.
- Feed gives a host a chain, and Restore, Clone, Rollback and Crash act on its state.

Users' decisions are arguments. Chains, versions, server answers, proofs, paths, *carries* (the state passed between joint payers) and other parties' cells and plans are strings from $A$, common to both sides. Enrollment nonces are fresh. Other randomness is fresh, chosen by $A$, or a replay of hidden randomness in the same role.

### Shown and hidden keys

The *oracle keys* are the seed, view bytes, enrollment nonces, $vs$, $vr$, $iv$, $chg$, $ovk$, $dk$, $dt$, $hk$, $z$, $V$, $r$, $e$, $fs$, $k$ and $km$, with the intermediate values $F(vs;\text{nk})$, $F(dk;\text{bk},\dots)$ and $F(e;\text{coin},i)$. The *circuit keys* are $nk$, $bl$, $rcm$, $salt$ and $lf$. We also count as keys $\mu_s$, $ow$, $idx$ and the $pk$ of an address that is not handed.

Each side may mark any of the following as *shown* when it is first made: a seed, $fvk$ with its nonces, $hk$, $vr$, $iv$, $dt$, $ovk$, $chg$, $nk$, $idx$, $bl$, $rcm$, $k$, $fs$, $salt$ or $F(e;\text{coin},i)$. It may also show the compact viewing key $vk=(nk,vr)$, or the proving key $pak$, which is $nk$, the threshold and the preimages of all leaves of the key tree. A marked key is sent at once, except that a cell's keys wait for its $N$. Seed always shows $X_0$.

A call is *closed* if its input holds a hidden key, and *open* otherwise, and we use the same words for its output. An account is *closed* if its $fvk$ is hidden. Only $C$'s hosts enroll such an account, and they log it or name it to a device only for their own builds. $A$ names other paths and accounts in all its device calls.

Showing one key often exposes others, so the game makes the adversary declare them too.

**Rule X.** An unmarked key is shown only if $A$ chose it, an open call outputs it, or it is *brought* as below. A brought key must be shown from when it is first made, or $C$ refuses. A brought address counts as handed.

- $chg$, $iv$ and $bl$ each bring $ow$, and $nk$ brings $pol$.
- $fvk$, Delegate, an open $e$ and the salt of an open link state each bring $pak$.
- A member's seed brings $fvk$, and so does a member that $A$ made. A host run by $A$ brings the keys of its level.
- An open $out$, an address attestation, an address's $bl$ and a payment's $rcm$ each bring the address.
- $k$ brings $pk$ and $\mu_s$, and $dt$ brings the $\mu_s$ and $d$ of receipts.
- Only $z$, an $hk$ or view bytes in $V$ can close $r$. An open $r$ brings $fvk$ and its payees' addresses, and bars a repeated $z'$.

Some commands need keys to be shown. Share to $A$ needs $fvk$ and the plan's $k$ and $fs$. Delegate needs every key of the witness, and sends $s$ and $F(e;\text{coin},i)$. A carry needs its salt, and an open $e$ needs its inputs. Disclose, or paying an address that $C$ did not issue, needs $k$. A proof with an open seed needs what Delegate needs. It is then an open function of $(x,w)$ and the seed, and steps 3 and 4 below skip it.

### The symbolic run

A *term* is a constant, a *serial*, or an open function of terms. A serial stands for a random draw, an $sk$ or the output of a closed call. It is identified by its *name*, which Table 1 gives for the main fields, with shown arguments appearing by value. Any other serial, such as a shown key, $ow$, $\mu_s$, $sk$ or $X_0$, is named by its draw, or by its call's tag, the names of its hidden keys and the values of its other arguments. $`\mathrm{Sym}_0`$ and $`\mathrm{Sym}_1`$ run the two sides' commands on terms. When a string from $A$ equals a sent serial, they read it as that serial, or as the first such serial in the pattern. In names and in the tests below, a sent serial stands for the string that was sent in its place, on both sides, and an open function of sent values for its value.

**Table 1.** The names of serials. The KEM's identifier is part of the names of $d$ and of an address.

| Field | Hidden key | Name |
|-|-|-|
| $N$, order of actions, Fill's randomness, filler, $fs$, request id | $r$ | the build ($z$, $hk$, input of $V$), and an index |
| $s$, $salt$, proof seed | $e$, through $z'$ or $hk$ | input of $e$, an index and, for a seed, the prover's own bytes |
| $d$ | $dk$ or $z$ | account, mode of drawing, argument |
| $sg$ | $dt$ | the address (account, $d$) |
| $ek$ | $dt$ | account, class |
| $c$, as Fill of a serial | $\mu_s$ and $dt$ | label |
| $out$ | $ovk$ or $fs$ | label |
| $hdr$, $mem$, $rcm$ | $k$, through $chg$, $\mu_s$ or $pk$ | label |
| a dummy's $\rho$, $rcm$, $bl$ | $chg$ | account, $N$, $j$ |
| $pk$, $cm$, $lk$, $pol$, $idx$ | respectively $bl$, $rcm$, $salt$, $lf$, a nonce | that key |
| $nf$ | the first hidden one of $rcm$, $bl$, $nk$ | respectively $(rcm;\lambda)$, $(bl;\lambda)$, $(nk;rcm,\lambda,bl)$ |
| $sh$, sent before its cells | an unsent $out$ | the data that it covers |

A wallet also branches, so the symbolic run must answer its tests without knowing the values of unsent serials. Call an object *listed* if $C$ built it. There are five kinds of test.

- **Z1 (trials).** Under shown keys, run the trial. Under hidden keys, answer as follows, and then check that the note covers any fee charged to it.
  - With $chg$ hidden, Own accepts exactly the account's listed own outputs $(ad,cm,hdr)$. If $k$ is shown, it accepts exactly when the label is listed and Open passes under $(pk,k)$.
  - With $ovk$ hidden, Out accepts exactly the listed recorded payments $(ad,cm,hdr,out,x_c)$.
  - On a listed $(ad,c)$, the owner's In, with $k$ hidden, accepts exactly when $(cm,hdr)$ is listed and any open Dec passes. Other accounts reject Fill of a serial. In other cases, In takes each handed address's verdict $(v,k,\text{text})$ from its real owner, and rejects for a hidden $pk$.
  - A memo under a hidden $k$ decrypts exactly when it is listed.
- **Z2 (occurrence).** Whether a nullifier, a pair $(nf,cm)$ or a transaction id occurs is decided by its string if it is sent or open. Otherwise the answer is no. The same goes for whether a nullifier is that of the dummy at $(N,j)$.
- **Z3 (equality).** Call inputs, ids, paths, and an address read against a request's are compared as terms. No string equals an unsent serial.
- **Z4 (plaintext).** Ranges, the circuit's rules A1 and B, carries, payability, price, input selection, splitting, fitting, waits and pruning are computed on plaintext, choices and strings. The status of an action or a log entry, Y1–Y4 and Prove's stops are functions of the log and the verdicts of Z1–Z4. Serials are never sorted.
- **Z5 (verification).** Checks of signatures, proofs, paths and a header's digest of the scanned data are open, or true for $C$'s own objects.

**EQ.** $C$ refuses a pair unless both symbolic runs give the same success bits and the same *pattern*: the same terms, up to one bijection of serials for the whole game, in the manner of [Abadi and Rogaway](https://doi.org/10.1007/s00145-001-0014-7). A cell's digest counts as the cell, and a proof as its seed's name and its statement's term. An $sh$ sent before its cells remains a serial, and Release sends it again. If none of $C$'s cells has an unsent closed $out$, sending $sh$ counts as sending the cells.

Two random *choices* affect the pattern: a build's order of actions and, if $dt$ is hidden, an address's class. If the names on both sides are new and closed, $C$ computes its own side's choice and draws the other by a coupling that $A$ supplies, with uniform marginals. Otherwise the other side uses its stored, open or independent value. Both choices are sent and kept, even if the pair is refused.

The game has two variants. In the *strings* game, the symbolic runs read any data that they are fed. In the *ledger* game, invalid data is dropped by a public test, and Approve also sends $sh$ to $A$. The symbolic runs then ignore an action that shows a sent or open nullifier of a closed account, unless it is *in place*: in its listed cell, under an $sh$ so sent. They test this by comparing terms, as in Z3. So EQ no longer stops $A$ from probing wallets with a copy of such a nullifier, and we must show that it cannot make the copy valid.

**LIM.** Counting both sides, there are at most $n$ each of seeds, enrollment nonces, cells, builds, proving attempts, addresses (issued or accepted by Dec), output slots supplied by $A$, and notes per $pk$. There are $U\le n$ accounts, $B$ closes, $q_m$ altered memos and $q$ trials, each a test of one output by In, Own or Out under one account. A call that $C$ repeats on the same input counts once, here and in $l$. $P_N$ and $P_d$ count the pairs of nonces and of diversifiers within one account, with all mints as one, in which the later value is a new serial, or the earlier is a serial that is still unsent when the later appears. A diversifier is a serial if $dk$ is hidden, whether it is the default one, numbered or drawn. It is also a serial if it is drawn from a hidden $z$. A seed has at most $U_s$ closed shared accounts, and $P_i$ counts the pairs of a closed $idx$ and another shared path under the same seed.

### What we assume of the wallet

**SYM.** Hosts and devices branch only on Z1–Z5. Sorting the keys $ak$ only moves arguments.

**DF (data flow).** Every value that $C$ sends is described by its term, with serials named as above. Under Rule X, a hidden value is read only where Sections 4 and 5 say it is.

These two say which values a wallet looks at, and the theorem adds that the hashes, proofs and ciphertexts hide them. We read both off the specification's written rules. Proving them for a formal model of the wallet, or for code, is an open problem. A field with the wrong name, or a key that Rule X forgets, could let a pair pass EQ and win the game outright.

## 3. The theorem

Much of the bound is the price of closing oracle inputs. When an input can hit any of $\nu$ hidden keys, one use of K3 costs

```math
K(\nu)=2\sqrt{DT\nu p}+B\sqrt{4T_1p}+2B(B+l)p+l\nu p.
```

For classical $A$, replace the first two terms by $(T+T_1)\nu p$.

Let $\mathrm{col}$ be the probability that $C$'s values show a hash collision within the $T_1$ online queries (CR1–CR3 of [the transfer bounds](../systems/cell-transfer-bounds.md)). Accidental repeats and false acceptances cost

```math
g=P_N2^{-192}+(P_d+P_i+q_m)2^{-128}+(q+1)g'+q\,fil+4n\,spr+2q(spn+p)+2B(B+8n)p+n^2\,2^{-247}+P_{sig},
```

where $`g'=4\,spr+2^{-235}`$.

Two terms arise only in some games, and are zero otherwise. A hidden $pk$ or $ow$ is an output of BLAKE3 that can also serve as a key to an oracle, which runs against the order of our proof. If an address's $pk$ is hidden or an own output's $k$ is disclosed, this circularity costs $`\mathrm{circ}=e_P+U(T_1+l)\,spk`$ classically, and against quantum queries

```math
\mathrm{circ}=2\sqrt{De_P}+4\sqrt{DTnp}+2\sqrt{2n(T_1+l)\,spk}+2nU\,spk.
```

If a closed shared account's 16-byte index is shown, the adversary can search for another enrollment with the same index. This costs

```math
\mathrm{enr}=(T_1+n)(U_e2^{-128}+15np),\qquad U_e=\min(U,15U_s).
```

**Theorem 5 (privacy).** In model M0, assume TD′, EC, S0, SYM and DF, and leave out the keyed ids of seen entries (Section 7). With the counts of LIM, let

```math
\delta=K(3n)+\mathrm{col}+e_{coin}+d_W+e_{DK}+K(2n)+\mathrm{circ}+e_P+K(n)+g+\mathrm{enr}.
```

For classical $A$:

- **(a)** In the strings game, $\mathrm{Adv}\le2(\mathrm{col}+\delta)$.
- **(b)** In the ledger game, $`\mathrm{Adv}\le2(\mathrm{col}+\delta)+\varepsilon_{int}`$. Here $`\varepsilon_{int}`$ is $\mathrm{col}$ plus the probability of theft from the closed accounts (event I3 of the specification) by an adversary that makes $T_1$ queries and also does the work of $C$'s hosts and provers.
- **(d)** Both bounds hold in the game $G^{00}$, where $A$ chooses each plan: the fields of $V$, the id and the bits, with inputs given as references to notes credited under the anchor.

For quantum $A$, (a) and (b) hold in the game without the retry rules Y1–Y4, enrollment, chosen plans or $vk$.

Part (c), for an observer of the chain alone, is sketched in Section 6. The quantum proof follows the steps below, and is completed in Section 4 of [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md).

Only $K$, $`e_{coin}`$, $`e_{DK}`$, $\mathrm{circ}$ and $e_P$ grow with all $T$ queries, and $d_W$ depends on no count of queries. The term $\mathrm{col}$ inside $\delta$ pays for step 2 of the proof, and the one beside it for Lemma ML. If a wallet scans through its own detection server, that server's Dec verdicts join Z1, and the classical bound gains terms $T_1Up$ and $e_f$.

M0 counts only queries to its oracles, while BLAKE3 and the lattice problems are concrete. So $\mathrm{col}$, $`e_{coin}`$, $`e_{DK}`$, $e_P$ and $`\varepsilon_{int}`$ also depend on $A$'s time and code. Following [Rogaway](https://eprint.iacr.org/2006/281), we read them as the advantages of the explicit programs that the proof builds from $A$. Those for $`e_{DK}`$ and $e_P$ take $`s^*`$ as advice, and the others take none (Appendix C.2 of [the design](../systems/cell-design.md)). Each runs $A$ and $C$ once, including both symbolic sides and up to $n$ proving attempts. It keeps lists of up to $T_1+l$ entries, and passes $A$'s queries on to the oracles of its own game. It supplies any oracle that the game lacks, for classical $A$ from a list of up to $T+l$ entries.

Quantum queries cost these programs more. A random polynomial supplies an oracle in about $4(T+l)^2$ multiplications, at least $2^{154}$ at the counts of Section 7 (K6 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md), which also prices the alternatives). The programs behind the quantum $\mathrm{circ}$ test each query, in superposition, against a table of hidden values. With L34, the programs that answer Dec without keys search the compressed database, in time of order $T(T+q)$ (Section 2 of the quantum proofs for delivery).

## 4. Lemmas

### State and names

A host's cache holds only functions of its keys, its settings, the chain and any server's answers, so losing or copying it changes only what the host must read again. Let $G^+$ be the real game, and $G^0$ the game without caches in Section 8 of the specification. In $G^0$ we let $C$ also hand over the hashes of the headers that it is fed. These are answers to open calls on $A$'s strings, which no step of the proof needs to keep from $A$.

**Lemma ML (statelessness).** For every $A$ in $G^+$ there is an adversary in $G^0$, a wrapper around $A$ that holds no key and has the same counts $T_1$, $T$, $D$, $l$ and LIM. On each side, the probabilities of any output in the two games differ by at most $\mathrm{col}$.

*Proof.* Every write keeps each cached record a function of the settings in its name, the keys, the chain up to a block hash, the block hashes that it holds and any server's answers whose hash it names. A step is a place at which a call may write, numbered whether or not it writes, so the numbers do not depend on the side. A place at which nothing is written, reached or not, leaves the state as it was. For each side, $C$ stores the sessions, the RAM and the log's entry, if any, that every step leaves. The wrapper stores each host's block hashes, the answers that $A$ gave as a server, step numbers for its sessions, RAM and log, and a mask of lost writes, none of which needs a key. It gets the block hashes from $C$, with no query. A host with no cache computes a record again from the same keys, blocks and answers, which repeats calls and adds to no count. Replaying the surviving writes, and ignoring edits to lost entries, gives the same log. A record is used only if its block hash lies in the fed chain, and reads are checked against that chain's digests, so both are functions of the chain unless a hash collides. A failed check reads no key, and what is read depends only on the birthday, height, tip and settings. ∎

Next, distinct builds should get distinct names, even if the host's randomness is replayed.

**Lemma Hr.** After step 1 of Section 5, a closed $r$ is uniform for each name. Equal names give equal bytes, except with probability $\mathrm{col}$.

*Proof.* The input of $r$ holds a hidden key. The bytes are a function of $r$ and the input of $V$: a build has one range of actions, own memos are empty, change is split by the order, and the log and the chain act only through $V$. For a shadow, the sighash in $V$ fixes the nullifier, and so the value. ∎

**Lemma U1.** Cells of distinct builds of an account, the later with a closed $r$, differ in $N$, and so in labels and dummy names, and none is tried before it is sent. This fails with probability at most $P_N2^{-192}+\mathrm{col}$.

*Proof.* Step 1 halts otherwise. We pay for that after step 8, where an unsent $N$ is uniform by Hr, and nothing reads it. ∎

**Lemma He.** After step 1, which halts if U1 fails, a closed $e$ is uniform for each name, and its input fixes $(x,w)$. Distinct names give distinct inputs, except in the events counted by $\mathrm{col}$, $`P_{sig}`$ and $P_i$.

*Proof.* As for Hr. In the input, $N$ fixes the build by U1, $sh$ fixes the rest of the transaction, and the anchor fixes the paths, in a payer's shadow too. ∎

### Trials and forgeries

**Lemma Gam.** For all but a fraction $2^{-249}$ of oracles, and for every output slot and every $pk$ or $ow$, at most a fraction $g'$ of note keys $k$, or of KEM seeds, passes Open.

*Proof.* The rows of $F$ are independent, and each key passes with probability at most $spr$. A binomial variable $X$ has $`\Pr[X\ge2\,\mathrm{E}X+t]\le2^{-t}`$. Take $t=1{,}500$ and a union over $2^{1250}$ cases. Repeat this for the seeds, which map to keys through $G$. ∎

Two events of the real ledger game concern copied nullifiers. Int is the event that valid data shows a sent or open nullifier of a closed account out of place, as a symbolic run judges it. Stop is the event that a path in $A$'s device calls is a closed account's, or that a test of Z2 or Z3 meets the value of an unsent serial.

**Lemma U2.** The two symbolic runs judge Int alike. On each side, Int occurs with no Stop up to that time with probability at most $`\varepsilon_{int}`$.

*Proof.* By EQ the sides have sent the same terms at the same places. A sent nullifier is a serial on both sides or on neither, and a serial's account is closed: a shown $fvk$ opens $nk$, $chg$, $dk$ and $dt$ and brings $pak$, and $dt$ brings the $\mu_s$ and $d$ of receipts, so every $rcm$ and $bl$ of that account's notes is shown. An open nullifier is one term in shown values, among them $nk$, which may be shown while $fvk$ is hidden: alone, in $vk$ or in $pak$. If the account is closed, $vs$ is hidden, since it cannot be marked and only the call on $fvk$ outputs it. Then $nk$ is the output of a closed call, and so a serial, which was sent when it was made. Otherwise $nk$ is an open function of the shown $fvk$, and so no serial. Equal patterns put serials at the same places, so the sides agree on whether the account is closed. The cell that lists a nullifier is read off the sent terms. So is the $sh$ that covers a cell, since it is either open or sent again at Release. Before that, the cells under it hold an unsent $out$, so by Z3 no string has it as its digest.

For the bound, run $A$ with all hosts and provers, and without $`s^*`$, in the theft game of Appendix C.3 of [the design](../systems/cell-design.md). At the first Int, output the chain and the host's opening. By Rule X all members of a closed account have hidden seeds, so its policy is honest. With no Stop, $A$ has not named the account to a device, so every approval for it followed a Build and an Approve of $C$. Unless I3 occurs, a device approved this $sh$ over this action, and unless a hash collides, $sh$ fixes the cell. Then the action is in its listed cell under an $sh$ sent at Approve. A symbolic run could judge otherwise only if that cell or another under $sh$ held an unsent serial, and a string equal to it is a Stop. ∎

### What the patterns show

EQ is exact but hard to read. With no keys shown, it is close to the leakage list $L$ in Section 8 of the specification, whose main items are each version's cell count, transparent items and anchor height, and which nullifiers repeat. Our proof does not treat three items of $L$: the seed and index of an own transparent item, the read level and mempool setting, and the anchor height and block of a payer's attestation.

**Lemma L+.** In the ledger game with only addresses shown, suppose that the sides agree on those three items. Then the patterns agree exactly when the sides agree on the rest of $L$ and on Tell. Here $L$ includes the positions at which nullifiers repeat, which addresses share $ek$, repeats of $sh$ at Approve, and which salts $s$, links and proofs repeat. It is read on the plans and bits that the host's selection gives, with the orders of actions and the classes that the two sides drew.

*Proof.* Lengths, fees, the public balance and the anchor's context are functions of the cell count, transparent items, anchor height and chain. Every other field is a serial, and ids are not sent. Serials repeat exactly when names do, and two nullifiers share a name exactly when they have the same leaf. The order of actions decides only where such repeats stand, and a class only which addresses share $ek$. Only the name of $ek$ shows an account. Signatures enter the pattern only through the input of $e$, which names the salts, links and proofs. Beyond the repeats that the lemma lists, nothing shows a note's age, value, payee or text, whether it is recorded or a dummy, or the scope, threshold or quorum. ∎

Two runs of Prove derive the same salt, link or proof only if a $z'$ is repeated. In that case they can show whether the quorum changed. Let the host of a 1-of-2 account be rolled back, and make the same payment again at the same anchor, with all randomness replayed. Then $s$ repeats if the same member signs, and changes if the other one does.

A choice can also leak through its distribution: the positions of repeated nullifiers show runs of actions under one policy. Nor does the lemma bound what selection shows. For a wallet that signs its anchor, Lemma NI and M3–M5 of [a companion page](cell-privacy-standard-mode.md) do that.

With keys shown, Rule X and Table 1 decide which fields stop being serials. The result is the specification's table of what each revealed key opens, with some concessions. A shown key counts as shown from its creation. A joint payer sees whole cells, and a prover sees $N$, $hdr$ and whole addresses. The pair $(pk,k)$ counts as $\mu_s$, $chg$ reads a shadow's outputs, $ow$ identifies a disclosed own output, and $hk$ with a chosen $z'$ opens the witness.

**Lemma VK.** Suppose that $vk$ is shown, that $pak$ and $idx$ are not, and that no transparent item, in a plan or in the data that a host reads, has a key at the account's path. Then the account's kind, index, threshold, size and members occur in sent terms only inside the names of serials. They affect the pattern only through plans, choices, the cell counts of shadows, reads, success bits and, if a $z$ or $z'$ is repeated, which builds, salts, links and proofs repeat.

*Proof.* Only a single account has transparent keys, and they are open functions of its index and of $X_0$. But no item has such a key, so none is sent, and the tests that look for one answer no. By DF, there are four other kinds of reader. Derivations from a member's path lie in rows of its seed, as does its hedge key. The hashes that give $vs$, the account's name and $V$ are closed by the view bytes, so $r$ and the fallback hedge key $F(vs;\text{hedge})$ stay closed. All of the account's builds put the same description of it in $V$. But each member has its own hedge key, so whether $r$ repeats when $z$ does can depend on whose host builds. States, signature checks and signatures leave the witness in step 4, while $lk$ and $e$ are closed by Rule X, and a closed link state holds only the running balance. States, signatures and hedge keys stay in the input of $e$, where they decide only whether $e$ repeats when $z'$ does. The key tree is read only by $pol$, which is a serial after step 7. ∎

### The cost of a close

Keys are made throughout the game, so $A$ might have queried a row before $C$ closes it. If nothing has yet depended on the key, that can only be a blind guess. The next lemma shows this for quantum queries too.

We use K3 with the halting rule K7 S2 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). The challenger $`C^*`$ halts at the first bad step, and $R_0$ is an ideal run equal to $`R(C^*)`$ until then. Closes occur only while $C$ runs, so after at most $T_1$ queries. Let $Op$ be the inputs of $C$'s open calls so far, with $\lvert Op\rvert\le l$.

In $R_0$, let the keys $y_1,y_2,\dots$ be independent of each other, of $H$ and of all other randomness, with no value more likely than $p'$. A key is *unread* while no message, branch, open call, released point or released answer has depended on it. A close is *keyed* if two conditions hold. First, the run so far, reading no unread key, fixes that the close happens now, and fixes some tags and an index $j$ with $y_j$ unread. Second, every $x$ in its set has one of these tags and $\mathrm{win}(x)=y_j$, for a *window* map $\mathrm{win}$ fixed by that run and the other keys. A keyed close that meets $Op$ is a bad step.

**Lemma (close bound).**

- **(i)** A keyed close has $\beta\le T_1p'$.
- **(ii)** It meets $Op$ with probability at most $lp'$.
- **(iii)** For classical $A$, if on every branch at most $\nu$ keyed closes have the tag of any one input, their $\beta$ sum to at most $T_1\nu p'$.
- **(iv)** Part (i) holds in the tested run of K3P, the variant of K3 in [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md), if $y_j$ is drawn, or is an entry of $H'$ first called, just before the close.

*Proof.* A query or open call touches only the entries at its own inputs, and closed calls go to $H'$. So at every close, each database in the support of the state has at most $T_1$ points outside $Op$.

(i) The branches of $`R(C^*)`$ that have not halted carry the state of $R_0$, and on them the close misses $Op$. So $\beta$ is at most the probability in $R_0$ that it meets $Db$ outside $Op$. Split the run by the time of the close, by $j$, by all that $R_0$ has read and by the other keys. On each part, $\mathrm{win}$ and $Op$ are fixed. The routing of queries reads only $Rel$, so the state of $(A,H)$ is in product with $y_j$. Measure $Db$: each of at most $T_1$ points has $\mathrm{win}(x)=y_j$ with probability at most $p'$. Now sum over the disjoint parts. Part (ii) is the same count over $Op$.

(iii) Fix one of $A$'s first $T_1$ queries $x$, and the $`i`$th later keyed close with its tag, for $i\le\nu$. Neither depends on that close's key, so the close holds $x$ with probability at most $p'$. Sum over both.

(iv) Tests and steps diagonal in $Db$ keep the bound on the support, and $y_j$ is in product with the projected state, whose norm is at most 1. ∎

**Lemma BT.** Given DF, and W1–W3 of step 1, every close in steps 1, 6 and 8 that $\mathrm{circ}$ does not pay for has $\beta\le T_1p$.

The formula for $K$ allows $2T_1p$. For keys with no value more likely than $p'$, the same proof gives the term $B\sqrt{4T_1p'}$.

*Proof.* The specification gives the keys of these closes at least 256 bits, so it is enough to show that the closes are keyed. K3's bound $\sqrt{2\beta}$ applies whether or not a close is coined. Halting when one meets an earlier open call costs $Blp$ by (ii), which fits in $K$ beside $2B^2p$ for keys or points that meet and $l\nu p$ for later open calls.

In step 1, let $R_0$ index a closed entry by its tag, the names of its hidden keys and the values of its other arguments. With $\mathbf w$ the values that key no call closed in that step, it takes each new hidden key outside $\mathbf w$ from the $y_j$, and all other randomness and closed answers from $\mathbf w$. It keeps the halts that test $\mathbf w$ and strings, and drops those that test keys. By W3 it equals $`R(C^*)`$ until keys or points meet or an open call lies in $Cl$. By W1 no key is ever read, so $\mathbf w$ and $A$'s view fix the time of each close and which key it uses. W2 gives the window. For $idx$, that is the nonce left when the others are struck from the sorted list. A replay closes nothing new.

In step 6, the row of a hidden $k$ or $km$ is closed when that key is drawn or first output, so (iv) applies. The entries read by the ideal KEM's test are left out, as in Section 4 of the quantum proofs for delivery. The other closes are paid in $\mathrm{circ}$.

In step 8, the $y_j$ are the closed 48-byte records $out$, drawn directly since step 2, and the digests of closed points below $sh$, the transaction id and the transparent sighashes. $R_0$ indexes entries as in step 1, and answers Z1–Z3 on unsent values by terms. A closed point holds, in a fixed position, an unsent $out$ or the digest of a closed, unreleased point. No message holds such a digest, since a cell's digest counts as the cell and inner digests are not sent. So the key is unread. ∎

### Seeded randomness

For concrete BLAKE3, $`e_{coin}`$ is a PRF advantage. To see what size to expect, let the cascade use an oracle $h(\text{tweak};\text{key};\text{data})$ with 32-byte keys, which no circuit evaluates, and fix all other functions.

An attempt with seed $y_0$ sets $y_i$ to the first 32 bytes of $`h(t_i;y_{i-1};a_i)`$ for $`0<i<c`$, where $a_i$ is fixed by the registry of circuits, the prover's build, the proof's shape and $(x,w)$. Its randomness is $`h(t;y_{c-1};0)`$ for a set of output tweaks $t$. These and $`t_1,\dots,t_{c-1}`$ are all distinct. Any fixed window for $y_0$ serves as well, such as the one in Section 1 of [closing atomic runs](../quantum-proofs/closing-atomic-runs.md).

**Lemma (seeded coins).** Let at most $n$ seeds be hidden, uniform and independent of all else, with one attempt each, of length at most $c$. Let no $y_i$ be read outside these calls, and count $C$'s other calls to $h$ in $l$. Then replacing each seed's expansion by true randomness costs

```math
e_{coin}\le2\sqrt{DTnp}+2\sqrt{T_1n\,c(c+1)p/2}+n^2cp+lnp.
```

For classical $A$, replace the first two terms by $(T+T_1)np$.

*Proof.* Apply K3 with nothing released, treating each seed as one run of Lemma K3c in closing atomic runs. Draw $y_0$ at its first use, close and call each point $`(t_i;y_{i-1};a_i)`$ in turn, and then close the output row under $`y_{c-1}`$. Repeats are closed calls. Halt if a set meets $Cl$ or $Op$, or an open call lies in $Cl$.

Each of the $c$ layers holds a given input with probability at most $p$. So K3c applies with $`P=\sum_{i\le j}\sqrt{p_ip_j}=c(c+1)p/2`$. Points of $Op$ are never closed, so its $T$ is $T_1$, by the bound on the support above with $Cl\cup Op$ for $Op$.

In $R_0$ each run has a private table, so its randomness is uniform and its keys are never read. An input's tweak selects one layer, whose $n$ keys it meets with probability at most $np$. This gives $\sum\alpha\le Tnp$, classically $\sum\beta\le T_1np$, and $lnp$ for open calls. Two runs share a key in some layer with probability at most $n^2cp$. ∎

If the prover keeps its seed from one attempt to the next, halt at the first abort and add $`np_{ab}`$, where $`p_{ab}`$ is the probability of an abort with true randomness. Doubled, at $n=2^{40}$, the term in $T$ gives 215 classical and 106 quantum bits. At $T_1=2^{64}$ the second term adds $2^{-58.5}$ for $c=2^{16}$, or $2^{-62.5}$ for $c=2^{12}$.

## 5. Proof of (a), (b) and (d)

By Lemma ML we start from $G^0$ on side $b$, and nine steps turn $C$ into $`\mathrm{Sym}_b`$. Each bounds the change in probability of every event on $A$'s view and $C$'s history. Some steps add a halt. A halt is charged once, in the game where we bound it: for any output $E$, the later steps carry the single event "$E$, or a halt", as in S2 of K7. $C$ runs both symbolic sides throughout. When it recomputes a value, as a device's checks do, it repeats closed calls.

**Step 1 (oracle keys).** We use K3 once, releasing nothing. When a hidden seed or key of $F$ is made, close its rows; for $k$ and $km$, do so only for listed own outputs. Close, as single points, the other calls that hold a hidden oracle key other than a $k$ or $km$. Halt if keys or points meet, if an earlier or later open call lies in $Cl$, if U1 fails, or if a path in $A$'s device calls is a closed account's.

Let $\mathbf w$ be all the values that key none of these calls, among them the circuit keys, $idx$, $\mu_s$, $sk$, $X_0$, $N$, $s$, the seeds of proofs and KEM keys, pads and the candidate keys of trials. By DF:

- **(W1)** Messages, branches, witnesses and open calls read only $\mathbf w$. The open calls here are those of provers, the KEM, signatures, payments' note keys and trials.
- **(W2)** Each member of $Cl$ holds a hidden key in a fixed window.
- **(W3)** The keys are random draws, or outputs with distinct names.

So the keys are uniform given $\mathbf w$ and the view. An input has one tag, and a tag meets at most $3n$ rows or points. Seeds, enrollment nonces, accounts, builds and proving attempts number at most $n$ each, and the worst tag is that for $bl$, with addresses and own outputs. With BT, this costs $K(3n)$.

A closed $idx$ is now uniform. If it is not shown, it meets only the test on paths, which costs $P_i2^{-128}$. If it is shown, an enrollment query names at most 15 drawn nonces, and so can aim at only the $U_e$ indices of their seeds. It names a nonce not yet drawn with probability at most $15np$. This gives $\mathrm{enr}$.

**Step 2 (names and verdicts).** By Hr, U1 and He, and barring a repeat among the pairs that $P_d$ counts, we can index the private tables by terms. An open diversifier may equal an earlier one that is open or sent, but names and tests read both by value, so the two sides take them alike for one address. Draw each closed $out$ directly, and stop computing $V$ and the address fingerprint for a hidden $pk$. Halt if a leaf $\lambda$ gets two openings. We then answer three tests from lists, at the cost of $\mathrm{col}$ and parts of $g$.

- For Own with $chg$ hidden, an unlisted label gives a fresh $k$, and Gam applies. Under a listed hidden $k$, another pair $(cm,hdr)$ either unmasks the same value and is rejected, or gives a fresh $rcm$ and passes with probability at most $spr$.
- For Out with $ovk$ hidden, a new $(ad,cm)$ or another $out$ gives another address and a fresh seed, and Gam applies. Otherwise, acceptance with another $hdr$ or $x_c$ is a collision of $`H_{cm}`$, $F$ or $G$, found without $`s^*`$. The listed fields pass, since Out reads only $x_c$ from $c$.
- With $chg$ hidden, a dummy that was never built has a fresh $bl$, read nowhere else. We answer that a nullifier is not this dummy's, at $spn$ per action.

Each trial falls under one of these cases or the halt of step 6, and costs at most $g'$. A hit of Z2 or Z3 on an unsent value halts the game, and with it $A$. Step 9 pays for that. A hidden $\mu_s$ is now read only by encryption and by $G(\text{note};\cdot)$, once per label.

**Step 3 (the prover's randomness).** Hidden proof seeds are uniform, one per name, and only the cascade reads them. Replace its output by true randomness, for $`e_{coin}`$.

**Step 4 (trapdoor).** A host proves exactly when Z4 and Z5 pass, and its witness is then valid, since credited notes meet the circuit's rule S1. Replace the witness by $`(x^*,w^*,s^*)`$, for $d_W$. The proofs are still real proofs. So merging, cutting and the facts for pruning, all functions of sent data, run unchanged inside an adversary $A'$ made of $A$, the prover and $`s^*`$. Scopes, states, signature checks, paths and unsent signatures now occur only as arguments of closed calls.

**Step 5 (KEM).** The reduction runs $A'$ and $C$, with one wallet for each hidden $dt$ and KEM identifier. All the addresses that these wallets issue are handed. The reduction asks for a challenge at each label that pays one of them with $\mu_s$ hidden, and builds other payments from the address. It answers In through Dec, for $`\mathrm{Sym}_{1-b}`$ too. For $`e_{DK}`$, the challenges become fillers with uniform keys $k$.

**Step 6 (payments' note keys).** We use K3 again, closing the rows of payments' hidden $k$ and $km$. If $dt$ is shown, only a hidden $pk$ protects $k$. So for each hidden $pk$, made at Addr or at the first trial where Dec accepts its $d$, we close the row $G(\text{note};\cdot,\cdot,d,pk)$ and the rows of its outputs. For a disclosed own output, we close the point $F(k;\text{bl},ow)$ that gives its $bl$. We also halt if an unlisted pair opens under a closed $k$, which has probability at most $spr$ for its fresh $rcm$, or if an altered memo passes.

In world $R$, nothing reads $k$, and only BLAKE3 and the halts read $pk$ and $ow$. The reductions of step 7 can therefore test whether a query hits one of them. The closes that hold $pk$ or $ow$ are coined, by $bl$ or $k$, and BT covers the rest. The cost is $K(2n)+\mathrm{circ}$.

**Step 7 (circuit keys).** The hidden circuit keys are now random draws, read only by their own calls. We replace those calls by random functions, for $e_P$, in this order:

1. $salt$.
2. $rcm$. Each is used with one $(v,\rho,pk)$ and one $(nk,bl)$, so dropping these from the name leaves the distribution unchanged.
3. $bl$, which now occurs only in $`H_{pk}`$, and in $`H_{nf}`$ with a shown $rcm$.
4. $nk$, which now occurs only in $`H_{ow}`$, and in $`H_{nf}`$ with shown $rcm$ and $bl$. This includes dummies tried under a shown $chg$.
5. $lf$, if $pak$ is hidden; otherwise $pol$ is open. Since step 4, $lf$ and each value above it are read only by the next hash, with known other arguments. Six hybrids make $pol$ uniform.

**Step 8 (sighash).** A sighash may be sent before its cells. We use K3 on $B_2$, closing the points from a cell's digest of $(out,mem)$ up to $sh$, the transaction id and the transparent sighashes. Each is keyed by an unsent $out$ or a digest above it, and is released when its last $out$ is sent. This costs $K(n)$.

**Step 9 (tests).** Serials are now uniform for each name, and each pad is named once. A trial of a filler errs with probability $fil$. Apart from the pairs that $P_N$, $P_d$ and $P_i$ count, Z2 and Z3 err only if a 256-bit serial equals another serial or an earlier string, which for tried dummies adds $2qp$. A test on an address that was withheld reads its $pk$ too. This is the rest of $g$. We have reached the game $I^b$, in which $C$ is $`\mathrm{Sym}_b`$ and draws each serial at first use.

**Step 10 (the two sides agree).** Fix the oracles, and draw the serials, choices, $sk$ and the ideal KEM's keys from the same randomness in $I^0$ and $I^1$, taking each serial by its first place in the pattern. By induction the views are equal. Both games run the same two symbolic sides on the same verdicts and shown values, so they halt and refuse alike. Equal patterns give equal strings and released points, and neither run reads an unsent serial. Each side has moved by at most $\mathrm{col}+\delta$, which proves (a).

For (b), let $S$ be the strings game with three changes: invalid data is dropped by the public test, Approve sends $sh$, and $C$ ends the game with no output at the first Int. Steps 1 to 10 apply to $S$ as they stand. The test is open (Z5), an $sh$ sent at Approve is a serial of Table 1 that step 8 treats, and Int is a function of the two symbolic runs. Before Int the symbolic runs of the ledger game have no action to ignore, so on each side that game agrees with $S$ until Int. Write $P^S_b$ for probabilities in $S$, and $P^I$ for those in its last game, which is the same for both sides. Stop is among the halts of steps 1 and 2. So for either output $E$, by U2,

```math
P_0[E]\le P^S_0[E\vee\text{Stop}]+\varepsilon_{int}\le P^I[E]+\mathrm{col}+\delta+\varepsilon_{int}\le P^S_1[E]+2(\mathrm{col}+\delta)+\varepsilon_{int},
```

and $`P^S_1[E]\le P_1[E]`$.

For (d), the steps used only two facts about Build: Hr, and that inputs are credited notes. So selection may read the plan from the command. ∎

## 6. An observer of the chain alone (sketch)

Someone who sees only final blocks should learn less about versions that were never mined. Those can still leave a trace. Proofs are merged into *stamps*, and a version that is *cut* from a stamp leaves a digest of its statements behind. The salt $s$ keeps that digest from identifying them.

Let $C$ also run the relays, aggregators, provers and miners. Prove marks each version as mined or never mined, the nodes' choices are coupled, and EQ must pass with certainty. EQ now compares:

- the mined versions, by L+, height and position;
- the blocks' maps of their stamps;
- each stamp's whole merge tree, with its ids, levels and repeats of leaves and proofs, where a leaf that is never mined counts as its seed's name and a serial, or as its seed's name and its statement's term if $A$ can learn its salt: the salt is open, is that of a mined version or is sent at any time in the game, as by Delegate, or a proof with an open seed has it in its witness;
- the nullifiers and anchor of every cell below a mined stamp, mined or not, if the specification's pruning scheme QT is on.

**Theorem 5(c), in sketch.** In this game the bound gains $2e_s$, where $e_s$ is the multi-user PRF advantage of $s$ in the last block of the statement hash, against holders of $`s^*`$.

*Proof sketch.* The only public input of a cell proof is its statement's digest. So after steps 3 and 4 a proof with a hidden seed depends on nothing else but true randomness, drawn once for each name of a seed. A proof with an open seed is an open function of terms that EQ compares. A merge proof need not hide, and costs no further $d_W$ or $`e_{coin}`$. Its witness consists of its children's proofs and digests and, under QT, the nullifiers and trie roots of cleared cells, so a stamp is a function of these and of the nodes' coupled choices. After step 7, a salt that $A$ cannot learn in one of the ways listed above is read only by the hashes of its statements. Treat it as one more circuit key, and those digests become serials. The other digests are open functions of terms that EQ compares. ∎

## 7. Bits and limits

The terms $e_P$, $`e_{coin}`$, $e_s$, $\mathrm{col}$ and $`\varepsilon_{int}`$ have no numerical value for concrete BLAKE3, and we have no bound on its $spr$, $spk$ or $spn$. If each key were granted only BLAKE3's 128-bit target, the sum over some $9n$ keys, with a proof's seed counted as one, would leave $e_P$ and $`e_{coin}`$ about 84 classical bits at the counts below, and no quantum figure.

To estimate the terms we move to model M, in which the compression function is also an oracle and proofs are ideal, and take $spr=spk=2^{-248}$. There, Lemma M67 of [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md) sketches most of steps 6 and 7 as one use of K3, with no $\mathrm{circ}$, for the smaller game of Theorem 5's quantum part and with $nk$ shown only as part of $pak$. The two parts that it leaves aside raise the count to $K(5n+U)$. In each account's key tree we close the call under $lf$, and then each call under the value below it. An input's tag selects one of these layers, and so at most $U$ keys. For tried dummies we close $nk$ as a row and take $spn=2^{-248}$: a given value has $2^8$ preimages among the $2^{256}$ values of $bl$ with probability at most $`1/256!<2^{-1683}`$, which leaves room for a union over the other arguments. We count $K(2n)$ as well.

Take 256-bit keys and digests (profile P1), with $n=q_m=2^{40}$, $U=2^{30}$, $B=P_i=2^{46}$, $q=2^{74}$, $l=2^{76}$ and $P_N=P_d=2^{81}$. The table gives $\log_2$ of the queries at which each part of the bound reaches 1, rounded down. [A script](../../code/zero-knowledge/cell-privacy-theorem/) computes every row and the other figures of this section. The Module-LWE advantages and the KEM's other hash and sampling terms come on top.

| Term | Queries | Classical | Quantum |
|-|-|-:|-:|
| Guessing keys: the parts of $K$ and $`e_{coin}`$ in $T$ | all | 211.4 | 103.1 |
| Collisions, in (a) | online | 127.5 | 84.1 |
| Forged spends and collisions, in (b), reaching 1/2 | online | 125.5 | 62.3 |
| The salt $s$, in (c), with one cut version per transaction and anchor | all | 127.0 | 62.0 |
| $\mathrm{enr}$, one shared account per seed | online | 123.0 | 60.0 |
| $\mathrm{enr}$, 64 per seed | online | 117.0 | 57.0 |
| $\mathrm{enr}$, $U_e=U$ | online | 97 | 47 |
| Diversified KEM (L34): failures | online | 207.6 | 102.8 |
| Wrapped ML-KEM-1024 (MK): failures | online | 139.8 | 69.4 |
| Wrapped ML-KEM-1024 (MK): pairs of openings | online | 123.5 | 82 |

The first row is within five bits of a search for any one of $2^{40}$ keys, which takes about $2^{216}$ classical or $2^{108}$ quantum queries. Its quantum figure falls to 99.1 at $n=2^{48}$, and rises to 166.2 at depth $D=2^{40}$, or 144.2 at $2^{62}$. Model M matters where $\mathrm{circ}$ applies. In M0, with $e_P$ valued as $K(5n)$, the square root in $\mathrm{circ}$ leaves only [50.5 quantum bits](../../code/delivery/delivery-kem-quantum/bounds.out) (Section 4 of the quantum proofs for delivery).

The row for forged spends adds five collision terms to the bound on spend authority in Section 4 of [the transfer bounds](../systems/cell-transfer-bounds.md), with twelve levels of recursion and the challenger's $l$ calls as honest work. It takes the hypotheses of Theorem E there, among them correct circuits and the random-oracle heuristic at each level. The rows for $s$ and $\mathrm{enr}$ reflect 16-byte values. Our quantum proof omits enrollment, so those quantum figures use the estimate $\mathrm{enr}=8(T_1+1)^2U_e2^{-128}$.

The failure rows are limits of our proofs, which sum an average failure rate over all keys and queries (Sections 4 and 5 of the quantum proofs for delivery). With $n_K=8U$ ML-KEM keys and rate $\delta_K$, the term in the bound on the advantage is about $4n_KT_1\delta_K$, or $8n_KD_1T_1\delta_K$ for quantum queries in $D_1$ rounds. We use FIPS 203's $\delta_K=2^{-174.8}$, which is a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). The last row is the other part of $e_f$, that one ciphertext has two openings. It is about $T_1^2\sigma$ with $\sigma=2^{-249}$ (Section 2 of [the labeled KEM](../delivery/cell-labeled-kem.md)), and for quantum queries we estimate it as $T_1^3\sigma$, as for a collision search. We count this part, and classically all of $e_f$, twice, because the ideal world has a key per class, and then double it. The two formulas in $\delta_K$ include these factors, and the last row multiplies its own by 4.

The Module-LWE terms face all $T$ queries, and can give out well before the first row. With at most $n_1$ payments to one key, the doubled classical bound multiplies the advantage on the sender's side by $4.4\,nn_1$ for L34. For wrapped ML-KEM the factor is $48\,n_Kn_1$, with ML-KEM's own hashes as random oracles (Lemma M′ of the labeled KEM). The quantum bound puts $D$ times such a product under a root.

To see the scale, model each advantage as $T$ over the [core-SVP cost](../../conventions.md#block-sizes), at block size 624 for L34 and 877 for ML-KEM-1024, and take $D=T$. At $n_1=n$ the term then reaches 1 at 100 classical and 40 quantum bits for L34, and at 177 and 76 for wrapped ML-KEM. Each halving of $n_1$ adds one classical bit and half a quantum bit, up to 140 and 60 for L34 when each address is paid once. The model leaves out the reductions' own work (Section 3), which includes the challenger's $l$ calls and, against quantum queries, the simulation of the oracles. With compressed oracles the reductions take time of order $T(T+q)$ for L34 and $T(T+l+16q)$ for wrapped ML-KEM, and the quantum figures 40 and 76 [fall to 3 and 37](../../code/delivery/delivery-kem-quantum/bounds.out). For wrapped ML-KEM, a PRF in place of the oracles, with quantum RAM, gives 75 and adds its own advantage under the root (Sections 3 and 5 of the quantum proofs for delivery). These too are limits of our proofs.

Some terms do not depend on $T$. At $T_1=2^{64}$ quantum queries, the closes and a repeated diversifier each contribute $2^{-46}$. The four collision terms add $2^{-47}$, by Lemma 3C of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) with $l$ classical calls, for about $2^{-45}$ together. Altered memos add $2^{-87}$, the proofs $2^{-97.3}$ and a repeated nonce $2^{-110}$. At the same count, our bound on failures is $2^{-77}$ for L34 and $2^{-10}$ for wrapped ML-KEM, and our bounds for forged spends and enrollment are vacuous.

These figures take a fresh seed for every proving attempt. A prover gets one by hashing the attempt's number into the seed with $H_2$, as [our prototype](../../code/shared/cell-prototype/cell/src/proofs.rs) does. An attempt aborts with probability $`p_{ab}\approx2^{-64}`$ (Section 1 of [the page on the cell's proof](../recursion/cell-leaf-extraction.md)), and the specification's prover then tries again from the same seed. Lemma (seeded coins) covers that prover only until the first abort, which adds $`2np_{ab}=2^{-23}`$ to the bound.

The salt's term depends on how often a transaction is proved. A one-cell transaction has no links, so its versions at one anchor have statements that differ only in $s$, and one guess is tested against all those that were cut. If at most $\nu$ versions of a transaction are cut at any one anchor, we take $e_s=T\nu2^{-128}$ classically, and $2\sqrt{DT\nu2^{-128}}+2\sqrt{T_1n2^{-128}}$ for quantum queries.

The table has $\nu=1$. There, limiting depth to $2^{40}$ gives 82 bits at $T_1=T$. The second quantum part, doubled, is already $2^{-10}$ at $T_1=2^{64}$. Each doubling of $\nu$ takes one classical bit and half a quantum bit off the table's row, down to 87 and 42 at $\nu=n$, the most that the game allows.

For $2^{128}$ quantum queries (profile P2), the same formulas ask for 306 bits in every key and every digest that serves as one, 261 in $s$ at $\nu=1$, 270 in $idx$ at $U_s=64$, and 388 in digests that must resist collisions. At these widths the bound on forged spends gives 126.7 bits, even with the smaller round errors of that profile in Section 4 of the transfer bounds. The KEMs' seeds keep their lengths, so their terms for guessing secrets stay at 111.0 bits for L34 and 103.3 for wrapped ML-KEM (Section 5 of the quantum proofs for delivery).

### Where the theorem stops

**Seen entries.** When a host reads a version with one of its own actions that it has not logged, it makes a *seen* entry, with the id $F(vr;\text{sid},txid)$. That call needs its own place in Table 1 and in step 1. Extending the proof to it is open.

**Keys.** An adversary that decides later which keys to reveal, reads a disk or forges a $vk$ is outside the game. So are replayed enrollment nonces and relayed enrollments. In our design, a relay that makes two enrollments collide on the 16-byte index gets the view of the new account that results, for $2^{64}$ classical or $2^{43}$ quantum queries (Appendix B.2 of [the design](../systems/cell-design.md)). Transparent keys get no privacy, since $X_0$ is shown, and plans may not have own transparent inputs under keys that do not come from the seed.

**The KEM.** With $dt$ shown, a request may not name a class of wrapped ML-KEM. A Dec that compares only the shared key, without re-encrypting, adds the terms of Theorem K of the labeled KEM, which also treats ML-KEM's own hashes as random oracles, or for quantum attackers those of Theorem QK of the quantum proofs for delivery.

**The surroundings.** The game does not model timing, transport, stem relay, screens, fetching a memo after a hit, checksums or changes of consensus rules.

**The standard hash mode.** With BLAKE3 called only through its public interface, Section 4 and Appendix C of [the standard mode](../systems/cell-standard-blake3-mode.md) prove parts (a), (b) and (d) for classical attackers. [The companion page](cell-privacy-standard-mode.md) carries them to a wallet that signs its anchor.
