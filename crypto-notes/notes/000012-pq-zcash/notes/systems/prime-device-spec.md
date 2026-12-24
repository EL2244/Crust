# The prime design: a signing device that keeps only its seed

How much can a hardware wallet promise if it remembers nothing? Our *device* holds a seed, and has no clock, counter or files. Every request reaches it through a *host*, the untrusted computer that lays out payments and proves them. This page specifies such a device for [the prime design](prime-design.md), which keeps Tachyon's layout on hash-based recursive proofs.

The device recomputes what it signs, and reduces a transaction to things that a person can check: who is paid what, the most that the miner can take, the last height at which it can be mined, and a short name for one input. By default it also rebuilds the payees' ciphertexts, since a shielded note that nobody can find is as good as lost.

For a simplified model we prove in Lean that this screen is true of what is mined, assuming that witnesses can be extracted from proofs, that coin ids are used once and that approvals follow the model, and barring a hash collision, a hash output of zero or a forged signature. Two further results are argued on paper, given witnesses and barring a collision or a zero output. A scan finds the notes whose ciphertexts the device has checked, if these decapsulate correctly and payees' addresses were properly issued. *Founding*, the setting up of a shared account, gives honest members the seats meant, if they compare the account and the seats that their devices show. We also argue that the signer's two bounds cover our derivation of keys.

[A model](../../code/systems/prime-device-spec/) of the device, an honest host and the scan tests the rules against a lying host. The rules ask a great deal of the owner. Several of them answer [specific attacks](#attacks-that-shaped-the-rules), two of which would otherwise allow theft.

## One approval

Alice spends notes worth 60 and 50 to pay Bob 80, with 28 in change and 2 for the fee. Her host sends this *plan* to the device. The device derives the change address for itself, so it knows that the 28 stay hers. It shows one *line*, 80 to the fingerprint of Bob's address, and the *fee number* $F=110-80-28=2$. Alice gives her *approval*, and it signs.

A malicious host might cut her change to 8. If it pays the missing 20 to itself, a second line appears. If it leaves them to a friendly miner, $F$ becomes 22. The device has accounted for every input and output, so the value has nowhere else to go.

The host might instead build the change correctly, and keep the randomness of its commitment to itself. The screen is true and the note is Alice's, but she cannot find or spend it. It is *stranded*, and the host can ask a ransom. So the device checks the transaction's *memo*, the encrypted data that gives Alice and Bob their new notes, and Bob a short *text*.

Or the host might keep the signature, report a failure, and offer to try again with other notes. Both transactions could then be mined, and the device cannot remember the first. Alice has to remember for it. Each screen gives a *short name* for one input, and she approves a retry only if it shows the same name. The two transactions then share an input, so one chain can hold only one of them.

Much therefore rests on Alice. [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034) model hardware wallets formally, and show the attacks that succeed when a party departs from the protocol. We too give rules for each party: device (V, M), owner (O) and host (G).

## Notation

A *word* is 32 bytes, and $H$ is a hash with a separate tag for each use. Labels that begin with A, C, K, P, S, T, U or X and have a number are those of [the ledger rules](prime-design-rules.md).

An account is one word, $\mathsf{avk}$. It commits to a signature scheme $\mathsf{alg}$, to $n$ *seats* of which $t$ must sign, and to a secret viewing root $\mathsf{vr}$. A seat holds a *key leaf*: a key's digest, and an *upgrade word* reserved for a later change of scheme. An account is *single* or *shared*. For each index, $\mathsf{vr}$ gives an address's spend key $\mathsf{ak}$ and the key $\mathsf{pk}$ to which notes are paid.

A note of value $v$ with randomness $\mathsf{rcm}$ has the commitment $`\mathsf{cm}=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\mathsf{tx})`$, where $\mathsf{tx}$ is the id of the transaction that creates it. A *coin*, on this page, is a transparent (public) one. It has an id and is paid to an *owner word*, which hashes a salt $b$, a signing policy and an upgrade word.

The shielded part of a transaction is its *bundle*. Each *action* in it, a spend or an output, shows a word $\mathsf{rk}$. This commits to the action, under a blinding word $\theta$, and to a word $\mathsf{au}$ that says who must approve it. A *fee-cap word* $\mathsf{fcw}$ does the same for the *fee note*, which has value $w$, pays a fee of at most $\mathsf{feemax}$ and returns the remainder as *fee change*. The value that leaves the shielded pool apart from the fee is $\mathsf{vBal}$. An account signs $`M=H_{\mathsf{msg}}(m,c,\mathsf{avk})`$, where $m$ is the sighash, which fixes $\mathsf{tx}$, and $c$ is a hash chain over the words that it approves (K13).

A bundle is proved against an *anchor*, a digest of the chain up to some block, and the proof with the values that it covers is a *stamp*. The anchor's *epoch*, a span of $E=4096$ blocks, may not pass a bound $\mathsf{emax}$ hidden in $\mathsf{fcw}$. A transaction also has a public expiry height, or 0 for none. $\mathsf{MAX}$ is the largest value and $\mathsf{ELAST}$ the last epoch, and a new epoch's anchors wait for $\mathsf{HOLD}=10$ blocks. A block is *final* at depth $\mathsf{DEEP}=100$.

## The device's rules

**V1 (firmware).** The firmware, never a host, fixes the network, the suites and the branches. A *suite* is a named set of derivations with a [memo profile](#memo-profiles), checked or opaque. Its derivations are fixed to the byte, with test vectors, before any address is issued under its name. A *branch* is a set of consensus rules, and comes with its txid code, memo version, set of KEM keys and admitted schemes. A branch that raises $\mathsf{HOLD}$ has a new memo version. Addresses and loads follow the branch in the screen's heading (V4). Updates add to these lists and tighten tests. They drop no scheme or suite, reuse no name or number, and change no derivation and no byte of what the hash signer outputs (V2).

**V2 (derivation and signing).** Signing seeds, upgrade words, parts (V3) and a single account's $\mathsf{vr}$ are hashed from the raw 256-bit seed, the network, the scheme, the suite, and the account's index or label. Each use has its own tag, its arguments are encoded injectively, and tags keep indices apart from labels. An account has one key for all its coins, whose scheme is SLH-DSA (T1a).

[The hash signer](../signing/recursive-hash-signer.md), the default for shielded spends, draws no randomness. For each signing seed and message, every build outputs exactly the bytes that its specification defines. A build that would output others is another scheme, with its own number $\mathsf{alg}$ and therefore other keys. Schemes whose standards take signing randomness, such as SLH-DSA, have it hedged with the seed, the key and the message.

**V3 (requests).** The device answers four requests: show an address, export, load a shared account, and approve. Setup makes the seed on the device and shows it once, for the backup of O1. After that, nothing but the answers to these requests leaves it. An export holds the suite, scheme, index or label, $\mathsf{avk}$, $\mathsf{vr}$, the key leaves and the public keys, including the key for coins.

For each request the owner enters, on the device itself, a suite, a scheme, and either an index below 8 or "shared". The defaults are the checked suite, the first scheme and index 0. The device then runs the *account test* before anything else.

- A single account has the device's key leaf alone, at seat 0, and $t=1$.
- A shared account comes from its members' *copy*: a label, $t$, and for each of $n$ seats a key leaf and a secret *part*. The device tests that $1\le t\le n\le 16$, that seats are filled from 0 without gaps, that no two key leaves agree in either field, and that each field and part has 32 bytes. Its own key leaf and part must be at the same seat. Then $\mathsf{vr}$ is the hash of the network, suite, label, scheme, $t$, the $n$ leaves and the parts, and $\mathsf{avk}$ follows by K1, with the seats from $n$ on left empty.

**V4 (screens).** Every screen is headed with the request, network, branch, firmware, suite, scheme, and the account's index or short name $N(\mathsf{avk})$. A load adds $\mathsf{avk}$, $t$, $n$ and the number of the device's own seat. Here $N$ is a tagged 64-bit PRF, under one key that comes from the seed and never leaves the device. All other words, numbers and texts are shown in full, with texts escaped. What is shown is what is hashed, in one pass, for a request of any size.

Address and load screens appear only after all tests. Nothing leaves the device until all tests have passed and the owner has consented to this one request, after its last screen. The one exception is the test of a replayed link in V6, which comes just before the signature on that coin. Unlocking the device is not consent. After a hardware fault there is no reply.

**V5 (addresses).** The request gives an index $j$ in the *shown range* (rule 1 of [the memo standard](#memo-standard)). The device derives the address, by the memo standard if the profile is checked. It shows the address's kind (coin, or note with its format) and its *fingerprint* $\mathsf{fp}$, the hash of the network, the kind and the whole address. An address for coins is just the owner word of V7. Only single accounts have these, with $`j<2^{16}`$, and $j$ is shown too. Every address carries a checksum that covers its network and kind.

**V6 (approval).** The account approves the whole bundle, and the device opens no word of another party. The host *lists* the ids of the account's coins that the transaction spends. Each must be an input, and *own* as V7 defines it. The other coins spent are *foreign*. If any coin is listed, the account must be single and must hold the $\mathsf{fcw}$ of the bundle, if there is one. Without a bundle, every coin must be listed.

The device recomputes each $\mathsf{rk}$ and the $\mathsf{fcw}$.

- It tests $v,w\le\mathsf{MAX}$ and $\mathsf{feemax}\le w$, with $\mathsf{feemax}=w$ unless the fee change is the account's own.
- A note claimed as own, as every spent note must be, comes with an index. From it the device derives $\mathsf{pk}$ and, for a spend, $\mathsf{ak}$, which is the spend's $\mathsf{au}$.
- Outputs and $\mathsf{fcw}$ take $`\mathsf{au}=H_{\mathsf{ak}}(\mathsf{avk},H_{\mathsf{be}}(k,\mathsf{ids}))`$, where $k$ is a blinding word, and $\mathsf{ids}$ holds the listed ids for $\mathsf{fcw}$ and is empty otherwise. Apart from V9, $\theta$ and $k$ may be any words.

The results must be distinct and exactly the bundle's words, and must arrive with the $\mathsf{rk}$ ascending and $\mathsf{fcw}$ last. The chain $c$ takes them in that order. Without a bundle there are none, and $c$ is the empty chain $c_0$.

The device recomputes $\mathsf{tx}$ and $m$ from the parsed bytes. It signs $M$, and for each listed coin it signs $(m,\mathsf{id})$, having recomputed the coin's owner word and matched it with the one in $m$. It may hold the ids in memory. Or it may chain the listed ones while hashing and have the host replay them backwards, testing each link before its signature. To refuse repeats in that case, it has the host send all the input ids once more, in strictly ascending order and before the last screen. It compares the sums, modulo $2^{256}$, of a PRF over the input ids as parsed and as sent again, under a key from the seed.

The device also refuses:

- an unknown branch or transaction format, nonzero unused bytes, or a number that does not fit its field;
- an amount or $\lvert\mathsf{vBal}\rvert$ above $\mathsf{MAX}$, or a nonzero $\mathsf{vBal}$ with no action;
- an id repeated in the transaction or in the list;
- a coinbase, or a request with no spend and no listed coin;
- $\mathsf{emax}\ge\mathsf{ELAST}$, whatever the expiry, or expiry 0 with no bundle.

It does not test balance, the bounds on sums, zero owner words or C1a (that something is used up), since a transaction that fails these is never mined. Nor does it test the other ranges of C1.

**V7 (what is kept).** The account *keeps* each output that claims an own index, and $w-\mathsf{feemax}$ of an own fee note. Such an index must lie in the *change range* of the memo standard, in either profile. An output to any other address of the account passes only as a line.

An owner word is *own* if and only if the account is single and the device recomputes every field: $b=H(\mathsf{vr},\mathsf{avk},j)$ for any $j$, the scheme SLH-DSA, $t=n=1$, least height 0, the account's key for coins, and upgrade word 0. If the owner asks on the device, one transparent output is *marked* as change. It must be own, with $j$ the full hash of the transaction's first input id, and be worth at most the listed coins.

**V8 (what is shown).** An approval shows the following.

- A numbered line for each output that is not kept, even of value zero, and separately for each transparent output. There are no other lines. A line gives the value, the kind, and the fingerprint of an address of that kind that holds the output's $\mathsf{pk}$ or owner word. With checked memos a note's line also gives its text.
- The sum of the listed coins, and that of the foreign coins.
- The exact values of $F$, with its sign, and of the last height, both defined below.
- The txid $\mathsf{tx}$.
- The short name of one spent note or listed coin, picked by the host. If the owner asks on the device, all are named, as they are hashed. The name is $N(\mathsf{kind},\mathsf{cm})$ or $N(\mathsf{kind},\mathsf{id})$. A shared account shows a full tagged hash instead.

```math
F=\text{spends}+\text{all coins spent}-\text{outputs}-(w-\mathsf{feemax})-\text{transparent outputs}.
```

The ledger enforces $\text{spends}-\text{outputs}=\mathsf{vBal}+w$. The miner receives $\mathsf{vBal}+\mathsf{fee}$, plus the coins spent, less the transparent outputs. That comes to $F-(\mathsf{feemax}-\mathsf{fee})$, which is at most $F$ whichever fee the host later picks.

An anchor serves in its own epoch and the next, so a bundle cannot be mined after block $(\mathsf{emax}+2)E-1$. The *last height* is this, or a nonzero expiry if that is smaller or there is no bundle.

**V9 (checked memos).** In the checked profile, a transaction with a bundle must pass tests M1–M5 below. The branch's memo version says whether change is an output of its own (*unfolded*, the default) or is *folded* into the fee note. It also fixes the value of $\mathsf{HOLD}$ in M2, and the scan (rules 7 and 8) by which hosts read the memo. Notes at the record's key (rule 4) are own, at the index that the device derives, whatever the host claims. The fee note must be the one of M2, and only what M4 allows is kept beside it. Equal lines are both shown.

## Memo profiles

The profile is part of the suite's name, which keys hash, so an account has one profile for life. If both are used on one chain, the difference shows.

The *checked* profile applies V9. Its aim is that every note of value can be found from seed and chain, and that a note's commitment binds its text. No privacy theorem covers this profile as specified. In a simplified Lean model of how its memos are built, without padding or the device's tests, and with epochs shifted by the lag between a wallet's anchor and the tip, six *clauses*, or restrictions on the attacker, suffice, with ideal proofs and encryption, a random oracle and classical attackers, for an altered form of [our privacy game](../zero-knowledge/privacy-game.md) whose own clause on memos we do not count (Theorem 4 of [the Lean checks](prime-lean-checks.md)).

In the *opaque* profile the device hashes the memo unread. Of an address only $\mathsf{pk}$ is bound, no text is shown, and the screen also gives the sum and count of what is kept. A malicious host still cannot redirect a line. But it can strand or ransom kept value, receipts and payees' notes, by withholding an $\mathsf{rcm}$, an index or a key. It can also split change into dust, take $\mathsf{feemax}-\mathsf{fee}$, and claim credit for a payment by attaching its own reference or refund address.

## Memo standard

A memo has two kinds of reader. A payee gets an *entry*, encrypted with ML-KEM, that opens their note. The payer gets a short *record*, under a symmetric key, that opens the change and the fee note.

All of a plan's randomness comes from that key and a public nonce $z$. The device can therefore check an entry without decrypting it, by building it again from the address, value and text that it will show. And the payer, restored from a seed, can reopen the change from $z$ and the record.

Rules 1–6 give the format and M0–M6 the device's part. They bind as far as V5, V7 and V9 cite them. Rules 7 and 8 are the scan, which binds honest hosts through G6 and G7. Rules 9–14 describe one possible host, the *scanning wallet*, which treats its files as a cache and tries to decrypt every payment. [The page on wallets](../wallets/prime-wallets.md) gives its costs.

Proposition 1 shows that the scan finds what the device has checked, and no theorem covers the rest of these rules as specified. The rules rely on the correctness, IND-CCA security and key privacy of ML-KEM, on AES-256 as a PRP, on PRFs and collision resistance, and on the ledger's properties P1–P4. They need a fee rule in the units of U6, an archive of transaction bodies, a shared account's list of keys, and a *birthday*, a height at or below the tip at which the seed first gave an export or an address, which the owner keeps (O1). The commitment to folded change depends on the fee and the anchor's epoch (K10), so there we also assume that nobody can alter either in a proof once it is *released*, or handed to strangers. Anyone may still move the proof to a newer anchor of the same epoch (S11), as merging requires.

In this section $n$ counts actions and $c$ counts entries, and $\mathsf{ep}(h)$ is the epoch of height $h$. A *zero* is an output of value zero. Each use of $\mathsf{PRF}$ has its own tag, and is cut or stretched to the length needed. ML-KEM's functions are named as in FIPS 203.

### Addresses and memos

**1. Keys.** The parameters are the KEM, the number $g=8$ of KEM keys, and the text length $l$. This is 16 bytes, or up to 512 if the user asks, and is the same in all entries of a memo. Our model pads a shorter text with zero bytes and leaves them off the screen, so a text is read up to trailing zeros. Readers keep every memo version and set of keys that a branch has ever used. An account has one export $(\mathsf{avk},\mathsf{vr})$, saved at once, or in a restore together with the others (rule 10). It gives an incoming key $\mathsf{ik}=\mathsf{PRF}(\mathsf{vr};0)$, an outgoing key $\mathsf{ok}=\mathsf{PRF}(\mathsf{vr};1)$, and for $`i<g`$

```math
(\mathsf{ek}_i,\mathsf{dk}_i)=\mathsf{KeyGen\_internal}(\mathsf{PRF}(\mathsf{ik};1,\mathsf{KEM},g,i)).
```

No key hashes $l$ or the memo version. The *shown range* holds the indices $(0,\mathsf{KEM},g,j)$, written $(0,j)$, of which only $j$ travels. The *change range* holds the indices $(1,x)$.

**2. Issue.** A new address takes 128 fresh bits $j$. Its KEM key has the number $i=D(j)\bmod g$, where $D$ is AES-256 decryption under $\mathsf{PRF}(\mathsf{ik};2,\mathsf{KEM},g)$. This $i$ is always computed, never supplied. The address is $`(j,\mathsf{pk}_{(0,j)},\mathsf{ek}_i)`$. Before the checksum of V5 it takes 848, 1,232 or 1,616 bytes with ML-KEM-512, -768 or -1024. Issuing reads, records and refuses nothing. Payers test lengths and run the KEM's key check.

**3. Randomness.** A plan draws 16 fresh bytes $z$, and every other random value is $\mathsf{PRF}(\mathsf{ok};z,\text{role})$. These are $\theta$, $k$, the change index $x$, the fillers of rule 5, the $\mathsf{rcm}$ of change, zeros and fee note, and two values for the $a$-th payee. The first, $\mu_a$, also hashes $a$ and the address. The second, $r$, also hashes the ciphertext $\mathsf{ct}$.

**4. Outputs.** A payee's note has $\mathsf{rcm}=\mathsf{PRF}(r;v,\text{text})$. There is one change note, with $v\ge 0$, at the *record's key* $`\mathsf{pk}_{(1,x)}`$, which also receives the fee note and the zeros. With more than one payee, up to three kept zeros are added until the $c$ of rule 6 reaches the number of payees. The plan sets $\mathsf{fee}=\mathsf{feemax}=w$ to what the fee rule asks for this shape at the current tip, and is refused if that exceeds the wallet's cap. With folded change there is no change output, there are up to four zeros, and the change is $w-\mathsf{feemax}$. A plan that would then have no action, such as the shielding of a coin to oneself, takes one zero.

**5. Entry.** Let $`(K,\mathsf{ct})=\mathsf{Encaps\_internal}(\mathsf{ek},\mu_a)`$ and $\mathsf{ke}=H(K,\mathsf{ct},z)$. An entry is $\mathsf{ct}$ followed by these $89+l$ bytes.

| Field | Bytes |
| --- | --- |
| The selector $\mathsf{PRF}(\mathsf{ke})$ | 2 |
| $j\oplus\mathsf{PRF}(\mathsf{ke})$ | 16 |
| $r\oplus\mathsf{PRF}(\mathsf{ke};\mathsf{pk})$ | 32 |
| The *box* $(v,\mathsf{pk},\text{text})\oplus\mathsf{PRF}(r)$ | $7+32+l$ |

The payee unmasks $j$, derives $\mathsf{pk}$ from it, and so reaches $r$ and the box. A scanning server that is handed only the $`\mathsf{dk}_i`$ cannot derive $\mathsf{pk}$, so it reads values and texts only for addresses that it holds. Spare entries are *fillers*, whose $\mathsf{ct}$ is made for a throwaway key.

**6. Memo.** A memo has exactly $33+c(\lvert\mathsf{ct}\rvert+89+l)$ bytes, unpadded, and device and reader split it at the same offsets. It holds the memo version (1 byte), $z$ (16), a *mark* $\mathsf{PRF}(\mathsf{ok};z)$ (3), and the record $(y,\mathsf{feemax})\oplus\mathsf{PRF}(\mathsf{ok};z)$ (13), where $y$ is the change, or $w$ if change is folded. Then come $c$ entries of equal length, in ascending order of $\mathsf{ct}$.

The count is $c=\max(1,n-5)$, or $\max(1,n-4)$ if the transaction spends a coin, so $l$ follows from the memo's length. Readers apply the caps of M1 and no others. On a wrong count they skip only the entries, and on a wrong memo version they skip rules 7 and 8.

### The device's tests

The device meets the entries in the memo's order and the outputs in the order of their $\mathsf{rk}$, and must match them in one pass. So it hashes the entries that it has rebuilt into a Merkle tree and keeps only the root. Each paid output then brings a path to its entry. In [our model](../../code/systems/prime-device-spec/sizes.out) a request with 1,468 payees under ML-KEM-768 takes 2.7 MB, and the device holds about 9 kB while it reads it.

**M0 (scope).** The account approves the whole bundle, so the [annex](#annexes) Joint is refused. Each member of a shared account runs M1–M5 on the $\mathsf{vr}$ that its own device computed.

**M1 (head).** The memo version is the one that the firmware lists for the branch, and each address uses that version's KEM. The length and $c$ are those of rule 6, with $16\le l\le 512$ and $c\le 1{,}468$. The number of actions and the presence of coins are tested again against the transaction. The device tests the mark, opens the record, tests that both its numbers are at most $\mathsf{MAX}$, and derives $x$.

**M2 (fee note and dates).** The fee note's key $`\mathsf{pk}_{(1,x)}`$, its $\mathsf{rcm}$ and the $k$ of $\mathsf{fcw}$ come from $z$, and $\mathsf{feemax}$ from the record. Unfolded, $w=\mathsf{feemax}$. Folded, $w=y\ge\mathsf{feemax}$, and the difference is kept. Every coin spent is listed, and $\mathsf{fcw}$ hashes their ids in the transaction's order. The expiry is positive, and fixes

```math
\mathsf{emax}=\min\big(\mathsf{ep}(\max(0,\ \text{expiry}-40-\mathsf{HOLD}))+1,\ \mathsf{ELAST}-1\big),
```

with the memo version's $\mathsf{HOLD}$, so that at 10 the offset is 50 blocks. The $+1$ is the $j$ of G2, and becomes $+0$ with folded change.

**M3 (entries).** The $c$ entries stream into the memo's hash in the memo's order, split by the device at their exact length. It does not test that they are sorted. For a payee the host gives $a$, the address, $v$ and the text. The device tests lengths, checksum and KEM key, rebuilds the entry, and hashes what it built. The entry's leaf is $H(\mathsf{pk},v,\mathsf{rcm},\mathsf{fp},\text{text})$. A filler is hashed unread, and its leaf is 0. The tree has its own tags, and $c$ fixes its depth.

**M4 (outputs).** Outputs arrive in the order of their $\mathsf{rk}$. Zeros at the record's key pass freely and are counted. With unfolded change, the note of value $y$ at that key, with its $\mathsf{rcm}$ from $z$, passes at most once. Any other kept note of value is refused. All other outputs, zeros included, are paid lines.

**M5 (match and show).** Each paid output comes with a fingerprint, a text, a position and a path. Its recomputed leaf must be nonzero and lead to the root of M3, and the device then shows its value, fingerprint and text. An entry with no output is never shown. Barring a collision, the leaf of every paid note is therefore one that M3 built from an entry of the signed memo.

**M6 (issue).** Issuing an address needs no device. A device shows its fingerprint on request (V5).

### The scan

The scan must try every entry under all eight keys, and the selector spares it most of the work of [decapsulating under each](../delivery/trial-decapsulation.md).

**7. Incoming notes.** For each entry and each key $i$ of the memo version's set, decrypt and derive $K$ without ML-KEM's re-encryption check, and test the selector. If it passes, decapsulate in full and refuse the implicit-rejection key. Test that $D(j)\bmod g=i$, that the box holds $`\mathsf{pk}_{(0,j)}`$, and that the note's commitment is among the transaction's *tachygrams*, the words that it publishes for its notes. Do not test the entries' order, merge equal entries or stop at a bad one.

**8. Own notes.** Test the mark. Then test the commitment to the fee change, at the mined fee and the anchor's epoch; a miss ends only this rule, and a fee above $w$ is a miss. Then test the change note's commitment, if change is unfolded; a miss there ends nothing. The transaction counts as *approved* if $\mathsf{fcw}$ reopens with the account's $\mathsf{avk}$, all ids in the transaction's order, and the $\mathsf{emax}$ of M2. Read the record's numbers at 7 and 6 bytes, with no range test. If the transaction is approved or spends an own note, read its history from the boxes.

**Proposition 1 (checked notes are found).** Let a device approve a transaction with a bundle in the checked profile, and let a transaction with that txid be mined. Take a derivation of its stamp as given, and assume that the calls of the validator, the derivation and its expansion, the device, the reader and whoever fingerprints an address hold no collision and no zero output. Let the reader have the transaction without its proof, $\mathsf{tx}$ and the anchor's epoch.

- (a) Rule 8, run on the account's export, finds the fee change and any other kept note of nonzero value, and counts the transaction as approved.
- (b) Let a line show the fingerprint of an address that rule 2 issued for some account, under the KEM and the $g$ of the memo's version. If ML-KEM decapsulates the line's entry correctly, then rule 7, run on that account's export, finds a note at that address with the value and text shown. Distinct lines are distinct notes.

*Proof.* The txid fixes the memo, the expiry, the input ids, each $\mathsf{rk}$ and $\mathsf{fcw}$ (K5). The device has opened all these words (V6, M0). By the lemma on fused steps (Section 5 of the ledger rules), the stamp has a derivation by basic steps, which must open them in the same way. So the mined bundle publishes $`H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\mathsf{tx})`$ for each output that the device opened (K7, K9, S14), and the $`\mathsf{cm}_{\mathsf{chg}}`$ of K10 for its fee note (S16, S17). By M1 the memo version, the length and $c$ are those that a reader expects of this transaction, so by rule 6 the reader skips nothing and splits the memo where the device did.

(a) Device and reader derive $\mathsf{ok}$ from the same $\mathsf{vr}$. So the mark passes, as it did in M1, and both read the same $y$, $\mathsf{feemax}$ and $x$. By M2 the fee note has the key and $\mathsf{rcm}$ that $z$ gives, and $w$ is $\mathsf{feemax}$ or $y$, as the memo version says. The ledger enforces $\mathsf{fee}\le w$, so the reader recomputes $`\mathsf{cm}_{\mathsf{chg}}`$. By V9 and M4, any other kept note of value is the note of value $y$ at the record's key, with its $\mathsf{rcm}$ from $z$, and this is the change note that rule 8 tests. Last, the reader has every field of $\mathsf{fcw}$: M2 takes $k$ from $z$, lists all the ids in the transaction's order, and computes $\mathsf{emax}$ from the expiry and the memo version's $\mathsf{HOLD}$.

(b) By M5 the output's leaf is nonzero and leads to the root of M3. So M3 built that leaf, from an entry that it hashed into the memo, for an address with the fingerprint shown and for the output's $\mathsf{pk}$, $v$, $\mathsf{rcm}$ and text. The fingerprint fixes the address $`(j,\mathsf{pk}_{(0,j)},\mathsf{ek}_i)`$, and $i=D(j)\bmod g$ by rule 2, with the $g$ and the keys that the reader uses for this memo version. Under $`\mathsf{dk}_i`$, correct decapsulation gives the sender's $K$, with or without the re-encryption check. The reader then has $\mathsf{ke}$, the selector passes, and it unmasks $j$, $r$ and the box in turn. The value fits in the box's 7 bytes, since $v\le\mathsf{MAX}$. So it computes the output's $\mathsf{rcm}$ by rule 4, and finds the commitment among the tachygrams. Two lines are two outputs, and C4 refuses a repeated commitment. ∎

An address shows its KEM but not its $g$, so the device cannot test that it has the $g$ of the memo's version. If a branch changed $g$ and kept the KEM, a payment to an older address would pass M1, and a scan under the new keys would miss it. The proposition speaks of finding, and rule 9 does not credit all that is found.

A host that holds $\mathsf{ok}$ can try many $z$, $a$ and addresses in search of an entry that fails to decapsulate. Take the PRF that gives $\mu_a$ as a random function that the host can query, and let $\delta$ be [ML-KEM's failure rate](../../conventions.md#decryption-failures). Let the host aim at any of $n_{\mathsf{k}}$ honestly drawn KEM keys, even knowing their secrets. The values $\mu_a$ that fail under one of these keys are fixed before the search, and on average they are a fraction of at most $n_{\mathsf{k}}\delta$. So Lemma K2 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) bounds the success of $T$ queries, the devices' included, by $(T+1)n_{\mathsf{k}}\delta$, or $(2T+1)^2n_{\mathsf{k}}\delta$ for quantum queries.

For the eight keys of one account this [gives](../../code/systems/prime-device-spec/figures.py) 134.8, 160.8 or 170.8 classical bits with ML-KEM-512, -768 or -1024, and 66.4, 79.4 or 84.4 quantum bits. For $2^{30}$ accounts it gives 30 classical and 15 quantum bits less. A founder who sees the members' parts before choosing its own can try many viewing roots. Against classical queries each adds eight keys to $n_{\mathsf{k}}$, and we give no quantum bound for that search.

### The scanning wallet

**9. Credit.** Credit each commitment once, when it lies under the anchor of rule 12. An output found by the scan is credited if it exceeds 5,000 base units. Smaller positive outputs, and fee change of any positive size, are credited if and only if this account approved the transaction, or another account of the seed did and both are single. Folded fee change is also credited if $w-\mathsf{feemax}>5{,}000$. Other small outputs are saved uncredited. A note has a *nullifier* for each epoch, and is spent if that is among the epoch's tachygrams. This test runs first on every transaction.

**10. Sync.** Read all transactions from the last tip if its hash still stands, failing that from 99 blocks below it, and failing that afresh. First drop whatever the file drew from the blocks that are read again. A restore drops the file, exports each account once, saves all the exports in one write, and scans from 100 blocks below the birthday. (Saved one by one, they could leave a file short of an account, whose notes would then be missed.) Below that height, back to the start of its epoch, it reads only the tachygrams and their grouping by proof. An account that may have been used before joins a file only by a restore. Test the links and the work of the headers. Check a block's tachygrams against the anchor in the header $\mathsf{HOLD}$ blocks later, and recompute its txids and auth digests to check them against the roots in its own header (X3). Without the auth digests a server could alter a fee, and make rule 8 miss. A failed check or an unknown branch ends the sync, for all wallets alike, and new software reads again from that branch's first block. No read, log or delay follows a hit, and nothing is sent unasked.

**11. Evidence.** The wallet makes its own evidence that its notes exist and are unspent. It keeps an epoch's tachygrams until the epoch's end is final, and sorts them into a Merkle tree, the *epoch tree* (A7). For each credited note it keeps the leaves, with their paths, that show its commitment present and its nullifiers absent (A9), until the note's spend is final.

**12. Pay.** Take the anchor after block $\text{tip}-\mathsf{HOLD}$, in epoch $u$. Set the expiry to $\text{tip}+40$ and $\mathsf{emax}$ to $u+1$ (folded, $u$), capped as in G2. A request uses one account. If it specifies notes, spend exactly those, first saving that list and $\mathsf{tx}$. Otherwise pick unlocked notes above 5,000 base units, at most 50, until value and fee are met: largest first, then oldest, then by position. Spend a coin only if it is specified, and refuse forever a request for one that can no longer be spent. Get one approval, prove, save the plan and the proved *version*, and send. Never save the proof of approval, Auths. The inputs are locked until the expiry.

**13. Retry.** If the payment is mined, stop. Until the expiry, send the same version. After it, make a new plan for a new approval, on notes picked by rule 12 or on exactly those specified. Refuse if a specified note is spent or locked, or if the fee is short. Specified notes that are not credited give way to picked ones.

**14. Other plans.** A plan with no own note or listed coin is signed under fresh throwaway keys (G3). It may build no note of 1 to 5,000 base units, not even for its remainder. Rule 8 finds that remainder, and the plan leaves no history.

The members of a shared account rebuild a plan from $z$ and compare $M$. The member who took the request saves it before any plan or signature leaves, keeps it until the expiry, and alone retries. The others approve only if the expiry is at most their own tip plus 40, and lock the inputs until then.

**Parameters.** For the wallet game in Appendix D of [the page on wallets](../wallets/prime-wallets.md), ours (with unfolded change) declares a credit depth $d=10$, an approval life $X=40$, no waits, a lag $Y=0$ (40 if shared), at most $N=50$ inputs, and $G=20$ unpaid addresses per account. Its cap is the fee for 50 notes, one payee, change and 512 bytes of text, which [comes to](../../code/systems/prime-design/figures.py) 62 units with ML-KEM-768, or 68 with a coin besides. It refuses other anchors, fees and dates. It declares two leaks: addresses share KEM keys, and the ranges that it reads link its sessions and show its birthday.

### Limits of the memo standard

- **Small outputs.** Own outputs of at most 5,000 base units go uncredited between a shared and a single account, and after a restore with fewer accounts. With opaque memos this also happens in plans that mix own notes with an unlisted coin, and in plans that a malicious member dates against the rule, which lose the fee change too. Under the cap of 62 units, one note can pay 59 such outputs, so an approval can leave 295,000 base units uncredited. Checked devices refuse the mixed plans, though rule 12 can build them.
- **Dust.** A lone note may be credited and yet be eaten by the least fee of a transaction, two units (U6), which is 20,000 base units at the price assumed in T6 of [the transparent rules](prime-transparent-spec.md). Uncredited dust grows the file for life. With folded change, someone who reads the file can plant credited dust.
- **Shape.** The padded $n$ can show the split between inputs and payees.
- **State.** A new approval from an old file or a false view of the chain can pay twice. Shared accounts lock their inputs for 40 blocks after an interruption, a refusal or silence.
- **A malicious host** can reuse $z$, spoil fillers, set a distant date, issue its own address as the owner's, park receipts under an account that is not scanned, and strand the plans of rule 14.

## The owner's duties

**Assumptions.** Devices are genuine, guarded and set to one network, with good randomness and current firmware that follows this page. No hardware fault reaches a reply, and no attacker can place faults, since [whether a placed fault has any effect](../signing/recursive-hash-signer.md#other-faults) can reveal the seed. The owner makes the seed on the device and keeps it secret. The seed and the copies of shared accounts are truly backed up.

The owner also has channels and sources of information *off hosts*: first-hand, honest, and touching no host. (Of a host's two sources in G6, one is honest.) All of this is authentic even against a quantum computer. What the owner *means*, including values, texts and references, is known off hosts. Six duties follow, and then two limits: R, on retrying a payment another way, and U, on usability.

**O1 (backups).** Keep the seed and the birthday, read from a source before the seed's first export or address, and keep each shared account's copy, with its short name on paper. Otherwise everything can be lost or held to ransom.

**O2 (modes).** Enter the account and modes as meant, never as a host asks. Read the request, the branch (against a source), and a shared account's short name. Otherwise the account can be exposed to view, and receipts or funds on a superseded branch can be lost.

**O3 (addresses).** An address is its fingerprint. Read it on the payee's device, carry it off hosts, and match it in full. For a shared account, members read their own devices, and an outsider reads those of $t$ members, with $t$ as meant. If no text is shown, the address must have been issued for that debt or payer. Otherwise the payment, or the credit for it, can be lost.

**O4 (reading).** Match the lines one to one with what is meant, taking each line's kind, fingerprint, value and text together. Check the sums. A marked line is change. The fee number and the last height (against a source) must be at most as meant. Read each approval afresh and on its own. Otherwise whatever was shown can be lost, and the wait of limit R can be long.

**O5 (retries).** A debt keeps one short name, shown at its first approval. Write it down off hosts before consenting; for a shared account, all members agree on it there. Approve again only where that name shows. Every consent counts, whatever the host reports. Otherwise the debt can be paid twice.

**O6 (founding).** Before anyone writes down a shared account's short name, all members load their saved copies, and confirm off hosts that they read one $\mathsf{avk}$, with $t$ and $n$ as meant, and $n$ distinct seats. A member who is meant to hold several seats has a seed for each, and reads each seat on its own device. Addresses come afterwards. Otherwise the account can be lost.

**Limit R (retrying another way).** Paying under another name, after losing the name, or by other means can pay the debt twice, at any time, unless every approval for it, by any member, is *dead*, meaning that it has not paid the debt and no longer can. An approval is dead if it is still unmined $\mathsf{DEEP}$ blocks past its last height, or if another transaction's spend of one of its inputs is final. Then O5 starts again. With an expiry 40 blocks ahead, the wait is 140 blocks. With opaque memos, even an honest last height can be 10.7 days away (G2 with $j=1$).

No device can tell that an approval is dead. We assume that the owner can, by copying $\mathsf{tx}$, the last height and the name from each honest screen, and asking a source that has all txids. Asking links the owner to those transactions. A host may also name an input that only it knows, such as a note that is worth zero, orphaned or not yet made, and then only the wait is left.

A line of one transaction pays one debt, however many approvals of that transaction show it. Once the transaction is final, its approvals are dead for the debts to which none of its lines is allotted, and for no others. Each side of a chain split counts separately. One silent member of a shared account stalls O5 and R, even for a payment that empties the account.

**Limit U (usability).** The six duties are heavy, and we do not know whether owners can keep them. They take 64 hex digits per line, a list of the fingerprints issued, new firmware for each branch, and a trusted node for heights, branch, receipts and limit R. A party without a device cannot keep O3, and with no fixed fee rule (U6) nobody can say what $F$ is meant to be. Our own scanning wallet departs from O3, O5, R, G2 and G5–G7, and finds no coins.

## The host's duties

These rules are for honest hosts. G2 and G5–G7 add clauses to the privacy game.

**G1 (freshness).** Draw fresh $\theta$, $k$ and $\mathsf{rcm}$ for each plan, and a fresh $\mathsf{rcm}$ for the fee note of each $m$. A memo hashes no new commitment.

**G2 (shape).** Unless change is folded, set $w=\mathsf{feemax}$. Always make change, and credit fee change. Set $\mathsf{emax}=\min(u+j,\mathsf{ELAST}-1)$, where $u$ is the anchor's epoch at the time of the request. A wallet standard (V9, for checked memos) fixes $j$, the expiry and whether change is folded, for everyone alike.

**G3 (who approves).** Outputs and $\mathsf{fcw}$ are approved by an owner who spends. A plan that spends nothing held by a device is signed without one, under a throwaway account of fresh keys.

**G4 (refusals).** A refusal can itself leak. Where the device refuses on public data, refuse all such plans alike, whether or not a device signs them. Refuse no plan on a test that validators make against the chain or its tip, nor on C1a. While $\mathsf{HOLD}$ bars the usual anchor, prove at it and wait, using no other.

We would like every refusal to depend on public data only. Some do: a repeated id, or a checked bundle of more than 1,473 actions (1,472 with a coin). The tests of $\mathsf{vr}$ and the rebuilds of V9 never fail on an honest plan. Others read hidden state, and our counts of privacy clauses leave them out. V9 refuses a payee with no address, a second change note, a foreign fee note or coin, other dates and joint payments. Coins of several keys are refused while the annexes are off, and O5 refuses a second name.

**G5 (retries).** Keep the plan, its Auths and one set of signatures until the debt's payment is final. Name an input that has been found and credited. Retry by O5 and R, on complete lists of txids. No refusal ends a plan. Warn after a restore, and make a first release only on a fresh act of the owner. Keep the lists in the partial proofs Act and Bun (Section 4 of the ledger rules) canonical, and Auths in wire order or its reverse.

**G6 (credit).** Credit a note (with checked memos, one that the scan finds) or a coin (at an address of V5, or marked in its own transaction) once, when it is final on the chain held. Toward a debt, count each receipt net of the fee for spending it, which by U6 is 5 units for a coin and one for a note, and not at all if it is worth less. A reader of headers waits $\mathsf{HOLD}$ blocks more, and own change takes the depth that the wallet standard sets. Recompute $\mathsf{tx}$ from the whole transaction. Check it and the auth digest (X2) against headers from two sources, testing their work and branch. Undo credits on a fork, and stop at one deeper than $\mathsf{DEEP}$. Keep the txid code of earlier branches, and look for change at the anchor's epoch.

Tell debts apart by address and by the text that a note's $\mathsf{rcm}$ binds, and hold the payment if the two disagree. Never go by its inputs, or by someone's knowledge of $\mathsf{tx}$.

**G7 (checks and restores).** Check services' answers in full. A co-funder that signs in software counts $\mathsf{vBal}$, the fee cap and all outputs, on recomputed openings. A restore scans 8 accounts per suite and scheme, $2^{16}$ owner words, and the $j$ of V7's marked change, for which it needs the first input id of each transaction with a transparent output. It finds notes by the scan.

## Annexes

There are four optional extensions, all outside the Lean theorem on screens. Each is off unless the owner enters it on the device, for one request, and it then overrides the clauses of V3–V8 that it contradicts.

**Founding.** Every shared account starts here. The members take a fresh label; no device can test that it is fresh, and reuse exposes accounts to view. Each exports a key leaf and a part, with no account test yet, after a screen that shows the label, suite and scheme. The account must fit the circuits' caps. Then all load it, under O6.

**Joint.** With opaque memos only, several accounts may fund one bundle, so foreign words pass. The host may open some of them: an output in full, a spend, or $\mathsf{fcw}$ with $\mathsf{feemax}\le w$. Own and opened words must be distinct words of the bundle, and an account that lists a coin must still hold $\mathsf{fcw}$ (V6). Opened words are shown apart and enter no sum. In place of $F$ the device shows the number of unopened words, the sums spent and kept, and

```math
\text{rest}=\text{spent}-\text{kept}-\text{paid}-\mathsf{feemax}-\text{transparent outputs}.
```

Here "spent" counts own notes and listed coins, and the last two terms count only for the account that holds $\mathsf{fcw}$. For any other account, a transparent line is not a payment. The rest is given away, so under O4 the owner reads it, $\mathsf{feemax}$ and the number of unopened words. An unopened $\mathsf{fcw}$ needs Undated. Amounts are never netted or folded. The screen shows $M$, which members compare, and it promises nothing unless its approval is joined to the bundle.

**Undated.** The device passes $\mathsf{emax}=\mathsf{ELAST}$ and expiry 0, except under V9. The last height may then read "none", and the wait of limit R never ends.

**Keys.** This annex has suites of its own, in either profile, and lets shared accounts hold coins of several keys. A transaction on such coins has no bundle and one policy. Its time lock is shown, and names are shown in full. A coin is own if and only if it has the account's $t$, one key for each member at that member's seat, least height 0 and upgrade word 0, all hashed into $\mathsf{vr}$. The copy holds a digest of each key, and the account test also requires that of the device's own key for coins at its seat. Salts, indices, screens and exports are as in V3–V7, a restore scans $2^{16}$ owner words for each copy, and O5 binds all signers.

## The game

The rules aim at the following. Items 1–3 give the setting, 4–9 the goals and 10 the limits.

1. The attacker is host, prover, payer, payee, miner, server and founder. It holds $\mathsf{vr}$, the plans, and fewer than $t$ of the account's seats.
2. Hashes, proofs, signatures and the KEM are ideal. P1–P4 and the assumptions above hold, and forks are shallower than $\mathsf{DEEP}$.
3. The attacker sends any request, and owners keep O1–O6.
4. A mined transaction that moves a note or coin of the account has a true screen. The account loses at most the lines plus $F$, the miner takes at most $F$, and the height is at most the last height shown.
5. The lines are paid one to one. With checked memos, kept and paid notes are found, with the text shown.
6. Value sent to a matched fingerprint belongs to the account meant, on its network. It can be restored from seed and copy if it is a coin, or a note that the scan finds.
7. After a load, all members have one list of keys, one $t$ and one suite. Each honest device holds the seat that it showed, and the attacker signs at no honest seat.
8. Exports, updates, and other networks, schemes and suites yield no signature.
9. Of the transactions that show one name, at most one is mined on a chain. No change goes to a shown address, and honest hosts credit receipts there when final.
10. Limit R and the limits of opaque memos stand. A malicious host can fake receipts, reissue addresses, hold an approval until its last height, and see everything. Under Joint, $\mathsf{feemax}$ and the rest take the place of $F$ in the account's loss, a screen does not bound what the miner takes, and two co-funders may be shown the same line. Short names can clash, as below. One member can stall a debt, and more than $n-t$ can lock the account. Seeds must have 256 bits and no other use. Privacy lies outside the game, and so do hardware faults that repeat or that the attacker places.

A short name has 64 bits. A host's invented input shows a given name with probability $2^{-64}$ for each name drawn, and a screen that names all inputs draws many. The same holds for an invented copy and a shared account's short name. A host that also reads screens can look for two inputs with one name before the first approval, and offer one there and the other at the retry. After $s$ names it has such a pair with probability at most $s^22^{-65}$, which [is](../../code/systems/prime-device-spec/figures.py) $2^{-25}$ at $s=2^{20}$.

## What Lean checks

[The Lean model](../../lean/systems/prime-lean-checks/README.md) has screens only for the default device, with checked memos and no annex. Its tests `press` and `load`, and for the checked profile `page` and `check`, apply alongside V1–V9 when no annex is on. They settle what those rules leave open, except where the model is simplified.

Assume extraction, that coin ids are used once, and that every approval is one that the model accepts. Take coins' amounts as the transaction states them. Then `PrimeDesign.screens` proves that each screen's lines, fee number, last height and txid are true of what is mined on it, that one name is mined at most once on a chain, and that a simplified reader finds the notes of value if decapsulation is correct. At the design's settings the exceptions are a hash collision, a hash output of zero and a forged signature. The proof concerns classical attackers, and Lean's kernel runs two payments that meet its hypotheses at the design's parameters, with a toy hash and KEM, and tests of signatures and proofs that accept everything. [The page on the Lean checks](prime-lean-checks.md) has the details.

About half of this page's rules lie outside the model, among them the duties of owner and host, the rules on firmware and signing, and the seat shown at a load. So do the real memo and reader, the bounds, dates and ids of M1 and M2, and the shortening of names to 64 bits. Many of these parts are tested instead, though the duties only in part, and on a chain without proof of work. [Our model](../../code/systems/prime-device-spec/README.md) follows V1–V9, the memo standard and the annexes on real hashes, ML-KEM and signatures. It tries [128 lies](../../code/systems/prime-device-spec/lies.out) against 98 named tests, and shows what follows once the test that refuses a lie is deleted.

## Attacks that shaped the rules

Each of these attacks succeeds if the rules are weakened a little. The first two are thefts. When the rules are weakened, [our model device](../../code/systems/prime-device-spec/) carries both through to a mined theft, and under ours both fail. The forgery against two fixed builds is run on a smaller signer.

### A founder takes two seats

Let a load show $\mathsf{avk}$, $t$ and $n$, but not the device's seat. Alice means to hold two seats of a 2-of-3 account, and loads it twice on one device, or on two devices restored from one seed. By V2, one seed gives one key for a given label. A dishonest founder puts that key at one seat and fills the other two. Both of Alice's loads pass the account test, at the same seat, and both screens are as she expects. The founder can spend alone. So V4 shows the seat, and O6 has the members compare seats.

**Proposition 2 (seats).** Let loads on honest devices show one $\mathsf{avk}$ and $h$ distinct seats, and let their calls hold no collision and no zero output. Then they have loaded the same copy, on one network and suite. The account has exactly $n$ nonempty seats, and at least $h$ of them hold keys that V2 derives from the seeds of these devices.

*Proof.* By K1, $\mathsf{avk}$ fixes $t$ and the root $\mathsf{kr}$, which fixes all 16 leaves. Each device computed $\mathsf{kr}$ from the $n$ key leaves of its copy, whose hashes are nonzero, and from zeros at the other seats (V3). So the devices agree on $n$ and on the key leaves. The word $\mathsf{avk}$ also fixes $\mathsf{hv}$ and hence $\mathsf{vr}$, which hashes the network, suite, label, scheme and parts. Each device shows a seat at which it found the key leaf that it derived itself. ∎

Under O6, $h$ is the number of seats meant for honest members, since each reads its own devices. The attacker is left with at most the $n-h$ seats that were meant for dishonest ones, whatever these report. It may put any key there, including a [mirror](../signing/recursive-hash-signer.md#mirror-keys) of an honest member's key, to which that member's signatures convert. Such a seat is still one of the $n-h$.

### Two builds of the signer disagree

The hash signer keeps no state, so whenever it signs, it recomputes the one-time signatures inside its tree. That is safe only because they come out the same each time. Each one-time key signs a digest that the signer finds by a search, and many digests would verify. If two builds search differently under one seed, then a one-time key signs two digests, and the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) applies. That attack builds on the analysis by [Groot Bruinderink and Hülsing](https://eprint.iacr.org/2016/1042) of one-time signatures under two messages. For someone who sees the signatures, as a host does, [we compute](../signing/recursive-hash-signer.md#a-one-time-key-that-signs-twice) that a forgery under a typical key takes about $2^{57.6}$ hash calls once both builds have signed one common message. That falls to $2^{51.3}$ after 128 common messages and, for a forger who accepts any weakened key, to about $2^{42}$ after $2^{64}$. [A count on real signatures](../../code/systems/prime-device-spec/thefts.out) gives $2^{57.7}$ for the first figure. Single accounts are exposed as well as shared ones.

A device takes new firmware at every branch, so its builds are many. A general rule that signing randomness be hedged would invite an implementer to randomize the search, and that is worse. A single build then opens a new digest under one of the 32 keys of the top tree at every approval. [On real signatures](../../code/systems/prime-device-spec/thefts.out) a forgery takes about $2^{35}$ calls after 32 approvals, and $2^{16}$ after 256. V1 and V2 therefore make the signer a fixed function of its seed and message, and give any other signer other keys. SLH-DSA needs no such rule, since FIPS 205 fixes its one-time signatures and its randomness enters only the message digest. A hardware fault can also make a one-time key sign twice, and we assume that none reaches a reply.

These rules let the signer's bounds on forgery apply. They are stated for independent seeds, but V2 derives all of a device's keys from one seed.

**Proposition 3 (derived keys).** Let $N_0$ devices have independent uniform 256-bit seeds, which serve only as the secret word of $H$ in V2, V4 and V6. Let the attacker make any requests, see all exports and signatures and every screen after setup, open up to $N_1$ keys of the hash signer on each device, and corrupt devices, which gives it their seeds. Let each key sign at most $Q$ messages, exactly as specified. Then the probability of a forgery under one of these keys, on an uncorrupted device, is bounded as in Theorem A′ of [the signer's page](../signing/recursive-hash-signer.md), with $N=N_0N_1$ and one more PRF term for each key, for $H$ keyed by the seed.

*Proof.* Fix a device, and a key by its place in the order in which keys are opened there. A forgery under that key counts only if the device is never corrupted, so the game may stop if it is. Replace $H$ under the device's seed by a uniform function, at the cost of one PRF term. The reduction runs the other devices on seeds of its own, and takes from its oracle everything that this device derives: signing seeds, upgrade words, parts, viewing roots, the keys of $N$ and of V6's sums, and hedged randomness. The tags and encodings make these inputs distinct, so the key's signing seed is now uniform and independent of the rest. It enters only the signer, since no export holds it (V3). The proof of Theorem A′ goes on from there, for this key. ∎

The figures in parentheses in Section 3 of that page, for one key or $2^{30}$ keys and $Q=2^{64}$, charge three more PRF terms. So they hold here too, if $H$ under the seed has the strength that each row supposes. The last row also limits the inputs under a seed to $2^{69}$, and these include one for each hedged signature. The figures are classical, and the reductions' time includes the honest work of all devices, so the first row for $2^{30}$ keys is vacuous past [about $2^{76.5}$](../../code/systems/prime-device-spec/figures.py) signatures in all.

The same hop makes the secrets of the keys for coins uniform, which leaves the security of SLH-DSA over many keys. The limit $Q$ counts a key's messages over all branches, and over all accounts that share its label. A rule for changing schemes that opened an upgrade word would have to use the seed itself, and lies outside the proposition.

For quantum queries at full load we turn to Theorem B′ of that page. Let $H$, under the tags that take the seed, be a random function too, independent of the signer's two, and count its queries with theirs. Let the attacker run a device itself once it is corrupted. Let $N$ bound both the devices and the keys opened, number the keys in the order of opening, and fix a limit $Q_u$ for each number. Then Theorem B′ holds with a third term $\varepsilon_0=N2^{-256}$ beside $\varepsilon_1$ and $\varepsilon_2$ in both sums, and with $\varphi$ raised by $N^22^{-257}$.

The argument is that of Lemma 7′(b) there, with one step of derivation. Hide the points of $H$ at each device's seed until the device is corrupted. Nothing else reads the seed, so a point is hidden with probability at most $\varepsilon_0$, and the raised $\varphi$ covers ties among devices' seeds. Key number $u$ then takes the $u$-th of $N$ signing seeds drawn in advance, and all other derived values are independent of them. At $N=2^{30}$ and $Q=2^{64}$ the figures [stay](../../code/signing/recursive-hash-signer/figures.out) 151.98 classical and 74.99 quantum bits, counted as on that page. Figures above 128 bits describe the model only.

### Four lesser attacks

- **Credit in dust (G6).** Let a host count each receipt at face value. A payer can then settle a debt of $10^8$ base units with 2,000 coins of 50,000 each. They take 80 kB, for which the fee count of U6 charges nothing. Spending them [takes](../../code/systems/prime-design/figures.py) 34.4 MB, or 19 blocks, and at the price assumed in T6 of [the transparent rules](prime-transparent-spec.md) the fee is their whole value. A payer who mines can bypass any minimum that relays set, and collect fees too. Notes worth one fee unit each serve in the same way, since each adds an action to the spend. So G6 counts every receipt net of the fee for spending it.
- **Two vendors, two derivations (V1).** Let a suite leave open its tags, encodings or the widths of fields. Two builds can then both follow it and derive different keys from one seed. Each branch needs new firmware, so once a vendor stops, a backed-up seed may find nothing on another vendor's device. So V1 has a suite fixed to the byte before it is used, and any vendor can then implement it.
- **Twin debts (R).** Let R say only that a line pays one debt, however many approvals show it. If an owner pays two identical debts by two transactions, both show the same line. By the letter of that rule one approval is dead although it was mined, and its debt is paid again. So R speaks of a line of one transaction.
- **A reader that drifts from the device (V9, G6).** The device checks a memo so that one particular reader finds the notes. A host that reads in another way may miss them. And if a branch raised $\mathsf{HOLD}$ under an old memo version, device, wallet and reader could take different values for it. Near the end of an epoch they would then compute different $\mathsf{emax}$, so that the device refuses an honest plan, or rule 8 fails to reopen $\mathsf{fcw}$ and the account's small notes go uncredited. So V9 fixes the scan and $\mathsf{HOLD}$ with the memo version, and V1 changes the version when $\mathsf{HOLD}$ rises.

## Where it stops

The rules set out here stop short of the bytes: a suite must still pick the tags, the encodings and the widths of some fields. A seed can be restored only on firmware that implements its suite. Agreement among all builds of the signer is a rule that falls to firmware authors, and neither a device nor a validator can test it. The cap of $2^{64}$ signatures per key is not enforced.

Marked change is hard to find. Its owner word depends on the id of the transaction's first input, so finding it again takes the transaction's body, which pruned nodes drop, and a scan that the scanning wallet does not make. The host's duties bind only honest hosts, and the screen for checked memos does not show the value kept. The limits R and U stand, as do those of the memo standard. No proof shows that the rules as written meet all the goals of the game.
