# eKEX, byte by byte

This document fixes every byte of a session. Part II of the [paper](../../ekex-from-code-equivalence.pdf) defines the protocol mathematically, and is best read first.

The parties are an initiator I and a responder R, on an authenticated channel. Indices start at 0. Numbers are little-endian, and u8, u16, u32 and u64 are unsigned numbers of that many bits. Bit j of a byte string is bit j mod 8 of byte floor(j/8). The sign | is concatenation, ⟨x,y⟩ is the inner product, and H(d, s) is SHAKE256(u8 d | s).

## 1 Parameters

A parameter file has the following lines. Those of eKEX are in [params/eKEX-321.txt](params/eKEX-321.txt).

| Line | Meaning | For eKEX | In the paper |
|-|-|-|-|
| `prime p` | the field | 37 | p |
| `cell n A B` | one line for each round t = M-1, ..., 0 | M = 121 lines | n, A, B |
| `lock n1 n2 J theta` | the final phase: entries ±1 and ±2 of the noise, samples, threshold | 1186 12 117696 1082502 | ℓ₁, ℓ₂, ν, θ |
| `batch U K0 K1 fl T` | U runs in a batch, of which K0 to K1 must be kept; fl errors are corrected; at most T batches | 608 269 379 4 8 | W, K₀, K₁ |
| `pack z0 c1 kt` | the largest imbalance of Alice's bits, the slack in the degree bound, and the degree bound of the first round | 8 22 43 | Δ_w, c̄, D_f |

F is the field of p elements, written 0..p-1, and a *symbol* is an element of F. Let io be the least symbol with io² = -1, and put h = (p+1)/2, w = 24, V = U/2 and k0 = V/2+z0+c1. Let gamma be the bit length of p⁸-1, which is 42 for p = 37.

The code of round t has length N = n+4 and dimension k = (N+A-B)/2. For the step from a round (n,A,B) to the next round (n',A',B') put

    s = max(0, n-n')     u = max(0, n'-n)     y = B-B'     c = A'-A
    q = (y+s-u-c)/2      y1 = min(u+c, y)     s1 = u+c-y1  m = y1+(y-y1)/2.

The paper writes d, e and g for s, y and q. A file must satisfy these conditions:

- p is a prime, p = 1 mod 4 and p ≤ 61, 2 ≤ M < 1000 and 1 ≤ J < 2²⁴. The number n1 is even, and n1+n2 is at most the n of the last round.
- In every round n is odd, n ≤ 16000, AB = 0, A+B is odd and at least 10, (N-A-B)/2 > w and N(p-1)² < 2²⁴. The first round has A = 0 and the last has B = 0.
- In every step y, c, q ≥ 0, q = 0 if A > 0, c = 0 if B' > 0, 4+s ≤ k-w and 4+u ≤ k'-w.
- U is a multiple of 4, 1 ≤ K0 ≤ K1 ≤ U ≤ 760, fl ≤ 4, 1 ≤ T ≤ 255, V < p², k0 ≤ V and 1 ≤ kt ≤ V.

The digest pd is the first 32 bytes of H(1, list). The list has a u32 for each of p, M, then n, A, B of each round in the order of the file, then n1, n2, J, theta, U, K0, K1, fl, T, 1, U, 4, z0, c1, kt. For eKEX it is

    10d954d4c4e0a78cc6c32305f80d4110fb91ac3b5867e789d55f58a951da5db9.

Put lambda(1) = h, and for i ≥ 2 let lambda(i) be -h times the sum of lambda(j) lambda(i-1-j) over j = 1..i-2. For a sequence x, La(x,t) is the sum of lambda(i) x[t-i] over the odd i ≤ t.

## 2 Coins

Each party has 64 bytes of entropy E. A program may condense its sources as E = the first 64 bytes of H(10, at most 128 bytes). The role is u8 0 for I and u8 1 for R.

    nonce = first 32 bytes of H(2, role | E | pd)
    hello = the bytes 65 4b 58 21 | pd | nonce
    seed  = first 64 bytes of H(3, role | E | nonce of I | nonce of R)

A party reads its coins from *streams*, named by a use, a round and a run. Block i of a stream is the first 136 bytes of H(4, u8 use | u16 round | u32 run | seed | u64 i), read as 17 words of 8 bytes. The stream is, for g = 0, 1, ..., for j = 0..16, for l = 0..7, word j of block 8g+l. It is read from front to back without gaps, and no stream is opened twice.

| Use | Stream | Round | Run, if not the run itself |
|-|-|-|-|
| 1 | setup | 0 | |
| 2 | Alice's uniform first syndrome; Bob's four symbols in the final phase | 0 | |
| 3 | sign vector | t; 0 for Bob | |
| 4 | Bob's frame | that of the commitment he received | |
| 5 | Bob's mask | that of the commitment he received | |
| 6 | Alice's mask | that of the commitment she sends | |
| 7 | samples | 0 | |
| 8 | salt | 0 | the number of the batch |
| 9 | Alice's bits | 0 | the number of the batch |
| 10 | header | t | |
| 11 | body | t | for rank i, the run with index i (section 4) |
| 12 | free for a program's elimination; only a failure may depend on it | | |

The samplers are exact unless they fail. Failure codes are in section 3.

- **Symbol.** Read a byte x. If x < p floor(256/p), the symbol is x mod p; otherwise read again. After 64 rejections in a row, fail (3).
- **Signs(n).** Read ceil(n/8) bytes. Sign j is -1 if bit j is 1, and +1 otherwise.
- **Mask(n).** Read n u64; key j is number j shifted right by 16. If two keys are equal, read n more; after eight such trials, fail (3). Let sigma(j) be the index of the j-th smallest key. Then read Signs(n). The mask multiplies coordinate j by sign j and moves it to position sigma(j).
- **Frame(e).** A draw, described where it is used, gives e+16 vectors v(0), v(1), .... For i = 0..e-1, take the first v(j) not yet taken whose norm ⟨v(j),v(j)⟩ is a non-zero square. Put b(i) = g v(j), with the least g for which g² ⟨v(j),v(j)⟩ = -1, and replace each v(l) not yet taken by v(l) + ⟨v(l),b(i)⟩ b(i). If no v(j) fits, forget everything and draw again from the same stream; after 16 such trials, fail (3).
- **Noise(n, l)** gives l vectors e(0), ..., e(l-1) of length n. Put a1(j) = n1 and a2(j) = n2. For i = 0..n-1, with d = 2(n-i), read l u16 x(0), ..., x(l-1). Then for each j in order:
  1. While (x(j) d mod 65536) < (65536 mod d), replace x(j) by the next u16. If 64 replacements are all rejected, fail (3).
  2. Put v = floor(x(j) d / 65536). The sign is -1 if v is odd, and +1 otherwise.
  3. If floor(v/2) < a2(j), entry i of e(j) is twice the sign, and a2(j) falls by 1. Otherwise, if floor(v/2) < a2(j)+a1(j), it is the sign, and a1(j) falls by 1. Otherwise it is 0.

## 3 Encodings

**Row.** A list x of l symbols is padded with zeros to a multiple of 8. Group i is the sum of x[8i+j] p^j over j < 8, and takes the gamma bits from bit gamma·i on. Zero bits fill the last byte. A group of p⁸ or more, or non-zero padding, is malformed.

**Record.** A record is a status byte 0 followed by its content. A party that fails sends a failure code in place of its next record, stops and outputs no key. The party that reads this code also stops without a key. The codes are 1 (the first 36 bytes of hello differ), 2 (malformed record), 3 (sampler), 4 (a code has no chart, or an elimination fails), 5 (entropy) and 6 (confirmation).

**Chart.** Let D be a self-orthogonal code of length N and dimension d, and put g = d-w and R = N-2g. For a vector x and i < g, with j = R+2i, put

    P(i) = x[j] + io x[j+1],   Q(i) = h (x[j] - io x[j+1]),
    so that   x[j] = Q(i) + h P(i),   x[j+1] = io (Q(i) - h P(i)).

Write each codeword as (P(0..g-1), x[0..R-1], Q(0..g-1)) and take the reduced echelon basis, rows 0..d-1. Every P(i) must be a pivot, and the other w pivots, the *header pivots*, must be among x[0..2w-1]; otherwise the sender fails (4). The other R-w coordinates below R are *free*. For i < g, let Y(i) be x[0..R-1] of row i, and let Z(i,j) be Q(j) of row i. For a < w, let u(a) be x[0..R-1] of row g+a.

- The **header** is 6 bytes whose bit j says that coordinate j is a header pivot, and then for a = 0..w-1 Row(u(a) at the free coordinates, in order). A number of pivots other than w, or a non-zero entry to the left of a row's pivot, is malformed.
- The **body** is the list, for i = 0..g-1, of Y(i) at the free coordinates and then Z(i,j) for j = 0..i-1. It has L = g(R-w) + g(g-1)/2 symbols.
- **Decoding.** Y(i) is 0 at the header pivots, Z(i,i) = -h ⟨Y(i),Y(i)⟩, and Z(i,j) = -⟨Y(i),Y(j)⟩ - Z(j,i) for j > i. The *lift* of a vector v of length R is the x with first entries v, P(j) = 0 and Q(j) = -⟨Y(j),v⟩. Row g+a is the lift of u(a). With a self-orthogonal header every body gives a self-orthogonal code. A receiver does not check that the header is self-orthogonal.

**Syndrome.** A commitment is a code C with a linear functional f on it, the syndrome. In the *low form*, the chart is that of D = C, and a functional is the list of its values on rows 0..d-1. In the *high form*, D is the dual of C. Take the vector S with f(c) = ⟨c,S⟩ on C whose P(i) and whose entries at the header pivots are all 0; the functional is the list of S at the free coordinates and then its Q(0..g-1). A commitment has d = (N-A-B)/2 and is in the high form if A > 0. Bob's reply is in the high form if A' > 0.

## 4 The rounds

Runs are numbered 0, 1, ... through the session. In run r, I plays Alice if r is even and Bob if r is odd. The even runs of a batch form one *half-batch* and the odd runs the other. Run r has the *index* floor((r mod U)/2) in its half-batch. G is the field F(th), where th² is the least non-square of F. The *point* of index i is (i mod p) + floor(i/p) th.

Coordinates 0..3 of a commitment are marked and hold its value. Put lag(i) = floor(i/2). To *translate* coordinate j by v is to add v c[j] to f(c).

**Setup.** In each run each party reads one byte of stream 1, and then its symbols x(i)[j], for i = 0..3, for j = 0..M+1. Bob's bit b is bit 0 of his byte; Alice ignores hers. Bob sets x(i)[0] = 0. His *offset* on coordinate i in round t is x(i)[t+lag(i)] if t = b mod 2, and 2 x(i)[t+lag(i)+1] + La(x(i), t+lag(i)) otherwise.

**Alice's bits.** She reads ceil(V/8) bytes of stream 9. If the number of ones among the first V bits differs from V/2 by more than z0, she reads again; after 64 such trials, fail (3). Bit i is the bit a of the run with index i.

**Alice's commitments of round t,** for t = M-1, ..., 0 and her whole half-batch. She *relays* a run if t < M-1 and t ≠ a mod 2. Put K = kt if t = M-1 and K = k0 otherwise, and L' = L + (L mod 2). List the relayed runs by index and then the others by index; the position of a run in this list is its *rank*.

1. In a relayed run she takes Bob's reply to round t+1, to which the letters s, u, c, q, s1 and m refer, and her vector z of round t+1 (step 4). Let v(0), ..., v(u+c+q-1) be the numbers -⟨r(i),z⟩ for i < m, then z[4..3+s1], then z[j] + io z[j+1] for j = 4+s1, 6+s1, ... < 4+s. She
   - translates coordinate i < 4 by -z[i] - La(x(i), t+lag(i));
   - translates coordinate 4+i by 1-v(i) for i < u, and by -v(i) for u ≤ i < u+c;
   - subtracts from f the q further functionals of the reply, number i times v(u+c+i);
   - deletes coordinates 4+u..3+u+c, and fails (4) if the dimension falls;
   - applies Mask(n) of stream 6 to coordinates 4..N-1.

   The chart gives header, body and syndrome. If L is odd, she appends to the body the first symbol of stream 11 for its rank.
2. In any other run she checks the encoding of the reply, if there is one, and ignores it. She takes Frame(2w) of length R from stream 10, where a draw reads symbols for each coordinate, for each vector. The u(a) are the reduced echelon basis of the span of b(0) + io b(1), b(2) + io b(3), ...; she fails (4) unless its pivots are all below 2w. If the rank of the run is below K, its body is the first L' symbols of stream 11 for its rank.
3. Symbols 2j and 2j+1 of a body, x and x', are read as x + x' th. For each j, take the polynomial over G of degree below K that has these values at the points of the K runs of rank below K. Its values at the other points give the bodies of the other runs. The code of a run is given by its header and the first L symbols of its body.
4. In every run she puts z = (x(i)[t+lag(i)] for i < 4, then Signs(n) of stream 3). If t = a mod 2, the syndrome is f(c) = ⟨c,z⟩. If t = M-1 and t ≠ a mod 2, it is d symbols of stream 2.
5. She sends one record for each run: the header, Row(syndrome) and, if the index is below K, Row(the L' symbols). Bob finds the other bodies by interpolation.

**Bob's reply** to the commitment (C,f) of round t ≥ 1.

1. If y > 0 he takes Frame(y) of length R from stream 4. A draw reads symbols for each free coordinate in order, for each vector, and the entries at the header pivots make each vector orthogonal to all u(a). His m new vectors are b(0), ..., b(y1-1) and then b(j) + io b(j+1) for j = y1, y1+2, .... From each he subtracts the combination of the u(a) with the same entries at the header pivots. Let r(0), ..., r(m-1) be the lifts of the results.
2. Let C+ be spanned by C and the r(i), with f(r(i)) = 0, and let co(i) be the coefficient of r(i) in a word x of C+. He keeps the words with x[j+1] = io x[j] for all j = 4+s1, 6+s1, ... < 4+s, and maps each to

       (x[0..3], co(0..y1-1), x[4..3+s1], x[4+s..N-1]).

   These form the code of the reply, of length N'+c and dimension k'. He fails (4) if the kept words or their images have another dimension. Its chart has d = (N'-A'-B')/2 + c. Besides f it has q further functionals, one for each reduced pair: co(y1), ..., co(m-1), x[4+s1], x[6+s1], ....
3. If t ≠ b mod 2 he negates coordinates 0..3 of every codeword, and all functionals keep their values. He translates coordinates 0..3 by his offsets, and applies Mask(n-s) of stream 5 to the last n-s coordinates.
4. He sends one record: Row(r(i) at the free coordinates of the commitment) for i < m, the header, Row(body), Row(f), and a Row for each further functional, in the same form as f.

Each sum b(j) + io b(j+1) in step 1, and each condition x[j+1] = io x[j] in step 2, stands for one *reduced pair* of coordinates. The code *before the reductions* is the one with a coordinate for every b(j) and without these conditions.

## 5 The final phase

N, n, d, D, R, the u(a) and S are those of the commitment of round 0, which is in the high form. Vectors of length N+2 have six marked coordinates followed by n others.

**Bob's two cosets.** He takes Frame(2) from stream 4, drawn as for a reply. From each of b(0) and b(1) he subtracts the combination of the u(a) with the same entries at the header pivots. The lifts r(0) and r(1) are not sent. He reads Mask(n) from stream 5, and four symbols sp0..sp3 from stream 2. For v of length N and symbols co0, co1, the vector move(v,co0,co1) has the marked part

    (v[0], v[1], co0, co1, v[2], v[3])  if b = 0,      (co0, co1, v[2], v[3], v[0], v[1])  if b = 1,

followed by v[4..N-1] under the mask. The code X consists of all move(v + co0 r(0) + co1 r(1), co0, co1) with v in D. It is self-orthogonal, of length N+2 and dimension d+2; he fails (4) if it has no chart.

- Coset b of X is that of move(S,0,0), with x(2)[2] and x(3)[2] subtracted from coordinates 2 and 3 if b = 1, and with sp0, sp1 (if b = 0) or sp2, sp3 (if b = 1) added to coordinates 4 and 5.
- Coset 1-b is that of the vector z' with the marked part

      (0, 0, -h x(2)[1], -h x(3)[1], sp2, sp3)  if b = 0,      (x(0)[1], x(1)[1], 0, 0, sp0, sp1)  if b = 1,

  followed by Signs(n) of stream 3. It is not masked.

Let S(j) be the vector of coset j whose P(i) and whose entries at the header pivots are 0, in the chart of X. He sends one record: the header of X, Row(body), and for j = 0, 1 Row(S(j) at the free coordinates and then its Q(i)).

**Alice's samples** come from stream 7, in blocks of l = 64; the last block has the rest. Her *candidate* is (x(0)[0], x(1)[0]) if a = 0 and (-h x(2)[0], -h x(3)[0]) if a = 1. For a block she reads the symbols mu(i)[j], for i < 2, for j < l, and then Noise(n,l). The vector e of sample j has mu(0)[j] and mu(1)[j] on coordinates 2a and 2a+1, zeros on the other marked coordinates, and then noise vector j. The sample consists of d+4 symbols:

- ⟨row i of X, e⟩ for i < d+2;
- ⟨S(0),e⟩ and ⟨S(1),e⟩, with the inner product of (mu(0)[j], mu(1)[j]) and her candidate subtracted from number a of these two.

She sends one record for each block. It has d+4 Rows, and Row i lists symbol i of the l samples.

**Bob's verdict.** For each sample he computes rho: the symbol for S(1-b), plus the sum over i < d+2 of symbol i times the coordinate of z' at the pivot of row i. That coordinate is P(i) for i < d+2-w, and otherwise the entry at the next header pivot. Put far(rho) = min(h rho mod p, -h rho mod p). His verdict is the byte 0 if the sum of far(rho) over all J samples is at most theta, and 1 otherwise. The run is *kept* if it is 0. A larger byte is malformed.

## 6 The session

A batch is played in *communication rounds*, in each of which both parties send: Alice's commitments of round M-1; then for t = M-1, ..., 1 Bob's replies to round t and Alice's commitments of round t-1; the cosets; the samples; the verdicts. In each, a party sends the records of the runs in which it has that role, in the order of the runs, with all blocks of a run before the next run. Its V verdicts form one record.

Both parties first send hello, as one record. Then, for the batches number 1, ..., T:

1. They play U runs. Bit j of a party's *string* is its bit in run j of the batch if that run is kept, and 0 otherwise. If fewer than K0 or more than K1 runs are kept, the next batch starts.
2. The salt is 32 bytes of R's stream 8. For a string x, the *tag*, the *confirmation*, *key IR* and *key RI* are, in this order, the first 4 × 32 bytes of H(8, u8 number of the batch | the number 1 in 6 bytes | salt | x in 95 bytes). R sends the record salt | tag of his string.
3. I flips in her string every set of at most fl kept positions, by size and then in lexicographic order, and takes the first result that has R's tag. If there is one, she sends the record u8 1 | confirmation and outputs the two keys. Otherwise she sends a record of 33 zero bytes, and the next batch starts.
4. R compares anything other than zeros with u8 1 | his confirmation. If they are equal he outputs the two keys, and otherwise he fails (6).

A party that has output its keys is finished. If all T batches end without a match, both stop without a key. Key IR is for authenticated encryption from I to R, and key RI for the other direction. A session of eKEX with one batch has 247 communication rounds and 319,710,742,825 bytes.

## 7 Requirements on a program

Equal keys test none of these, and the security proof needs them.

- E is uniform, secret and used for one session. No state is copied or restored, and none but the keys outlives the session.
- Each record is authenticated and checked as in section 3 before it is answered, and is answered once. No failure but 6 depends on a salt.
- The times at which records leave do not depend on secrets. Among the secrets are which runs Alice relays and, in the final phase, the frame, the mask, the order of the marked coordinates, the symbols mu and which coset a party uses.
- Alice's work and memory accesses do not show which runs she relays.
- Where a reply uses a sum b(j) + io b(j+1), the two vectors are secret, and so are the draws that determine them. No record, length, failure, number of trials, log, time or other output may depend on them except through this sum. Likewise, apart from a failure (4), no output may depend on Bob's masked code and syndrome before the reductions except through his reply. Times, trials and a failure (3) may depend on rejected bytes and on the inner products of the vectors drawn, which are independent of the frame.

To hide which runs are relayed, a program may do work and read streams for runs that need none, and may fail (3 or 4) there. It may also fail (4) inside its elimination although the chart exists. No key follows a failure. A program may also give up, without a key, when the channel breaks or stays silent.

## 8 Test vectors

In vector number v, byte i of E is i+16v mod 256 for I and 128+i+16v mod 256 for R. A line of [src/tests/KAT.txt](src/tests/KAT.txt) gives a file of params/test, v, the numbers of runs and batches, the bytes sent by I and by R, the first 16 bytes of the digest of everything that each sent, and the two keys.

The *digest* of a string of l bytes is computed as follows. Cut it into pieces of 8144 bytes, of which the last may be shorter. Leaf i is the first 64 bytes of H(5, i in 7 bytes | piece i), and the digest is the first 64 bytes of H(6, leaf 0 | leaf 1 | ... | u64 l).
