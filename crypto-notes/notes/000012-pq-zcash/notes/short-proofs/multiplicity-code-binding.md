# Binding a long public string with short digests and multiplicity codes

A prover must often fix a long vector before it sees a challenge. In Ragu, the proof system of [Tachyon](../../01-tachyon.md), it does so by absorbing one curve point into the transcript. With hashes the same step is expensive. An *aggregator*, which merges a batch of wallets' proofs, must prove in its circuit the hash calls that tie each wallet's long public string $u$ to that wallet's challenge. A *call* is one compression of 96 bytes, so a chain of them takes in 64 new bytes at a time beside the previous digest. In our running example $u$ has 72 kB, and hashing it whole takes 1,120 calls. How many of them can be avoided?

Most can. The aggregator spot-checks an encoding of $u$, and it is enough for those checks to confine $u$ to a list. The list may be astronomically long, since isolating one of its members is inexpensive. Pairing a Reed–Solomon encoding at most 32 times the length of $u$ with a 24-bit proof of work per batch, we arrive at 191 calls. Hashing each symbol of a second encoding to a digest of only one digit, over a prime field, lowers this to 161, although proving a call over that field is more expensive.

The second scheme rests on a list-recovery theorem for multiplicity codes (Theorem 1), which is the main piece of mathematics here and needs no assumption. The binding theorems (Theorems 4 and 5) cover classical attackers in the random-oracle model.

## The ideas

The figures in this section are for that same encoding length. The spot checks give 104 bits of soundness, and 24 more come from *grinding*, a proof of work that the aggregator must redo for each draw of the checks.

### Spot checks leave a list

The wallet encodes $u$ with an error-correcting code, puts the symbols in Merkle trees, and derives its challenge from the roots. The aggregator commits to $u$ itself. It then opens a few random leaves and proves that they match the encoding of $u$. Of all the hashing in the trees, only those paths enter its circuit.

A cheater can fill half of the leaves from $u$ and half from another string, see its challenge, and then pick whichever string suits it. Either one survives $t$ checks with probability about $2^{-t}$, and $t$ is only a few dozen. So the trees do not fix $u$. They confine it to a *list*: the strings that agree with enough leaves to have a real prospect of passing.

The fewer the checks, the less agreement suffices, and the longer the list. The usual place to stop is the [Johnson radius](../../06-short-proofs.md), where the fraction of agreeing leaves is about the square root of the code's rate and the list is still short. That takes 42 checks and 314 calls.

### A pin makes long lists affordable

A *pin* is an early answer that singles out one candidate from a list. After the roots, and before its challenge, the wallet reads $u$ as a polynomial and states its values at points derived from the hash. Two different strings agree at a random 128-bit point with probability at most about $2^{-116}$. This is the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), which [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) use in STIR and we also use [for accumulation](../recursion/pinned-accumulation.md).

We arrange for each hash call to absorb four values and return the next four points, so that it is worth 463 bits. Barring hash collisions and inversions, $o$ such calls fail to separate a fixed list of $L$ strings with probability at most $L^22^{-463o}/2$ per attempt (Lemma 8). Each answered point is divided out of the polynomial before the next, as in Newton interpolation, and the aggregator checks all the values with one identity.

Now even a crude bound on the list will do. Take a Reed–Solomon code with 23,328 leaves, any 747 of which determine the string. Counting subsets shows that fewer than $2^{4584}$ strings agree with 777 leaves or more, and 21 pin calls separate that many. The checks fall from 42 to 22, and the total from 314 calls to 191.

### A digit can be checked without a path

Of those 191 calls, 137 are Merkle paths. For a cheaper kind of check, let the wallet encode $u$ a second time, and hash each symbol to a single *digit*, with 40 or 255 possible values. The digits are short enough for the aggregator to commit to them all beside $u$, so checking one costs one call and no path. The trees now encode the digits together with $u$. They need to bind the digits only approximately, which takes fewer openings.

Any one digit is easy to hit by trial. But the digit of a symbol that the attacker has never hashed is random, so it can hope to match many digits only with a string for which it has hashed many symbols. How many strings can $2^{128}$ hashed symbols serve in this way, given that one symbol belongs to a great many strings? This is the problem of *list recovery*, and its answer bounds the list that the pin must separate.

We answer it for a *multiplicity code*, in which $u$ is a polynomial over the field of 65,521 elements, and a symbol is its value and 47 derivatives at one position. Again, any 747 symbols determine the string. Theorem 1 shows that, whichever $2^{128}$ symbols the attacker hashes, fewer than $2^{6400}$ strings have 2,308 or more of their symbols among them. A string with only that many would still need too much luck with its other digits, and at higher thresholds the theorem allows far fewer strings. So 11 pin calls suffice. With 47 digits checked and 14 leaves opened, this scheme of *short digests* takes 161 calls.

Hashing the symbols of a list-recoverable code goes back to the domain extender of [Maurer and Tessaro](https://eprint.iacr.org/2007/229) and the parallel hashing of [Haitner, Ishai, Omri and Shaltiel](https://doi.org/10.1007/978-3-662-48000-7_9) (CRYPTO 2015), and [Holmgren, Lombardi and Rothblum](https://eprint.iacr.org/2021/286) review that line of work. [Chiesa and Yogev](https://eprint.iacr.org/2021/281) shorten the digests of a Merkle tree, and show that the weaker binding still yields a sound argument.

## What it costs

The table gives hash calls per wallet. Each column has a bound on the *blow-up*, the encoded size over 72 kB. We [compute these counts](../../code/short-proofs/multiplicity-code-binding/README.md) from the theorems, in floating point. [A prototype](../../code/short-proofs/multiplicity-code-binding/bind.c) runs the Reed–Solomon tree at blow-up 32 and short digests at every blow-up, with the aggregator's commitment ideal, as in Section D. Its verifier reads the batch directly, and makes [these numbers of calls](../../code/short-proofs/multiplicity-code-binding/bind.out).

| Calls with 24 bits of grinding, at blow-up | 16 | 32 | 64 | 256 | 1,024 |
| --- | --- | --- | --- | --- | --- |
| Johnson-radius tree | 343 | 314 | 294 | 256 | 239 |
| Multiplicity tree, Kopparty's weights | 215 | 189 | 172 | 153 | 144 |
| **Reed–Solomon tree and pin** | 209 | 191 | 178 | 163 | 153 |
| Multiplicity tree, weights of Lemma 1 | 204 | 181 | 166 | 147 | 137 |
| **Short digests** | 193 | 161 | 148 | 137 | 130 |
| Hypothetical tree at capacity | 191 | 170 | 154 | 137 | 125 |

The multiplicity trees have a pin but no digits, and hold the multiplicity code in their leaves. Their two rows differ in the analysis (Section B). The last row is a yardstick with no proof behind it. It supposes that agreement on just 72 kB of leaves singles out one string, with no pin.

Most of the gain over the first row comes from leaving the Johnson radius. Short digests save 7 to 20 more calls over the best proved tree. A larger blow-up saves calls at the price of hashing outside the circuit: with short digests, the wallet and the aggregator each compute 27,300 hashes at blow-up 32, and 922,000 at 1,024. More grinding helps too. With 44 bits, the two bold rows fall to 161 and 135 at blow-up 32, and short digests reach 108 at blow-up 1,024. But 44 bits take about 60 core-hours per batch, against 0.2 s for 24, while [proving 100 calls over a binary field](../recursion/foreign-object-absorption.md) takes 4 to 14 ms. Section H has the parameters, and another page has [lower bounds on such counts](spot-check-binding-calls.md).

**The guarantee.** In the two bold rows, an attacker with $Q\le 2^{128}$ queries gets a batch accepted with some $u$ other than the string fixed before its challenge with probability at most

```math
1.01\,Q/2^{128}+2Q^2/2^{256},
```

which reaches 1/2 at $2^{126.3}$ queries. The model (Section D) has random oracles with 768-bit inputs and outputs of up to 512 bits, canonical encodings, and an ideal commitment that binds the aggregator to one batch. Computing those oracles in a circuit is the random-oracle heuristic. The bound is proved directly, query by query. Section H sketches a round-by-round form for the Reed–Solomon tree.

**Short digests need a prime field.** Like the multiplicity trees, they need the surrounding protocol to give $u$ as a vector over that field, which a binary-field protocol does not. And the counts of the two bold rows are in different units: a BLAKE3 call proved over the prime field commits to about 13 times as many bits as one proved over a binary field. Sending the calls to a binary prover instead adds the weight of 45 to 130 calls, which is more than short digests save. Range checks, also outside the table, add up to 6 (Section G). So short digests pay only where the calls too are proved over that prime field, and the Reed–Solomon tree and pin, which works in a binary field as it stands, is the scheme for a binary one. From blow-up 256 on, a folded Reed–Solomon tree takes 1 to 5 calls fewer than the table's row (Section H).

[Lean proves](../../lean/short-proofs/multiplicity-code-binding/README.md) Theorem 1 and every certified threshold of Section B. It also proves Lemma 7(a, b), the counts behind the pin (Lemma 8 on an ideal chain of fresh answers, Lemma 9 for uniform points), and the bound of Theorem 4 for one commit cell and one challenge, which is $2^{-104}$ before grinding for the 191-call scheme, with at most $2^{-566}$ from the pin. The binding theorems against an attacker with many queries to a random oracle are proved on paper.

## A. Notation and codes

Logarithms are to base 2 unless written $\ln$, and $`(a)_{+}=\max(a,0)`$. Symbols introduced inside a statement or proof are local to it. One hash call absorbs $B=768$ bits. The string to be bound has $M$ bits, so it fills $\kappa=M/B$ inputs of the hash.

**List recovery from a total budget.** A code is a family of maps $E=(E_x)$, indexed by $n_0$ *positions*, that take a *word* (a string to be bound) to its *symbols*. A *point* is a pair $(x,y)$ of a position and a symbol. A set of points *covers* a word $f$ at $x$ if it contains $(x,E_x(f))$. The code is *$`(N,A,L)`$-recoverable* if every set of at most $N$ points covers at most $L$ words on at least $A$ positions each.

The points stand for an attacker's queries, which is why we limit their total and let them fall on the positions in any way. With $B$-bit symbols it takes at least $\kappa$ positions to determine a word, so we measure the *threshold* $A$ by the *loss* $c=A/\kappa$. Only the size of the list matters, and no decoder is ever run.

**Multiplicity code.** Let $p$ be prime and $k\le p$. The $j$-th Hasse derivative of a polynomial $f$, written $f^{[j]}$, is its $j$-th Taylor coefficient:

```math
f(x+T)=\sum_jf^{[j]}(x)T^j.
```

Equivalently, it is the linear map $T^e\mapsto\binom{e}{j}T^{e-j}$. It commutes with shifts and does not raise the degree. A word is $`f\in\mathbb{F}_p[X]`$ of degree below $k$, the positions are $n_0\le p$ elements of $`\mathbb{F}_p`$, and the symbol at $x$ is $`E_x(f)=(f^{[j]}(x))_{j<m}`$. A zero symbol is a root of multiplicity at least $m$, so a nonzero word has $E_x(f)=0$ on at most $(k-1)/m$ positions.

## B. List recovery of multiplicity codes

We follow the method of [Kopparty](https://doi.org/10.4086/toc.2015.v011a005) ("List-decoding multiplicity codes", Theory of Computing, 2015), which finds one differential equation that every well-covered word must satisfy. For a polynomial $\Psi$ in $X$ and $s$ further variables $`Y_0,\ldots,Y_{s-1}`$, write

```math
\Psi(f)=\Psi(X,f,f^{[1]},\ldots,f^{[s-1]}).
```

For each of the $N$ points we impose linear conditions on the coefficients of $\Psi$, which make $\Psi(f)$ vanish to order $\mu$ at that position whenever the point covers $f$. We also keep the degree of $\Psi(f)$ below $A\mu$. Then a word covered on $A$ positions has $\Psi(f)=0$. A nonzero $\Psi$ exists if it has more coefficients than there are conditions, and at most about $p^{2s}$ words solve its equation.

The work lies in making each point cost few conditions. Suppose that, near a point, we can change to variables that are known to vanish to orders $`v_0,\ldots,v_{s-1}`$ on every covered word. We call these orders *weights*. A monomial in the new variables whose order at the point is already $\mu$ or more needs no condition at all, so larger weights leave fewer conditions. For $s\le m$, and up to rounding, the coefficients outnumber the conditions when

```math
A\prod_{j<s}\frac{v_j}{k/A}>N.
```

Since $k/A$ is about $m/c$, doubling the weights roughly halves the loss.

### Larger weights

Subtract from $f(x+T)$ the $m$ Taylor terms that the symbol supplies. The remainder $g$ is a multiple of $T^m$, so $g^{[j]}$ is a multiple of $T^{m-j}$. These are Kopparty's weights, $m-j$. But the leading terms of the derivatives all come from the same few coefficients of $g$, so they can be canceled against one another. Take $m=s=2$ and $p$ odd:

```math
g=g_2T^2+g_3T^3+\cdots,\qquad g^{[1]}=2g_2T+3g_3T^2+\cdots,\qquad g-\tfrac12Tg^{[1]}=-\tfrac12g_3T^3+\cdots.
```

The weights 2 and 1 have become 3 and 1. In general, each higher derivative cancels one more term, by an identity of Hermite–Obreschkoff type. Fix $m,s\ge 1$ with $`m+s-2<p`$, and for $`0\le j<s`$ put

```math
v_j=m+s-1-2j\quad\text{if }j<m,\qquad v_j=0\quad\text{otherwise}.
```

**Lemma 1 (vanishing weights).** There are $`c_{ij}\in\mathbb{F}_p`$ for $`i\le j<s`$, with $`c_{ii}=1`$, such that $T^{v_i}$ divides $`\sum_jc_{ij}T^{j-i}g^{[j]}`$ for every $`g\in T^m\mathbb{F}_p[T]`$. The weights have $\sum_jv_j=ms$, and they are optimal: no invertible matrix over $`\mathbb{F}_p[[T]]`$ applied to $`(g^{[j]})_{j<s}`$ gives weights $`v'_i`$ with a larger sum, or larger in any place after sorting both lists.

*Proof.* For $i\ge m$ take $`c_{ij}=0`$ for $j>i$. For $`i<\min(m,s)`$, the combination maps $T^e$ to $\pi_i(e)T^{e-i}$, where $`\pi_i(e)=\sum_jc_{ij}\binom{e}{j}`$ is a polynomial in $e$. We choose its roots so as to remove the lowest powers of $g$:

```math
\pi_i(e)\ \propto\ \prod_{0\le a<i}(e-a)\prod_{a=m}^{m+s-2-i}(e-a).
```

This has degree $`s-1<p`$. Every factor of $\pi_i(i)$ has $`0<|i-a|\le m+s-2<p`$, so we can scale to $\pi_i(i)=1$. The polynomials $\binom{e}{j}$ for $`j<s`$ are defined modulo $p$, agree with the integer binomials, and form a basis in degree below $s$, so $\pi_i$ determines the $`c_{ij}`$. Evaluating at $e=0,1,\ldots,i$ in turn gives $`c_{ij}=0`$ for $`j<i`$ and $`c_{ii}=1`$. The powers $T^e$ with $m\le e\le m+s-2-i$ map to zero, so the lowest surviving exponent is at least $m+s-1-2i$. With $h=\min(m,s)$, the weights sum to $h(m+s-1)-h(h-1)=ms$.

For optimality, take the matrix $`\big(\binom{m+a}{j}T^{m+a-j}\big)_{a,j<s}`$ of the derivatives of $T^m,\ldots,T^{m+s-1}$. Its determinant is $T^{ms}\det\binom{m+a}{j}$. The last factor is the Vandermonde determinant of $m,\ldots,m+s-1$ divided by $\prod_jj!$, and so equals 1. An invertible matrix keeps the order $ms$ of the determinant, while weights $`v'_i`$ force an order of at least $`\sum v'_i`$. This bounds the sum.

For the sorted lists, let $`R=\mathbb{F}_p[[T]]`$, and let $J\subseteq R^s$ be spanned by the vectors $`(g^{[j]})_{j<s}`$. It lies in the module $J_v$ cut out by our $s$ divisibility conditions. Now $R^s/J_v\cong\bigoplus R/T^{v_i}$ has dimension $ms$, and $R^s/J$ has dimension at most $ms$ by the determinant, so $J=J_v$. Hence $`\bigoplus R/T^{v'_i}`$ is a quotient of $\bigoplus R/T^{v_i}$. The number of exponents above $a$ is the dimension of $T^a(\cdot)/T^{a+1}(\cdot)$, which cannot grow in a quotient. ∎

Lean proves that these weights are attained. Their optimality is proved on paper.

### Derivatives that the symbol does not contain

Lemma 1 allows $s>m$. The symbol says nothing about those *hidden* derivatives, and their own weights are 0. Yet each of them raises all $m$ other weights by one. To gain from this we must ration them, since every power of a variable of weight 0 needs conditions of its own. So we pick an order $j_0$, give $Y_j$ the *grade* $`\omega_j=(j-j_0)_{+}`$, and allow only monomials whose total grade is at most $W$. The next lemma gives the share, by volume, of the monomials that this cap removes.

**Lemma 2 (volume).** Let $n\ge 1$, $0\le r\le n$ and $x\ge 0$, and let $(\beta_0,\ldots,\beta_n)$ be uniform on the simplex $\beta_i\ge 0$, $\sum\beta_i=1$. Then

```math
\Pr\Big[\sum_{i=1}^ri\beta_i>x\Big]=\sum_{x<i\le r}\frac{(-1)^{r-i}(i-x)^n}{i^{\,n+1-r}(i-1)!\,(r-i)!}.
```

*Proof.* For $r=0$ both sides are 0. Let $r\ge 1$ and $`g(t)=(t-x)_{+}^n`$, whose $(n-1)$-th derivative is absolutely continuous. For distinct real knots $t_0,\ldots,t_n$, the Hermite–Genocchi formula writes the divided difference of $g$ as an integral over the simplex:

```math
\sum_i\frac{g(t_i)}{\prod_{j\ne i}(t_i-t_j)}=\int g^{(n)}\Big(\sum_i\beta_it_i\Big)\,d\beta_1\cdots d\beta_n.
```

(Integrating out one coordinate shows that the right side obeys the recursion of divided differences.) Here $g^{(n)}$ is $n!$ above $x$ and 0 below it, and the simplex has volume $1/n!$, so the integral is $\Pr[\sum\beta_it_i>x]$. Take the knots $1,\ldots,r$, and $n+1-r$ distinct negative knots tending to 0. The negative knots have $g=0$, and the term of knot $i$ tends to the $i$-th term of the statement. The probability converges because $\sum i\beta_i$ has no atom. ∎

### The theorem

It remains to count the solutions of a differential equation. As Kopparty showed, a solution is determined by its first $s$ Taylor coefficients at any place where the equation is not singular. We look for such a place in $`\mathbb{F}_{p^2}`$, which is why the bound has about $2s$ factors of $p$. For a monomial $X^aY^b$ we write $|b|=\sum b_j$.

**Lemma 3 (roots).** Let $`\Psi\in\mathbb{F}_p[X,Y_0,\ldots,Y_{s-1}]`$ be nonzero, of total $Y$-degree at most $`t<p`$, with $a+(k-1)|b|\le\Delta\le p^2/2$ for each monomial $X^aY^b$. Then at most $t(t+1)p^{2(s-1)}$ words $f$ are *roots* of $\Psi$, meaning that $\Psi(f)=0$.

*Proof.* Induct on $t$. If $\Psi$ has no $Y$, it has no root. Otherwise let $Y_j$ be the highest variable present, of degree $d$ with $`1\le d\le t<p`$. Then $S=\partial\Psi/\partial Y_j$ is nonzero and satisfies the hypotheses with $t-1$. So at most $(t-1)tp^{2(s-1)}$ words have $S(f)=0$, and it suffices to show that at most $2tp^{2(s-1)}$ roots have $S(f)\ne 0$.

Such a root has $\deg S(f)\le p^2/2$, so $S(f)(\xi)\ne 0$ for at least $p^2/2$ elements $`\xi\in\mathbb{F}_{p^2}`$. Fix $\xi$, consider the roots with $S(f)(\xi)\ne 0$, and put $f_i=f^{[i]}(\xi)$. There are $p^{2j}$ choices of $`f_0,\ldots,f_{j-1}`$. Given them, $f_j$ is a zero of $`\Psi(\xi,f_0,\ldots,f_{j-1},Y)`$. This polynomial has degree at most $d$, and is nonzero because its derivative at $f_j$ is $S(f)(\xi)$.

These values determine $f$. Suppose that $f+h\ne f$ is another root with the same $f_0,\ldots,f_j$. Then $h$ has order $`j+e<k`$ at $\xi$, for some $e\ge 1$, with lowest coefficient $`h_{*}\ne 0`$. In $T=X-\xi$, the derivative $h^{[i]}$ has order above $e$ for $`i<j`$, and $`h^{[j]}=\binom{j+e}{j}h_{*}T^e+\cdots`$. Taylor's formula gives

```math
0=\Psi(f+h)-\Psi(f)=\sum_i(\partial\Psi/\partial Y_i)(f)\,h^{[i]}+O(T^{2e}).
```

But the coefficient of $T^e$ on the right is $`S(f)(\xi)\binom{j+e}{j}h_{*}`$, which is nonzero as $`j+e<p`$. So each $\xi$ serves at most $dp^{2j}$ roots. Counting pairs $(f,\xi)$, the number of roots with $S(f)\ne 0$, times $p^2/2$, is at most $p^2\cdot dp^{2j}$. ∎

In the theorem, $l$ bounds the total $Y$-degree of $\Psi$, and $\Phi(W/l)$ is the share of the volume that the cap leaves. The inequality says that coefficients outnumber conditions.

**Theorem 1 (list recovery).** Take the multiplicity code with $k\le p$, and $s\ge 1$ with $`m+s-2<p`$. Let $`0\le j_0<\min(m,s)`$, $`1\le l<p`$ and $\Delta=l(k-1)\le p^2/2$, and let $\mu>\Delta/A$ and $W\ge 0$ be integers. Put $`\omega_j=(j-j_0)_{+}`$, $u_j=v_j+\omega_j$, $r=s-1-j_0$ and

```math
\Phi(x)=1-\sum_{x<i\le r}\frac{(-1)^{r-i}(i-x)^{s+1}}{i^{\,s+2-r}(i-1)!\,(r-i)!}.
```

If

```math
(k-1)\,l^{s+1}\,\Phi(W/l)\prod_{j<s}u_j>N\Big(\mu+W+\sum_{j<s}u_j\Big)^{s+1},
```

then the code is $(N,A,L)$-recoverable with $L=l(l+1)p^{2(s-1)}$.

*Proof.* The inequality forces $k\ge 2$.

*Coefficients.* Let $\mathcal{S}$ be the set of real $(a,b)\ge 0$, in dimension $s+1$, with $a+(k-1)|b|\le\Delta$ and $\omega\cdot b\le W$. We seek $\Psi$ in the span of the monomials $X^aY^b$ with $(a,b)\in\mathcal{S}$. The set is closed downward, so it holds at least as many integer vectors as its volume. The first inequality alone defines a simplex of volume $\Delta l^s/(s+1)!$, with barycentric coordinates $a/\Delta$, the $b_j/l$ and a slack. In these coordinates, $\omega\cdot b/l$ has the coefficients $1,\ldots,r$ and otherwise 0. So Lemma 2 with $n=s+1$ gives

```math
(s+1)!\,\mathrm{vol}(\mathcal{S})=(k-1)\,l^{s+1}\,\Phi(W/l).
```

*Conditions.* At a point $(x,y)$ put $T=X-x$ and $`y(T)=\sum_{j<m}y_jT^j`$, and change to the variables of Lemma 1:

```math
Z_i=\sum_{j\ge i}c_{ij}T^{j-i}\big(Y_j-y^{[j]}(T)\big).
```

Write $\Psi$ in $T$ and $Z$, and require the coefficient of $T^aZ^b$ to vanish whenever $`a+v\cdot b<\mu`$.

The cap limits which of these monomials occur at all. The matrix of the change is $`\mathrm{diag}(T^{-i})\,(c_{ij})\,\mathrm{diag}(T^j)`$, so its inverse has the same form: $`Y_i=y^{[i]}(T)+\sum_{j\ge i}c'_{ij}T^{j-i}Z_j`$. Give $T^aZ^b$ the grade $\omega\cdot b-a$, which adds under products. Each monomial of $Y_i$ has grade at most $\omega_i$, because $\omega_j-(j-i)\le\omega_i$, and each monomial of $X=x+T$ has grade at most 0. So $\Psi$ contains only monomials $T^aZ^b$ with $\omega\cdot b\le W+a$.

To count those that also have $`a+v\cdot b<\mu`$, put $a'=a-\omega\cdot b+W\ge 0$. The map $(a,b)\mapsto(a',b)$ is injective, and $a'+u\cdot b=a+v\cdot b+W\le\mu+W-1$. Every $u_j$ is at least 1, since $v_j\ge|m-s|+1$ for $`j<\min(m,s)`$, and $\omega_j\ge 1$ for $j\ge m>j_0$. The unit cubes at the vectors $(a',b)$ are disjoint, and lie in the simplex $a'+u\cdot b\le\mu+W+\sum u_j$. So each point imposes at most

```math
\frac{(\mu+W+\sum u_j)^{s+1}}{(s+1)!\,\prod u_j}
```

homogeneous linear conditions. By the hypothesis, a nonzero $\Psi$ meets the conditions of all $N$ points.

*Covered words are roots.* If $y=E_x(f)$, then $g=f(x+T)-y(T)$ lies in $`T^m\mathbb{F}_p[T]`$. Substituting $Y_j=f^{[j]}$ turns $Z_i$ into $`\sum_jc_{ij}T^{j-i}g^{[j]}`$, a multiple of $T^{v_i}$ by Lemma 1. Every surviving monomial has $a+v\cdot b\ge\mu$, so $\Psi(f)$ vanishes to order $\mu$ at $x$. If $f$ is covered on $A$ positions, then $`\deg\Psi(f)\le\Delta<A\mu`$ gives $\Psi(f)=0$. Lemma 3 with $t=l$ counts such words. ∎

Lean proves Theorem 1 in the form given above, for all $p$ positions, together with Lemma 3 and the bound on the volume that the theorem needs.

### Certified thresholds

Take $p=65{,}521$ and $m=48$, so that a symbol is 48 limbs of 16 bits and fills one hash call. Take $k=35{,}841$, so that $k\log p>M=573{,}440$, and $\kappa=746.7$. With $N=2^{128}$, $l=59{,}888$ and $\mu=\lfloor\Delta/A\rfloor+1$, each column below satisfies Theorem 1 with $`\log L<32s`$. We check them [in exact rationals](../../code/short-proofs/multiplicity-code-binding/exact_rows.py), and Lean's kernel proves each column from Theorem 1. More variables buy a lower threshold, at the price of a larger bound on the list.

| $s$ | 20 | 26 | 32 | 38 | 44 | 50 | 58 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Threshold $A$ | 41,885 | 17,116 | 10,020 | 7,112 | 5,739 | 5,110 | 4,533 |
| Loss $c$ | 56.1 | 22.9 | 13.4 | 9.53 | 7.69 | 6.84 | 6.07 |
| $j_0$; $W$ | 19; 0 | 25; 0 | 31; 0 | 37; 0 | 43; 0 | 41; 29,040 | 40; 81,108 |

| $s$ | 66 | 75 | 86 | 100 | 120 | 150 | 200 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Threshold $A$ | 4,125 | 3,784 | 3,474 | 3,183 | 2,889 | 2,598 | 2,308 |
| Loss $c$ | 5.52 | 5.07 | 4.65 | 4.26 | 3.87 | 3.48 | 3.09 |
| $j_0$; $W$ | 39; 146,026 | 38; 229,001 | 37; 339,545 | 36; 490,412 | 35; 715,583 | 34; 1,066,480 | 32; 1,697,099 |

To see what each idea contributes, we [repeat the count with other weights](../../code/short-proofs/multiplicity-code-binding/weights.py), each at its best $s\le m$. With all weights $m-s+1$, as in [Guruswami and Rudra](https://arxiv.org/abs/cs/0511072)'s count for folded Reed–Solomon codes, the loss is 32.5. With Kopparty's weights it is 12.9; the proof above covers them with $`c_{ij}=0`$ for $j>i$, $j_0=s-1$ and $W=0$. Lemma 1 brings the loss to 7.2, and hidden derivatives bring it to 3.09.

Lean also certifies a few thresholds for longer strings, over larger primes. Words of $3\cdot 2^{19}$ bits have $A=7{,}127$ at $s=180$ (with $p=2^{17}-1$, $m=45$, $k=92{,}522$), and words of $2^{23}$ bits have $A=32{,}440$ at $s=320$ (with $p=2^{19}-1$, $m=40$, $k=441{,}506$).

### The loss stays constant as symbols grow

Our attacker has $2^{B/6}$ points for symbols of $B$ bits. As $B$ grows, such a budget costs only a constant loss, for words whose length is at least $B^3$ bits and polynomial in $B$.

**Corollary 2 (constant loss).** Fix $`0<\delta<1/3`$ and $c>1/(1-3\delta)$, and put $`\zeta=\delta/(1-1/c)<1/3`$. Let $B\to\infty$ with $k\le p=O(k)$, $\log^2p=o(B)$, $m=\lfloor B/\log p\rfloor$, $M=k\log p$ and $\kappa=M/B\ge B^2$. For large $B$, the code is $(2^{\delta B},\lceil c\kappa\rceil,L)$-recoverable with $\log L=O(Bp^{\zeta})=o(\kappa)$.

*Proof.* Put $A=\lceil c\kappa\rceil$, $\tau=(k-1)/A$, $j_0=0$, $l=\lfloor p/2\rfloor$, $s=\lceil 2mp^{\zeta}\rceil\ge m$ and $\mu=\lfloor l\tau\rfloor+1$. From $`m\le B/\log p<m+1`$ we get $`m\kappa\le k<(m+1)\kappa`$. Hence $m^3\le k\le p$ and $p=O(\kappa^{3/2})$, and $`1\le\tau<(m+1)/c`$ for large $B$. Also $\ln p=o(m)$, and $s\le O(Bp^{\zeta})=O(\kappa^{1/2+3\zeta/2})=o(\kappa)$. So $`2s<A`$, $`m+s-2<p`$ and $\log L=O(s\log p)=O(Bp^{\zeta})$. The $u_j$ are $m,\ldots,m+s-1$ in some order, so $`\prod u_j=\prod_{j<s}(m+j)`$ and $\sum u_j\le 2s^2$.

Rather than evaluate $\Phi$, we fit a thin slice of a simplex inside $\mathcal{S}$. Put $\alpha=a/A+\tau|b|$, so that the degree condition reads $\alpha\le l\tau$. The simplex $\alpha+\omega\cdot b\le R$ has volume $AR^{s+1}/((s+1)!\prod_j(\tau+j))$. The mean of $\alpha$ on it is the mean over its $s+2$ vertices:

```math
\frac{R}{s+2}\Big(1+\sum_j\frac{\tau}{\tau+j}\Big)\le\frac{R\theta}{2},\qquad\text{where }\theta=\frac{2(2+\tau\ln(1+s/\tau))}{s+2}.
```

Here $\theta\le 2$ and $\theta/\tau=O(\ln s/s)$. By Markov's inequality, half the volume has $\alpha\le R\theta$. So for some $`i<s`$, which by scaling does not depend on $R$, the slice $iR\theta/s\le\alpha\le(i+1)R\theta/s$ holds a share of at least $1/(2s)$. Choose $R$ with $(i+1)R\theta/s=l\tau$, so that $R\ge l\tau/\theta$. Put $W=\lceil R-iR\theta/s\rceil$, which is not negative because the slice is not empty. Then the slice lies in $\mathcal{S}$, and $\mu+W+\sum u_j\le R(1+\theta/s)+2+2s^2$. Therefore

```math
\Big(\frac{\mu+W+\sum u_j}{R}\Big)^{s+1}\le\exp\big(O(1+s^2\ln s/l)\big),\qquad s^2\ln s/l=O(m\,p^{1/3+2\zeta-1}\ln p)=o(m).
```

So the condition of Theorem 1 follows from

```math
\sum_j\ln\frac{m+j}{\tau+j}>\delta B\ln 2+\ln(2s/A)+o(m).
```

The right side is at most $(m+1)\delta\ln p+o(m)$. The left side is at least

```math
\sum_j\frac{m-\tau}{m+j}\ge(m-\tau)\ln(1+s/m)\ge\big((m+1)(1-1/c)-1\big)(\zeta\ln p+\ln 2),
```

which is $(m+1)\delta\ln p-\zeta\ln p+\Omega(m)$. ∎

At $B=768$ the range $\kappa\ge B^2$ starts at 57 MB, far above our example. In the certified columns with $s\ge 50$, $\log L$ is still 2.1 to 8.6 times $\kappa$.

### Relation to known bounds

Hidden derivatives come from recent work on Reed–Solomon codes, whose symbols contain no derivatives at all. Building on an idea of Naskręcki, [Brakensiek et al.](https://eccc.weizmann.ac.il/report/2026/164/) use them to decode up to capacity over prime fields at low rate. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) refine the method and, following a formulation of [Jeronimo](https://eccc.weizmann.ac.il/report/2026/169/), extend it in their Appendix G to list recovery from a total budget. At $m=1$ and $j_0=0$, our interpolation is theirs. Corollary 2 is the analog of their bound (148) on the number of derivatives, with the size of the input replaced by its $m$-th root.

[Kalev and Ta-Shma](https://doi.org/10.4230/lipics.approx/random.2022.12) ("Unbalanced expanders from multiplicity codes", RANDOM 2022) analyze this same code on very large lists. Their expanders use a field much larger than $k$, whereas our example has $`p<2k`$. The linear-algebraic bounds of [Guruswami and Wang](https://doi.org/10.1109/tit.2013.2246813), of [Kopparty, Ron-Zewi, Saraf and Wootters](https://arxiv.org/abs/1805.01498), and for subspace designs ([Goyal and Guruswami](https://eprint.iacr.org/2025/2054), Section 4) are made for symbols that span few dimensions at each position. With $\ell$ arbitrary symbols per position, they need a fraction of agreement above $\ell/r$ for some $r\le m$. That allows $`\ell<48`$ here, and we have $\ell\approx 2^{112}$. The expander codes used for parallel hashing have lists of only $O(N)$ words, but $O(MB)^2$ positions, or about $2^{57}$ here (see Theorem 1 in [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486)).

## C. A small loss forces a long list

Could the list be about as short as the number of points? At a small loss, linearity forbids it. Take a word $F_1$ whose symbols vanish on one block of positions, and an independent word $F_2$ whose symbols vanish on another. Let $a_1$ and $a_2$ each range over $h$ values, giving $h^2$ words $a_1F_1+a_2F_2$. On the first block the symbol depends only on $a_2$, and on the second only on $a_1$. So $h$ points per position cover all $h^2$ words on both blocks. Each block can have nearly $\kappa$ positions, so near loss 2 the list can be the square of the budget per position.

The same works with more blocks, provided that the words stay distinct. For that we need to know that a space of words cannot lose rank at too many positions. The next lemma is a relative of the subspace-design bound of [Guruswami and Kopparty](https://doi.org/10.1109/focs.2013.71) (see Theorem 2.18 in [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680)), and the proposition is in the style of [Chen and Zhang](https://arxiv.org/abs/2408.15925)'s lower bound for list recovery (STOC 2025).

**Lemma 4 (Wronskian).** If $V$ is a $d$-dimensional space of words of the multiplicity code, and $E_x$ has rank at most $e_x\le d$ on $V$, then $`\sum_x(d-e_x)(m-e_x)_{+}\le d(k-d)`$.

*Proof.* We count the roots of the Wronskian determinant. Take a basis $f_1,\ldots,f_d$ of monic words with distinct degrees $`\delta_i<p`$. The determinant $`\det(f_i^{[j]})_{j<d}`$ has degree at most $\sum\delta_i-\binom{d}{2}\le d(k-d)$. Its coefficient at degree $\sum\delta_i-\binom{d}{2}$ is $\det\binom{\delta_i}{j}$, a Vandermonde determinant divided by $`\prod_{j<d}j!`$, which is nonzero modulo $p$.

A change of basis scales the determinant by a constant. At $x$, take a basis whose members vanish to orders $`o_1<\cdots<o_d`$. Exactly $e$ of these orders are below $m$, where $e$ is the rank. Since $o_i\ge i-1$ always, and $o_i\ge m+i-e-1$ for $i>e$, the determinant has order at least $\sum_i(o_i-i+1)\ge(d-e)(m-e)$. Finally, $`(d-e)(m-e)_{+}`$ does not increase with $e\le d$. ∎

**Proposition 3 (long lists).**

(a) Let $c\ge 2$, $t,z\ge 1$ and $h\le p$ be integers with $zm+t\le k$ and $A=cz\le n_0$, and suppose that $c'z(m-c'+2)>(c'-1)(k-c'+1)$ for $2\le c'\le c$. Then $N=Ah^{(c-1)t}$ points suffice to cover $(N/A)^{c/(c-1)}$ words of the multiplicity code on $A$ positions.

(b) Let $`E:\mathbb{F}_p^k\to(\mathbb{F}_p^m)^{n_0}`$ be any linear code whose nonzero words vanish on fewer than $A=(a+1)z\le n_0$ positions, and let $azm+t\le k$ and $h\le p$. Then $N=Ah^t$ points suffice to cover $(N/A)^{a+1}$ words on $A$ positions.

*Proof.* (a) Split $A$ positions into blocks $Z_1,\ldots,Z_c$ of size $z$, and put $`F_i=\prod_{x\in Z_i}(X-x)^m`$. Take the words $`\sum_{i\le c,\,j<t}a_{ij}X^jF_i`$ with $`a_{ij}\in\{0,\ldots,h-1\}`$. At a position of $Z_i$ the symbol does not depend on the $t$ coefficients of $F_i$, so it takes at most $h^{(c-1)t}$ values.

If two arrays of coefficients give one word, there is a relation $\sum g_iF_i=0$ with $`\deg g_i<t`$, not all zero. Take one with the fewest nonzero terms, $c'\ge 2$. By minimality these terms span a space of dimension $c'-1$. Each term is in the kernel of $E_x$ on its own block, so the rank is at most $c'-2$ at $c'z$ positions. Lemma 4 gives $c'z(m-c'+2)\le(c'-1)(k-c'+1)$, a contradiction. So the $h^{ct}$ words are distinct.

(b) Split $A$ positions into $a+1$ blocks $Z_i$ of size $z$. The space $V_i$ of words that vanish on all blocks but $Z_i$ has dimension at least $k-azm\ge t$. If $\sum w_i=0$ with $w_i\in V_i$, then $w_i$ also vanishes on $Z_i$, hence on $A$ positions, so $w_i=0$. Pick $t$ independent vectors in each $V_i$, and take all sums with coordinates in $`\{0,\ldots,h-1\}`$. These are $h^{(a+1)t}$ distinct words, and on $Z_i$ only the part in $V_i$ matters. ∎

For the code of Section B and $N\le 2^{128}$, [we compute](../../code/short-proofs/multiplicity-code-binding/rows.py) the following lower bounds. The first four columns use (b) with $t=8$, and the last three use (a) with $z=746$.

| Threshold $A$ | 894 | 930 | 992 | 1,119 | 1,492 | 2,238 | 2,984 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $\log L$ is at least | 709 | 590 | 472 | 353 | 234 | 175 | 155 |

The last column has a loss of about 4. There $\log L$ lies between 155 and the 3,840 of Theorem 1, and closing that gap is an open problem.

## D. Model and binding game

Our two schemes, the tree and pin (Section F) and short digests (Section G), run in the same order. Each wallet builds its trees and absorbs their roots into its Fiat–Shamir *chain*. It answers the pin, reads its challenge from the chain, and sends $u$ to the aggregator. The aggregator commits to a batch of wallets, and a single challenge of its own then chooses the spot checks for all of them. This section makes that precise, and proves the lemmas that the schemes share.

### The model

**Oracles.** A *cell* is one input to an oracle: a tweak and $B$ bits. There are four independent random functions.

- $G(i,x)$ returns the digit of the input $x$ at position $i$. It takes each value with probability at most $\varphi$, and is used nowhere else in the surrounding protocol.
- $H_1$ returns 256 uniform bits, and builds the trees.
- $H_2$ returns 512 uniform bits, and builds a wallet's chain.
- $H_3$ returns the aggregator's challenge. With the parameters of Section H and 64 bits a position, this is under 6,000 bits, so 12 answers of 512 bits to one input, under different tweaks, supply it once per batch. Counting a query for any of them as a query for all makes them one cell, at no loss.

The tweak carries a *tag*, which names the oracle, the parameter set and the cell's role: a position, a tree and a height in it, or a round number. The parameter set covers $p,m,k,n_0$, the radix of the digits, the sizes of the trees and the number $o$ of pin calls. The *digest* of an $H_1$ cell is its answer, and that of an $H_2$ cell is the first 256 bits of its answer. The tag marks at most three 256-bit fields of the cell as *slots*, the places where it holds other digests.

**The attacker** controls all the wallets and the aggregator, and has unlimited time. It and the verifier together query at most $Q\le 2^{128}$ distinct cells. The *history* at a given time is the list of earlier queries, their answers and the attacker's random choices.

**Trees.** The leaves are split into $t$ *strata* of $n_1,\ldots,n_t$ leaves, and the verifier will open one leaf in each. Stratum $\sigma$ is a ternary Merkle tree of height $`h_{\sigma}`$, with $`n_{\sigma}\le 3^{h_{\sigma}}`$. Put $`n=\sum n_{\sigma}`$ and $`n^{*}=t(\prod n_{\sigma})^{1/t}`$, which equals $n$ when the strata are equal. A leaf of $256+512w$ bits is hashed by a sequence of $w$ calls, so opening it costs $`w+h_{\sigma}`$ calls.

**Chain.** A wallet's chain is a sequence of $H_2$ cells with distinct round tags, each holding the digest of its predecessor in a slot. It begins with a *prefix*, the transcript so far, which includes the statement and the program's identifier. Then $\lceil t/2\rceil$ cells absorb the roots, two each. The last of these is the *commit cell* $C$. After it come the calls of the pin, ending in the *challenge cell* $\beta$, which gives the wallet's challenge $\rho=H_2(\beta)$.

**Hypothesis on the aggregator.** We treat the aggregator's commitment and proof as ideal, in the following sense.

1. Each $H_3$ cell, with the history before it, fixes a *batch*. For each of at most $n_b$ wallets, the batch holds $u$, the scheme's auxiliary vectors, and all the chain's cells with their claimed answers.
2. The commitment enforces the types. The word $u$ lies in $`\mathbb{F}_p^k`$, or in the message space of Section F. The auxiliary vectors of Sections E and G have $`\deg\tilde{u}<k'`$ and $`D'\in\mathbb{F}_p^{N_D}`$, and all padding is zero.
3. The answer of $H_3$ consists of mutually independent fields: $\gamma$ uniform bits that must be zero (the grinding), and positions and evaluation points that the whole batch shares.
4. The verifier accepts only for the batch fixed by the $H_3$ cell that it uses. It queries every chain cell and every opened cell, under the tag of its place, and compares the answers. It checks that each digest fills its slot in the next cell, along the chain and along each path from the drawn leaf to the cell that absorbs its root. Its checks on the batch and the opened data that involve no oracle are evaluated without error.

Our parameters leave $\lambda'=128-\gamma$ bits to the spot checks. If the commitment fixes only a list of $\Lambda$ batches, a union bound multiplies the $H_3$ terms of our theorems by $\Lambda$. We then need $\gamma+\lambda'=128+\log\Lambda$, which means more grinding or more calls.

**Cost.** We count $v$, the calls that the aggregator proves for each wallet. They are the cells of the chain from the first that absorbs roots up to $\beta$, and the opened cells.

### What binding means

The wallet's challenge should come after $u$ is determined, although nobody need be able to compute which $u$ that is. So a scheme names $\mathrm{Pin}(\beta)$, a word or $\bot$, as a function of the history before $\beta$ is queried and of all of $G$, queried or not. A wallet of a batch is *bad* if $u\ne\mathrm{Pin}(\beta)$. The event Win is that the verifier accepts a batch with a bad wallet, where accepting means that all checks of all wallets pass.

To define $\mathrm{Pin}(\beta)$, the schemes read the wallet's leaves out of the attacker's queries, in the usual way. For a history, a tag and a value $d$, the *preimage* is the first cell of the history with that tag and digest $d$, if there is one. In the history before $C$, follow preimages from $C$ back along the chain to the roots, and down the trees. This gives a partial word $`\mathcal{W}_C`$ of leaves, undefined where a preimage is missing. The *chain of $\beta$* is read in the same way from the history before $\beta$. An $H_3$ query is *regular* if all the chain cells of its batch were queried before it. Unless the attacker finds a collision or guesses a digest, what it later opens is what we have read.

**Lemma 5 (global event).** Let Bad be the event that one of these happens:

- two queried $H_1$ or $H_2$ cells have the same digest;
- the digest of a queried cell equals a slot of a cell queried earlier;
- for an irregular $H_3$ query, the first unqueried chain cell of its batch has the claimed digest.

Then $\Pr[\mathrm{Bad}]\le 2Q^2/2^{256}$. Outside Bad, an accepted batch comes from a regular query, each wallet's chain is the chain of its $\beta$, its cells were queried in order, and every leaf opened under $C$ equals the entry of $`\mathcal{W}_C`$.

*Proof.* The $\tau$-th query can hit at most $\tau-1$ earlier digests and $3(\tau-1)$ slots, which makes $`\sum_{\tau}4(\tau-1)=2Q^2-2Q`$ targets. For an irregular $H_3$ query, the unqueried cell and the claim are fixed by the history, which adds at most $Q$ targets. Each is hit with probability $2^{-256}$.

Acceptance makes every claimed answer true, so an accepted irregular query is in Bad. On an accepted chain or path, a cell differs from the cell that holds its digest, since their tags differ. Outside Bad the former was queried first, and is the only queried cell with that digest. So it is the preimage. Induct backward from $\beta$ and from $C$. ∎

**Charging.** We bound the remaining ways to win by charging each to one query. Suppose that for each time $\tau$ an event $`\mathcal{E}_{\tau}`$, which may use extra independent randomness, has probability at most $\psi$ given the history before $\tau$ and the cell queried at $\tau$. Then $`\Pr[\bigcup\mathcal{E}_{\tau}]\le Q\psi`$. Commit cells and $H_3$ cells have different tags, so each query is charged for one kind of event, and $\psi$ is the maximum over the kinds. Given the history and all of $G$, the answers of unqueried $H_1$, $H_2$ and $H_3$ cells are independent and uniform. Given the history alone, the unqueried cells of $G$ are independent too, with their own distribution.

The next lemma shows that this notion of binding is enough. A round-by-round sound protocol that sends $u$ in the clear stays sound when $u$ is bound in this way, at the added cost of $\Pr[\mathrm{Win}\cup\mathrm{Bad}]$.

**Lemma 6 (transfer).** Take a public-coin protocol in which the prover sends $u$ in the clear just before the challenge $\rho$. Suppose that it has a set of *doomed* partial transcripts such that the empty transcript of a false statement is doomed, a doomed full transcript is rejected, and from a doomed transcript and any next message, the challenge leaves the set with probability at most $\psi$. Compile it so that:

- the challenges are read, with the protocol's distribution, from the answers of chain cells, and the last one from the answer of $H_3$;
- $u$ is bound as above;
- outside Bad, the statement and every other message of an accepted run equal a function of the cell that gives the next challenge and the history before it.

Then a batch with a false statement is accepted with probability at most $Q\psi+\Pr[\mathrm{Win}\cup\mathrm{Bad}]$.

*Proof.* Condition on all of $G$. To each chain cell that gives a challenge, assign the partial transcript read from its chain of preimages in the history before it, with $u$ set to $\mathrm{Pin}(\beta)$ from $\beta$ on. Assign nothing if a preimage is missing or $\mathrm{Pin}(\beta)=\bot$. To a regular $H_3$ cell, assign the transcript of the first of its wallets whose assigned transcript is doomed.

Let $`\mathcal{E}_{\tau}`$ be the event that the cell queried at $\tau$ has a doomed transcript, and its answer leaves the doomed set. The assignment depends only on the history and $G$, and the answer is uniform given both, so charging gives $Q\psi$. Outside Win and Bad, the assigned transcripts of the wallets of the accepted batch are their real ones. Outside all the $`\mathcal{E}_{\tau}`$, a wallet with a false statement is doomed before the last challenge. So the first doomed wallet exists, stays doomed and is rejected. ∎

The same proof gives knowledge soundness. Suppose that every empty transcript is doomed, and that the bound $\psi$ holds whenever a fixed algorithm, which queries none of $H_1$, $H_2$ and $H_3$, fails to find a witness in the transcript and the next message. Add that failure to each $`\mathcal{E}_{\tau}`$, and to the choice of wallet at an $H_3$ cell. Outside Win, Bad and these events, a wallet on which the algorithm fails in every round is still doomed, with the algorithm failing, before the last challenge, so the batch is rejected. Hence, except with the same probability, running the algorithm on each round of the real transcripts of an accepted batch finds a witness for every wallet. The extractor must compute the batch and the messages from the history, but never $\mathrm{Pin}(\beta)$.

For zero knowledge we offer a sketch. Everything sent is a function of $u$ and the prefix, so zero knowledge should be kept if $u$ can be simulated and the prefix has enough min-entropy to program $\beta$.

### Three counts

Last come three standard bounds: on passing the spot checks, on the size of a list, and on matching digits by luck. In (b), the second bound is Johnson's, and the first is the crude one that the pin makes affordable.

**Lemma 7 (counting).**

(a) A word that agrees with $`\mathcal{W}_C`$ on $j$ leaves agrees with it at one independent uniform position in every stratum with probability at most $`(j/n^{*})^t`$.

(b) Suppose that distinct words of a family agree on fewer than $K$ of $n$ leaves. The number of them that agree with a partial word on at least $j\ge K$ leaves is at most $\binom{n}{K}/\binom{j}{K}$. If $j^2>n(K-1)$, it is also at most

```math
J(n,j,K)=\frac{n(j-K+1)}{j^2-n(K-1)}.
```

Both bounds are at least 1 for $j\le n$.

(c) Let $\varphi\le y\le 1$. A sum of $n$ independent bits, each 1 with probability at most $\varphi$, is at least $ny$ with probability at most $2^{-n\mathrm{KL}(y,\varphi)}$, where $\mathrm{KL}(y,\varphi)=y\log\frac{y}{\varphi}+(1-y)\log\frac{1-y}{1-\varphi}$.

*Proof.* (a) With $`j_{\sigma}`$ agreeing leaves in stratum $\sigma$, the probability is $`\prod j_{\sigma}/n_{\sigma}\le(j/t)^t/\prod n_{\sigma}`$, by the inequality of arithmetic and geometric means.

(b) Each word owns at least $\binom{j}{K}$ subsets of size $K$ of its agreement set, and no subset has two owners. For the second bound, trim the $L'$ agreement sets to size $j$, and let $\nu_x$ count those that contain $x$. Then $(L'j)^2\le n\sum\nu_x^2\le nL'(j+(L'-1)(K-1))$, which rearranges to $L'\le J$. The claim $J\ge 1$ is $nj\ge j^2$.

(c) This is Chernoff's bound. For $x\ge 1$, Markov's inequality gives $x^{-ny}(1+(x-1)\varphi)^n$. Take $x=y(1-\varphi)/(\varphi(1-y))$, or let $x\to\infty$ if $y=1$. ∎

## E. The Newton-chained pin

The pin has to tell apart the members of an enormous list in a few hash calls. It reads $u$ as a polynomial. At each evaluation point $a_j$, the wallet states the value, subtracts it, and divides the point out:

```math
u_0=u,\qquad y_j=u_{j-1}(a_j),\qquad u_j=\frac{u_{j-1}-y_j}{X-a_j}.
```

We call the $y_j$ the *Newton values* of $u$. For example, $u=X^2+1$ has $y_1=5$ at $a_1=2$, which leaves $u_1=X+2$. At $a_2=4$ it has $y_2=6$, which leaves $u_2=1$. The rival $X+3$ also gives 5 at the first step, but gives 1 at the second. Undoing the steps yields

```math
X^2+1=5+(X-2)\big(6+(X-4)\cdot 1\big).
```

So given the last quotient, one identity checks all the values. It needs no division, and holds even if two evaluation points coincide.

The evaluation points come four at a time, from successive hash calls. An attacker who could retry each call separately might win back nearly 128 bits from every one of them. So we leave it nothing to vary. Once the commit cell is fixed, each word determines its whole chain, and the only way to retry with that word is to start over from another commit cell.

**Construction.** Read $u$ injectively as a polynomial of degree below $k'$, over a field $F$ whose elements each have one canonical 128-bit encoding. Fix the number $o\ge 1$ of calls. An $H_2$ answer is cut into four 128-bit strings. Each string is parsed to an element of $F$ or rejected, and gives any one element with probability at most $2^{-\lambda_F}$.

1. The answer of the commit cell $C_0=C$ gives $a_1,\ldots,a_4$.
2. For $1\le r\le o$, the cell $C_r$ has round tag $r$, and holds the digest of $`C_{r-1}`$ and the encodings of $`y_{4r-3},\ldots,y_{4r}`$. It has no free field. For $`r<o`$ its answer gives $`a_{4r+1},\ldots,a_{4r+4}`$, and $C_o$ is the challenge cell $\beta$.
3. If a string is rejected, the wallet restarts with the next nonce in the tweak of $C$. The verifier accepts any nonce, since a different nonce only makes a different commit cell.
4. The batch holds $u$ and a polynomial $\tilde{u}$ of degree below $k'$, which is $`u_{4o}`$ if the parties are honest.

The aggregator's challenge includes an element $z\in F$, which takes each value with probability at most $2^{-\lambda_F}$. The verifier checks that every $y_j$ is canonically encoded, that no evaluation point is rejected, and that

```math
u(z)=y_1+(z-a_1)\big(y_2+\cdots+(z-a_{4o-1})(y_{4o}+(z-a_{4o})\tilde{u}(z))\cdots\big).
```

Each scheme supplies a set of words $\mathrm{List}(C)$, as a function of the history before $C$ and all of $G$. A chain *carries* a word if its $y_j$ are the word's Newton values at its evaluation points. We define $\mathrm{Pin}(\beta)$ as the unique member of $\mathrm{List}(C)$ that the chain of $\beta$ carries. It is $\bot$ if there is no chain, or no such member, or more than one. Put $\varepsilon=(k'-1)2^{-\lambda_F}$ and $\varepsilon_z=(k'+4o)2^{-\lambda_F}$.

**Lemma 8 (pin).**

(i) For each commit cell $C$ there is an event $\mathcal{X}(C)$ such that, outside Bad and $\mathcal{X}(C)$, no accepted chain from $C$ carries two members of $\mathrm{List}(C)$. Given the history before $C$ and all of $G$,

```math
\Pr[\mathcal{X}(C)]\le\binom{|\mathrm{List}(C)|}{2}\prod_{j=1}^{4o}\frac{(k'-j)_{+}}{2^{\lambda_F}}\le|\mathrm{List}(C)|^2\varepsilon^{4o}/2.
```

(ii) If the chain does not carry $u$, then for every $\tilde{u}$ the check at $z$ passes with probability at most $\varepsilon_z$. With the honest $y_j$ and $\tilde{u}$, it always passes.

*Proof.* (i) Let $`H^{*}`$ equal $H_2$ on the cells not queried before $C$, and be freshly sampled on the others. Given the history before $C$ and all of $G$, the list is fixed and $`H^{*}`$ is a uniform function. The *ideal chain* of $u$ is the sequence $`C_0,\ldots,C_{o-1}`$ that an honest wallet would compute from $C$ with $`H^{*}`$. Each of its cells is determined by $u$ and the earlier answers, because encodings are canonical and there is no free field. The cells have distinct tags, so their answers are independent and uniform.

Order the list. Let $\mathcal{X}(C)$ be the event that, for some members $`u<u'`$, the ideal chain of $u$ has no rejection, and $u$ and $u'$ have the same Newton values at its evaluation points. Put $\delta_0=u-u'$. Equal values mean that $`\delta_{j-1}(a_j)=0`$ for each $j$, where $`\delta_j=\delta_{j-1}/(X-a_j)`$ stays nonzero. Given $`a_1,\ldots,a_{j-1}`$, the polynomial $`\delta_{j-1}`$ has at most $k'-j$ roots, so step $j$ succeeds with probability at most $`(k'-j)_{+}2^{-\lambda_F}`$. Multiply over the steps, and sum over the pairs.

Outside Bad, the cells of an accepted chain were queried in order (Lemma 5). So none of its cells from $C$ on was queried before $C$, and $`H^{*}=H_2`$ on them. If the chain carries $`u<u'`$, induction on $r$ shows that it is the ideal chain of $u$, so $\mathcal{X}(C)$ holds.

(ii) The two sides are the values at $z$ of polynomials of degree below $k'+4o$. If these polynomials are equal, setting $X=a_1$ gives $y_1=u(a_1)$. Subtract it, divide by $X-a_1$ and induct, to see that the chain carries $u$. Otherwise they agree at fewer than $k'+4o$ elements. The honest identity is $`u_{j-1}=y_j+(X-a_j)u_j`$, unrolled. ∎

In Lean, both counts of Lemma 8 are proved for a uniform tree of fresh answers beneath a single commit cell. Passing from that tree to the random oracle, which uses Lemma 5, is proved on paper.

**Bits per call.** We take $F=\mathrm{GF}(2^{128})$, or $`F=\mathbb{F}_{p^8}`$ with $p=65{,}521$, rejecting any string that has a 16-bit limb of $p$ or more. Either way $\lambda_F=128$ and $k'\le 4{,}481$, so a call is worth $\log\varepsilon^{-4}>463.4$ bits. In the prime case a chain restarts with probability $1-(p/2^{16})^{32o}$, which is 5 to 9% for $o$ from 7 to 13. A rejected $z$, in 0.2% of challenges, makes the aggregator grind again.

Lemma 8 treats the chain as a single attempt. A round-by-round analysis must let the attacker retry each call, so it asks only that each call shrink the list.

**Lemma 9 (round-by-round form).** Let $T'\ge T\ge 1$ be integers, and suppose that at most $T'$ members of the list match all the values sent so far. Over four fresh evaluation points, the probability that some choice of the next four values matches more than $T$ of them is at most $\binom{T'}{2}\varepsilon^4/\binom{T+1}{2}\le(T'/T)^2\varepsilon^4$.

*Proof.* As in Lemma 8, two surviving members agree on four more values with probability at most $\varepsilon^4$. More than $T$ survivors make at least $\binom{T+1}{2}$ agreeing pairs. Apply Markov's inequality. ∎

At an error of $2^{-134}$ per round, each call takes 329 bits off $2\log T$, rather than 463. In exchange, free fields become harmless.

## F. Tree and pin

The first scheme needs nothing more. A word off the list agrees with too few leaves to have much hope with the spot checks, and among the words on the list, the pin lets only one through.

**Construction.** The leaves are the symbols of a code applied to $u$. The wallet builds the trees, absorbs their roots, answers the pin and uploads $u$. The aggregator runs an *admission check* outside the circuit. From $u$ and the prefix, it recomputes the trees, the chain and $\tilde{u}$, and compares the chain with the wallet's. It is this check that requires the least nonce with no rejection. The verifier opens one uniform leaf in each stratum, checks that it decodes to the symbol of $u$, and checks the pin. So

```math
v=tw+\sum h_{\sigma}+\lceil t/2\rceil+o.
```

**Theorem 4 (tree and pin).** Suppose that, for every partial word of leaves, at most $L$ words agree with it on $A$ leaves or more. Then

```math
\Pr[\mathrm{Win}\cup\mathrm{Bad}]\le Q\max\Big(2^{-\gamma}\max\big((A/n^{*})^t,\varepsilon_z\big),\ L^2\varepsilon^{4o}/2\Big)+2Q^2/2^{256}.
```

*Proof.* Let $\mathrm{List}(C)$ be the words that agree with $`\mathcal{W}_C`$ on at least $A$ leaves, and charge $\mathcal{X}(C)$ to $C$. At a regular $H_3$ query, every $\beta$ and $C$ of the batch has been queried, so the history fixes the first bad wallet. Charge to this query the event that the $\gamma$ bits are zero and, for that wallet, either

- $u$ is not listed, but agrees with $`\mathcal{W}_C`$ at the drawn positions; or
- $u$ is listed and the chain does not carry it, but the check at $z$ passes.

Which case applies is fixed before the challenge, and Lemmas 7(a) and 8(ii) bound their probabilities.

Now suppose that Win holds outside Bad. By Lemma 5 the query is regular, and the first bad wallet's opened leaves are those of $`\mathcal{W}_C`$. If the charged event fails, then $u$ is listed and the chain carries it. Since $u\ne\mathrm{Pin}(\beta)$, the chain carries a second member too, so $\mathcal{X}(C)$ holds. ∎

Lean proves the step for one commit cell and one challenge. The leaves are fixed, the answers below $C$ are drawn, the attacker picks $u$, the $y_j$ and $\tilde{u}$ by any rule, and then the positions and a uniform $z$ are drawn. The checks pass with $u\ne\mathrm{Pin}(\beta)$ with probability at most $`L^2\varepsilon^{4o}/2+\max((A/n^{*})^t,\varepsilon_z)`$. Lemma 5, grinding and the charging of queries are on paper.

**With a Reed–Solomon code.** Any characteristic will do, and we use 2. Write $u$ as $8+16w$ polynomials over $\mathrm{GF}(2^{32})$, each with $K=\lceil M/(256+512w)\rceil$ coefficients. A leaf is the column of their values at one position, and every bit string is a canonical encoding. Distinct words agree on fewer than $K$ leaves, so Lemma 7(b) gives $L$. The 191 calls of the opening are 22 for leaves, 137 for paths, 11 for roots and 21 for the pin. For this scheme, with 17 strata of 729 leaves and 5 of 2,187, Lean evaluates the bound above to at most $2^{-104}$. The pin's term, which grinding does not lower, is at most $2^{-566}$, so 24 bits of grinding bring the charge to one query in Theorem 4 to at most $2^{-128}$.

**With the multiplicity code.** The leaves are the symbols $E_x(u)$ at $n\le p$ positions. A partial word is a set of at most $n$ points, so Theorem 1 with $N=n$ gives $L$. In the same setting, this takes one more opening but only 3 pin calls.

## G. Short digests, tree and pin

Opening a leaf has just cost us about seven calls, whereas checking a digit costs one. But digits alone bind nothing: a cheater who may choose them after the challenge will simply compute the right ones for any $u$. So the trees must tie down the digits. The saving is that they need only do so approximately, with no pin on the digits at all.

**Construction.** Let $`u\in\mathbb{F}_p^k`$ be a word of a code $E$ with symbols in $`\mathbb{F}_p^m`$, each with one canonical $B$-bit encoding $\langle\cdot\rangle$.

1. *Digits.* The wallet computes $G(i,\langle E_i(u)\rangle)$ at each of the $n_0$ positions, and packs these digits injectively into a vector $`D\in\mathbb{F}_p^{N_D}`$. An element holds three digits of radix 40 or two of radix 255, since $40^3$ and $255^2$ are below 65,521. For any $`D'\in\mathbb{F}_p^{N_D}`$, digit $i$ is read from its element, and is undefined if that element is not a valid packing. The digit is *right* for $u$ if it equals $G(i,\langle E_i(u)\rangle)$.
2. *Trees.* Put $k_1=\lceil N_D/m\rceil$ and $K=\lceil k/m\rceil+k_1$, and form $m$ polynomials of degree below $K$. Their $k_1$ lowest coefficients hold $D$, with zero padding only in coefficient $k_1-1$. The others hold $u$, padded with zeros. A leaf is the column of their values at one of $n$ distinct field elements, so $w=1$. If $n>p$, we use $m/2$ polynomials over $`\mathbb{F}_{p^2}`$. Any fixed map may decode a leaf's bits to a column.
3. *Pin.* The wallet absorbs the roots, answers the pin on $u$ alone, obtains $\rho$ and uploads $u$.
4. *Admission check.* This is as in Section F, with the aggregator also recomputing $D$.
5. *Batch.* For each wallet the batch holds $u$, $\tilde{u}$, the claimed digits $D'$ and the chain. The aggregator's challenge gives $t_0$ independent uniform positions among the $n_0$, one uniform leaf in each stratum, and $z$. The verifier checks that those $t_0$ digits of $D'$ are right for $u$, querying $G$ at the canonical cells. It also checks that the $t$ opened leaves decode to the columns of $(u,D')$, and checks the pin.

So $`v=t_0+t+\sum h_{\sigma}+\lceil t/2\rceil+o`$. In both schemes, a wallet that passes the admission check has the honest data, which pass whichever checks are drawn. Hence any set of admitted wallets can be aggregated with no further contact, and none is dropped.

### Why it binds

Take the opening's example, with 161 calls at blow-up 32. It has 13,446 digits of radix 255 and 9,234 leaves, and checks 47 digits and 14 leaves. What does a pair $(u,D')$ need in order to pass with probability above $2^{-104}$? If it agrees with 50 leaves or fewer, the openings alone rule that out. With 141 leaves it needs about 74% of its digits right, and with 2,921 it needs about 30%. Beyond that, Johnson's bound leaves so few words that we can list them all. Below it, we call a pair *rich* if it has enough right digits for its number of agreeing leaves.

The leaves restrict the choice of $D'$, because once $u$ is given, any $k_1=141$ agreeing leaves determine it. So a word has at most $`\binom{9{,}234}{141}<2^{1048}`$ candidates for $D'$ that agree with so many. This is a small number beside the odds against matching thousands of digits by luck. With 51 to 140 agreeing leaves there can be far more candidates, up to about $2^{69{,}000}$. But the share of right digits needed then climbs toward 100%, and the odds against it stay ahead.

Now fix the leaves, and suppose that the attacker goes on querying. Look at a word at the moment when its 2,308th symbol is queried. Even if all of those digits are right, they make only 17%, and each of the others is right with probability at most 1/255. By Theorem 1, fewer than $2^{6400}$ words can cross this mark from now on, and it is very unlikely that any of them is lucky enough to have a rich candidate. A less covered word that the attacker picks for its batch fares no better. So if it uses a rich pair, the word was almost surely well covered before the leaves were fixed, and we can put it on the pin's list.

The same reasoning thins the list, since we need only list words that have a rich candidate. Those with little more than 2,308 queried symbols almost never do, and Theorem 1 bounds the better covered ones more tightly: fewer than $2^{2400}$ words have 3,784 queried symbols, or 28%. [We compute](../../code/short-proofs/multiplicity-code-binding/exact_rows.py) that the expected length of the list is below $2^{2420}$. That takes 11 pin calls, where $2^{6400}$ words would take 28.

The theorem makes this count for each of $R$ ranges of agreement, called *bands*. In band $g$, a word has at most $2^{d_g}$ candidates, and a rich pair has more than $a_g$ right digits.

**Theorem 5 (short digests).** Fix $\theta,\lambda'>0$ and the following data.

- *Thresholds.* Let $I\ge 2$ and $`1\le A=A_1<\cdots<A_{I-1}\le A_I=n_0`$, with $n'=n_0-A>0$. Let $E$ be $(Q,A_i,L_i)$-recoverable, with $L_i\ge 1$, for $`1\le i<I`$.
- *High agreement.* Let $`K\le A_{\star}\le n`$ with $`A_{\star}^2>n(K-1)`$, and put $`L_0=J(n,A_{\star},K)`$.
- *Candidates.* For $`1\le j<k_1`$, let $2^{d(j)}=\binom{n}{j}p^{N_D-mj}$. For $j\ge k_1$, let $2^{d(j)}$ be either bound of Lemma 7(b), with $k_1$ in place of $K$.
- *Bands.* Take integers $`0=j_0<\cdots<j_R=A_{\star}`$. For $`0\le g<R`$, put $d_g=d(j_g+1)$ and $`a_g=n_0\big(2^{-\lambda'}(n^{*}/j_{g+1})^t\big)^{1/t_0}`$.

Assume the *band condition*: for each $g$, either $a_g\ge n_0$, or $y_g=(a_g-A)/n'$ satisfies

```math
y_g\ge\varphi\qquad\text{and}\qquad n'\,\mathrm{KL}(y_g,\varphi)\ge\log L_1+d_g+\theta+\log R.
```

Put $\eta=I\varepsilon^{4o}/2$, $\pi_0=1$ and, for $`1\le i<I`$,

```math
\pi_i=\min\Big(1,\ \sum_g2^{d_g}\Pr\big[\mathrm{Bin}(n_0-A_{i+1},\varphi)>a_g-A_{i+1}\big]\Big).
```

Then $\Pr[\mathrm{Win}\cup\mathrm{Bad}]\le Q\max(\psi_1,\psi_2)+2Q^2/2^{256}$, where

```math
\psi_1=2^{-\gamma}\max(2^{-\lambda'},\varepsilon_z)+n_b2^{-\theta}/L_1,\qquad\psi_2=2^{-\theta}+\sum_{0\le i<I}\min\big(\sqrt{\eta}\,L_i\pi_i,\ \eta L_i^2\pi_i\big).
```

*Proof.* We charge $\psi_2$ to each commit cell and $\psi_1$ to each regular $H_3$ query. Fix a commit cell $C$. The *agreement* of $(u,D')$ is the number of leaves at which its column is the decoding of $`\mathcal{W}_C`$. The pair is in band $g$ if its agreement lies in $`(j_g,j_{g+1}]`$. It is rich if it is in some band $g$ and $D'$ has more than $a_g$ right digits, whether or not their cells have been queried. The *coverage* of $u$ at a given time is the number of positions $i$ at which $(i,\langle E_i(u)\rangle)$ has been queried, and one query raises it by at most 1. The canonical queries to $G$ are at most $Q$ points, so at most $L_i$ words ever reach coverage $A_i$.

*Candidates.* For fixed $u$, at most $2^{d(j)}$ vectors $D'$ have agreement at least $j$. For $`j<k_1`$, choose $j$ agreeing leaves, and the entries of $D'$ above the $j$ lowest coefficients. There are $N_D-mj$ such entries, since the $j$ lowest coefficients hold no padding. A Vandermonde system then fixes the $j$ lowest coefficients of each polynomial. For $j\ge k_1$, two candidates differ by polynomials of degree below $k_1$, so Lemma 7(b) applies. Hence band $g$ has at most $2^{d_g}$ candidates, and $d_g\ge 0$.

*Tail bound.* Suppose that a history fixes $u$ and $D'$, and that $u$ has coverage at most $a\le n_0$. The unqueried cells of $u$ are distinct, and each independently gives a right digit with probability at most $\varphi$. Counting $a$ cells as right, among them all the queried ones, the number of right digits is stochastically at most $a+\mathrm{Bin}(n_0-a,\varphi)$. For $a=A$, Lemma 7(c) and the band condition show that it exceeds $a_g$ with probability at most $2^{-\theta-d_g}/(L_1R)$. If $a_g\ge n_0$, the probability is 0.

*The list.* $\mathrm{List}(C)$ is a union of $I$ classes, of sizes $N_i$. Class 0 holds the words that have some $D'$ with agreement at least $`A_{\star}`$. Distinct pairs agree on fewer than $K$ leaves, so $N_0\le L_0$. For $i\ge 1$, class $i$ holds the words that have a rich $D'$, and whose coverage before $C$ lies in $`[A_i,A_{i+1})`$, with $n_0$ included when $i=I-1$. So $N_i\le L_i$, and the list is a function of the history before $C$ and all of $G$. The tail bound with $`a=A_{i+1}`$, and a union over bands and candidates, give $\mathbb{E}[N_i]\le L_i\pi_i$ given the history before $C$.

*Charges to $C$.* First we charge $\mathcal{X}(C)$. By Lemma 8 and $(\sum N_i)^2\le I\sum N_i^2$, its probability given all of $G$ is at most

```math
\min\Big(1,\eta\sum_iN_i^2\Big)\le\sum_i\min(1,\eta N_i^2).
```

Use $\min(1,x^2)\le x$ or $N_i^2\le L_iN_i$ in each term, and average over $G$. This gives the sum in $\psi_2$.

We also charge the event $\mathcal{Y}(C)$ that some word whose coverage reaches $A$ after $C$ has a rich $D'$. Order the words that reach $A$ after $C$ by the time at which they do so, breaking ties in a fixed way. For $r\le L_1$, the $r$-th word, if it exists, is fixed by the history up to that stopping time. Its coverage is then exactly $A$, and its candidates are fixed because $`\mathcal{W}_C`$ is. A union over $r$, bands and candidates gives

```math
\Pr[\mathcal{Y}(C)]\le L_1\sum_g2^{d_g}\cdot 2^{-\theta-d_g}/(L_1R)=2^{-\theta}.
```

*Charges to a regular $H_3$ query.* First we charge the event $\mathcal{Z}$ that some wallet of the batch has a rich pair whose coverage is still below $A$. The history fixes each pair and its band, so $\Pr[\mathcal{Z}]\le n_b2^{-\theta}/L_1$. Next, given the history and all of $G$, the first bad wallet is fixed and the challenge is uniform. We charge the event that the $\gamma$ bits are zero and this wallet *slips through*, in one of two exclusive ways.

- Its $u$ is listed and the chain does not carry it, but the check at $z$ passes. This has probability at most $\varepsilon_z$.
- Its $u$ is not listed, and $(u,D')$ is in a band $g$ and not rich, but the $t_0$ digits are right and the $t$ columns agree with $`\mathcal{W}_C`$. This has probability at most $`(a_g/n_0)^{t_0}(j_{g+1}/n^{*})^t=2^{-\lambda'}`$.

*Conclusion.* Suppose that Win holds outside Bad, and take the first bad wallet of the accepted query, which is regular. If $u$ is listed, then as in Theorem 4 the wallet slips through or $\mathcal{X}(C)$ holds. Otherwise the agreement is below $`A_{\star}`$. It is positive because the opened leaves agree, so the pair is in a band. If the pair is not rich, the wallet slips through. If it is rich, then $u$ had coverage below $A$ before $C$, or it would be listed. So its coverage either reached $A$ between $C$ and the query, which is $\mathcal{Y}(C)$, or is still below $A$, which is $\mathcal{Z}$. ∎

### The proof needs canonical encodings

Since limbs have 16 bits and $p=65{,}521$, every value below 15 has two encodings. For the sake of argument, assume our verifier did not range-check the inputs of $G$. The word $\prod_x(X-x)^7$, over 5,120 positions $x$, has degree $`35{,}840<k`$, and at those positions its symbols start with seven zeros. An attacker would then have $2^7=128$ cells to try at each position, and with radix 40 would hit a given digit with probability $1-(39/40)^{128}\approx 0.96$. When $n_0=17{,}928$, fewer than $2^{20}$ queries would then match, on average, 29.2% of any given digits, compared with the 2.5% expected otherwise, and the tail bound would break down. In the same way, if either the pin's values or its evaluation points go unchecked, each of 32 limbs loses a bit, and a call is then worth 431 bits.

The range checks apply to $48t_0+64o$ limbs, between 1,400 and 4,100 with our parameters. As $p=2^{16}-15$, a limb lies out of range if and only if its top 12 bits are all 1 and its low four are not all 0. Over bits the test needs 15 AND gates, equal in weight to 2 to 6 calls altogether. Over $`\mathbb{F}_p`$ the cost is an extra element per limb, below half a call in total (the weight of a call is given in Section H). Every element of $D'$ that a digit is read from must also be verified as a valid packing.

### The saving grows with the security parameter

At a constant blow-up, an opening in the Reed–Solomon tree is worth a constant number of bits, but its path has logarithmic length. With short digests, the trees need only catch pairs that agree with a vanishing share of the leaves, since the digits are so much shorter than $u$. Each opening is then worth logarithmically many bits, which pays for its path.

**Corollary 6 (asymptotic form).** Scale the model to $B=6\lambda$, digests of $2\lambda$ bits, $H_2$ answers of $4\lambda$ bits, $Q\le 2^{\lambda}$, $\gamma=0$ and $n_b\le L_1$, and check the pin's identity at two independent evaluation points. For $216\lambda^3\le M\le\lambda^5$, short digests have error $O(Q/2^{\lambda})+2Q^2/2^{2\lambda}$ with $v=O(\lambda)$ and $n_0+n=O(\kappa)$. For the Reed–Solomon tree with $n=O(\kappa)$ and $w=1$, the bound of Theorem 4 reaches $Q/2^{\lambda}$ only with $v=\Omega(\lambda\log\lambda)$.

The last claim is a limit of Theorem 4, and leaves open that another analysis or another tree does better.

*Proof.* The proofs above do not use the widths, and a second evaluation point replaces $\varepsilon_z$ by $\varepsilon_z^2$.

*The code.* Take $k\le p\le 2k$ and $M=k\log p$. Then $\log p=\Theta(\log\lambda)$, $m=\lfloor B/\log p\rfloor=\Theta(\lambda/\log\lambda)$ and $\kappa\ge B^2$. Encode a symbol or column as an integer below $p^m\le 2^B$, in base $p$. Corollary 2 with $\delta=1/6$, $c=7$ and $\zeta=7/36$ gives $A=\lceil 7\kappa\rceil$ and $\log L_1=O(\lambda p^{7/36})=o(\kappa)$. Put $n_0=4A$, which is below $m\kappa\le p$. Take $\varphi=1/16$ with one digit per element, so that $k_1=O(\kappa/m)$ and $K=\Theta(\kappa)$.

*The bands.* Put $\lambda'=\theta=t_0=\lambda$ and $I=2$. Take $t$ equal strata with $4K\le n\le 5K$, so that $`n^{*}=n\le p`$, and $`A_{\star}=\lceil 3n/4\rceil`$, so that $L_0=O(1)$. Use two bands, with ends $0$, $k_1$ and $`A_{\star}`$. Since $\log(n/k_1)=\Omega(\log\lambda)$, some $t=O(\lambda/\log\lambda)$ has $(n/k_1)^t\ge 2^{\lambda}$, and hence $a_0\ge n_0$. The heights are $O(\log\lambda)$. In band 1 we have $a_1\ge n_0/2$, so $y_1\ge 1/3$ and $n'\mathrm{KL}(y_1,\varphi)=\Omega(\kappa)$, while $d_1\le\log\binom{n}{k_1}=o(\kappa)$. So the band condition holds.

*The pin.* Take $`F=\mathbb{F}_{p^e}`$ with $e=\lfloor\lambda/\lceil\log p\rceil\rfloor$, and evaluation points with limbs of $\lfloor\log p\rfloor$ bits. Then $\lambda_F/\lambda\to 1$, so $\varepsilon,\varepsilon_z\le 2^{-\lambda/2}$. Hence $\eta L_1^2\le 2^{-\lambda}$ after $O(1+\log L_1/\lambda)=O(\lambda^{35/36})$ pin calls.

*The Reed–Solomon tree.* Agreeing with the zero word on $A$ fixed leaves imposes $BA$ binary linear conditions, so $L\ge 2^{M-BA}$. Also $\varepsilon^{4o}\ge 2^{-4\lambda o}$, because evaluation points are parsed from $\lambda$-bit strings. So either $v\ge o=\Omega(\kappa)$, or $A\ge\kappa/2$. In the second case, $`n^{*}\le n=O(\kappa)`$ forces $t=\Omega(\lambda)$. The paths cost $`\sum h_{\sigma}\ge t\log_3(n^{*}/t)`$, where $`n^{*}\ge A=\Omega(\lambda^2)`$. This is $\Omega(\lambda\log\lambda)$, unless $t\ge\lambda\log\lambda$ already. ∎

## H. Parameters

Throughout, $M=573{,}440$. Grinding 24 bits leaves $\lambda'=104$, and grinding 44 leaves $\lambda'=84$. At blow-up $b$, the leaves and hashed symbols together fill at most $747b$ blocks of $B$ bits. Our searches are not exhaustive, so smaller counts may exist.

### Short digests

We take $\theta=134$, $`A_{\star}=\lceil 1.02\sqrt{nK}\rceil`$, and $\varphi$ equal to the inverse of the radix. The thresholds are all the certified columns of Section B that have at most the stated $s$, and $A_i\le n_0$. The bands end at $\lfloor k_1x/16\rfloor$ for $x\le 16$, and then go up in steps $j\mapsto\lfloor 1.06j\rfloor+1$. We bound the tails in $\pi_i$ by Lemma 7(c), and [evaluate Theorem 5](../../code/short-proofs/multiplicity-code-binding/exact_rows.py) in double precision, from the exact thresholds. The *margin* is the amount by which $\lambda'$ could rise before the band condition fails.

| $\lambda'$; $b$ | Calls $v$ | $n_0$; radix; $s$ | Strata | $t_0$; $t$; $`\sum h_{\sigma}`$; $o$ | Margin (bits) | Hashes outside the circuit |
| --- | --- | --- | --- | --- | --- | --- |
| 104; 16 | 193 | 10,458; 255; 200 | 4 of 27, 17 of 81 | 68; 21; 80; 13 | 0.06 | 12,700 |
| 104; 32 | 161 | 13,446; 255; 200 | 2 of 243, 12 of 729 | 47; 14; 82; 11 | 0.91 | 27,300 |
| 104; 64 | 148 | 17,928; 255; 150 | 1 of 729, 11 of 2,187 | 36; 12; 83; 11 | 0.21 | 55,100 |
| 104; 256 | 137 | 26,892; 40; 120 | 1 of 6,561, 8 of 19,683 | 33; 9; 80; 10 | 0.07 | 273,000 |
| 104; 1,024 | 130 | 35,856; 40; 120 | 7 of 59,049, 1 of 177,147 | 28; 8; 81; 9 | 0.26 | 922,000 |
| 84; 16 | 160 | 8,964; 255; 200 | 3 of 81, 11 of 243 | 59; 14; 67; 13 | 0.68 | 13,400 |
| 84; 24 | 143 | 13,446; 255; 200 | 14 of 243 | 41; 14; 70; 11 | 1.40 | 18,600 |
| 84; 32 | 135 | 14,940; 255; 200 | 2 of 243, 10 of 729 | 36; 12; 70; 11 | 1.29 | 26,600 |
| 84; 48 | 128 | 17,928; 40; 120 | 3 of 729, 7 of 2,187 | 37; 10; 67; 9 | 0.04 | 44,200 |
| 84; 64 | 122 | 26,892; 40; 120 | 1 of 729, 9 of 2,187 | 29; 10; 69; 9 | 0.09 | 57,500 |
| 84; 128 | 117 | 35,856; 40; 150 | 1 of 2,187, 8 of 6,561 | 25; 9; 71; 7 | 1.73 | 118,000 |
| 84; 256 | 113 | 35,856; 40; 150 | 3 of 6,561, 5 of 19,683 | 24; 8; 69; 8 | 0.04 | 213,000 |
| 84; 1,024 | 108 | 47,808; 40; 120 | 7 of 59,049 | 20; 7; 70; 7 | 0.37 | 668,000 |

Every row has $s\ge 120$, so $\log L_1>3{,}839$ and $\psi_1\le 2^{-128}+n_b2^{-3900}$. Every row also has $\psi_2\le 2^{-129}$. This gives the opening's bound of $`1.01\,Q/2^{128}+2Q^2/2^{256}`$, whose factor 1.01 absorbs the term in $n_b$ for any batch of up to $2^{3700}$ wallets.

The rows have little to spare. If the aggregator's commitment fixes only a list of $\Lambda=2$ batches, at the same grinding, then the ten rows with a margin below 1 bit miss the bound, and the other three need one or two more pin calls to keep $\psi_2$ small. The margins do easily cover the sampling of positions. The theorem takes them to be uniform, and reducing 64 random bits to each leaves a relative bias below $2^{-46}$. A digit is reduced in the same way, which raises $\varphi$ slightly above the inverse of the radix. [From 24 random bits on](../../code/short-proofs/multiplicity-code-binding/exact_rows.out), every row keeps $\psi_2\le 2^{-129}$ and its margin to within 0.001 bits, but with 8 bits twelve of the thirteen rows fail the band condition. The prototype reduces 64.

### Trees

For Theorem 4 we take $`A=\lfloor n^{*}2^{-\lambda'/t}\rfloor`$ and $o=\lceil(2\log L+127)/463.4\rceil$. Each query is then charged at most $2^{-128}$, which again gives the opening's bound. We search over strata of two heights, and over leaves with $w\le 4$. A longer leaf costs more to open, but shortens the list. For example, the Reed–Solomon tree reaches 161 calls at $\lambda'=84$ and $b=32$ with $w=2$, $t=17$, $`\sum h_{\sigma}=105`$, $n=14{,}340$, $A=451$, $\log L=2{,}847$ and $o=13$.

| Calls with 44 bits of grinding, at blow-up | 16 | 24 | 32 | 48 | 64 | 128 | 256 | 1,024 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Johnson-radius tree | 287 | 276 | 255 | 252 | 239 | 227 | 212 | 195 |
| Folded Reed–Solomon tree, constant list | 219 | 211 | 204 | 200 | 198 | 190 | 189 | 189 |
| Folded Reed–Solomon tree, long list | 199 | 180 | 172 | 161 | 156 | 143 | 134 | 121 |
| Multiplicity tree, Kopparty's weights | 180 | 164 | 158 | 146 | 142 | 133 | 126 | 116 |
| **Reed–Solomon tree and pin** | 175 | 166 | 161 | 156 | 148 | 143 | 137 | 130 |
| Multiplicity tree, weights of Lemma 1 | 170 | 156 | 152 | 140 | 139 | 128 | 123 | 114 |
| **Short digests** | 160 | 143 | 135 | 128 | 122 | 117 | 113 | 108 |
| Hypothetical tree at capacity | 157 | 146 | 142 | 133 | 130 | 121 | 113 | 104 |
| Reed–Solomon tree, round by round (sketched below) | 189 | 179 | 171 | 167 | 160 | 154 | 149 | 140 |

[One script](../../code/short-proofs/multiplicity-code-binding/rows.py) gives the Reed–Solomon, Johnson-radius and hypothetical trees. The Johnson-radius tree is Theorem 4 with $L=J(n,A,K)$ and $o=1$. The hypothetical tree is credited with error $`(M/((256+512w)n^{*}))^t`$, and has no pin.

[The multiplicity trees](../../code/short-proofs/multiplicity-code-binding/multiplicity_trees.py) keep $w=1$. They use Theorem 1 with $N=n$, $W=0$ and $s\le m$, and need 2 to 5 pin calls. From $b=128$ on they have more than 65,521 leaves, so they take $p=2^{17}-1$ or $2^{19}-1$, with two 256-bit evaluation points per pin call.

[The folded trees](../../code/short-proofs/multiplicity-code-binding/folded_trees.py) put $m$ consecutive values of one polynomial with $k$ coefficients in each leaf, and use published bounds with a parameter $s\le m$. The first works at Guruswami and Wang's agreement of $(n+sk/(m-s+1))/(s+1)$, in the smallest binary field that fits. There Chen and Zhang (STOC 2025) show that the list has at most $s$ words, so one pin call suffices (see Theorem 4.12 in [Li et al.](https://eprint.iacr.org/2026/2133)). The second works over $\mathrm{GF}(2^{32})$ with Guruswami and Rudra's condition $A^{s+1}(m-s+1)^s>nk^s$, which leaves a list below $2^{32s}$ and needs one or two pin calls. From $b=256$ on it is the best of our proved schemes in a binary field. That also holds with 24 bits of grinding, where it takes 162 and 148 calls at $b=256$ and 1,024, against 163 and 153.

**Other points of comparison.** Compact hashing modes, such as those of [Dodis, Khovratovich, Mouha and Nandi](https://eprint.iacr.org/2021/373) and [Andreeva, Bhattacharyya and Roy](https://eprint.iacr.org/2021/573), could hash $u$ whole in under 1,120 calls, though not far below 900. Against unlimited computation, 128-bit collision resistance limits a call to roughly $768-128$ bits of message, by [Stam](https://doi.org/10.1007/978-3-540-85174-5_22)'s bound (proved by [Steinberger, Sun and Yang](https://eprint.iacr.org/2012/451)). At the other extreme, [random maps too large to write down](spot-check-binding-calls.md) bind $2^{19}$ bits in 42 calls at $\lambda'=84$, though to a list rather than to one string. In that page's model, again against unlimited computation, a scheme with under $2^{43}$ hashes must prove at least 15, or 25 if its checks are independent.

### Costs outside the count

**Grinding.** Computing many hashes together on one core of an Intel Xeon Platinum 8375C with AVX-512, the prototype [spends](../../code/short-proofs/multiplicity-code-binding/times.out) 12 ns on each. At that speed, 24 bits of grinding need 0.2 s per batch, and 44 bits around 60 core-hours.

**Encoding.** Both the wallet and the admission check encode $u$, compute the hashes in the short-digest table's last column and answer the pin. On that core the prototype does this in 5.5 ms for the 161-call scheme. Of that time, 2.9 ms goes to the digits and approximately 1 ms each to the trees and the pin. When 44 bits of grinding are used, the work needs 5.7 ms at $b=32$ and 66 ms at $b=1{,}024$, for 135 and 108 calls. Over the prime, radix-2 transforms go no further than length 16. Because $p-1=16\cdot 9\cdot 5\cdot 7\cdot 13$, though, both encodings are Fourier transforms over cosets of subgroups. The opening's 191-call Reed–Solomon tree runs in 3.4 ms, and a plain hash chain over $u$ in 0.13 ms.

With short digests and 44 bits, going from $b=32$ to $b=1{,}024$ adds 61 ms to each admission check, and we estimate that it saves less in proving. At [42 to 143 µs a call](../recursion/foreign-object-absorption.md), the 27 calls take 1 to 4 ms over a binary field, or 3 to 9 ms with the change of fields below, and 14 to 49 ms at the weight of a call over $`\mathbb{F}_p`$.

**The rest of the circuit.** The aggregator commits to $u$, $\tilde{u}$ and $D$, which take 72, 72 and 13 kB in the 161-call short-digest scheme. It must also prove the linear relations that give the checked symbols, the opened columns and the values at $z$, reduce hashes to digits, and expand its challenge into positions. At the weights given next, committing to $u$ or $\tilde{u}$ over bits [weighs](../../code/short-proofs/multiplicity-code-binding/prime_costs.out) 51 binary calls. With both, the 191-call tree weighs 294, against 1,120 for a hash chain, whose calls already hold $u$. Over $`\mathbb{F}_p`$, the three vectors weigh 9 calls of that field.

**Calls over the prime field.** The weight we give a proved call is the number of bits its prover commits to. A BLAKE3 compression contains 336 additions of pairs of 32-bit words, each needing 31 AND gates. A binary prover therefore commits to 10,416 bits for these additions plus 768 for the input. Over $`\mathbb{F}_p`$ each bit occupies a field element. The prover needs to commit only to the input, the 224 words that emerge from an XOR and a rotation, three carries in each of the 224 sums, and the output. [These constraints](../../code/short-proofs/multiplicity-code-binding/prime_costs.py), of degree at most 4, use 8,864 elements, or 141,824 bits, 12.7 times the binary figure. Measured this way, 161 calls over $`\mathbb{F}_p`$ equal 2,040 binary calls in weight. The comparison would look different for a hash native to $`\mathbb{F}_p`$.

**Changing fields.** Suppose $u$ lives over $`\mathbb{F}_p`$ and a binary prover handles just the calls. Then the two provers must hold the same $`N=768(t_0+t)+1{,}024\,o`$ bits $b_i$. Across our rows this ranges from 28,000 to 82,000 bits. The $t_0$ digits, reduced on the binary side, and the wallet's challenge $\rho$ must join them, which adds under 1,100 bits and under two calls to the weights below. After both commitments, an $\alpha\in\mathrm{GF}(2^{192})$ is drawn and the two sides' values of $\sum_ib_i\alpha^i$ are compared. Two different strings give the same value with probability less than $N/2^{192}$. The sum is linear for the binary prover. On the other side, each of the 192 coordinates is the parity of an integer sum of bits. That prover obtains it by expanding the sum in binary, in parts of at most 32,767 terms so that each stays below $p$, with 15 extra elements a part. It must prove that every $b_i$ and every element of an expansion is 0 or 1, and that the $b_i$ spell the limbs that its other relations use. The prover over $`\mathbb{F}_p`$ therefore commits to slightly over one element per bit. This [amounts to](../../code/short-proofs/multiplicity-code-binding/prime_costs.out) the weight of 45 to 130 binary calls, with 92 in the 161-call scheme. The verifier additionally sums $192N$ weights, a single time for the whole batch. Converting $u$ itself by the same method would weigh about 900 calls.

A multiplicity tree over the same field has only $768t+1{,}024\,o$ bits to convert. At blow-up 32 with 24 bits of grinding, the tree with the weights of Lemma 1 [weighs](../../code/short-proofs/multiplicity-code-binding/prime_costs.out) $181+34=215$ binary calls, against $161+92=253$ for short digests. It also needs no $D$, whose commitment weighs 6 to 23 calls. With that counted, and with its parameters for blow-up 64 reused at the larger ones, the tree is lighter at every blow-up of our tables. So our short-digest rows pay only if the calls themselves are proved over $`\mathbb{F}_p`$.

### A sketch for quantum queries

With the pin analyzed by Lemma 9, the Reed–Solomon tree becomes a round-by-round sound protocol. The analysis of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) then suggests an error of $O(q^2\psi+q^3/2^{256})$ for $q$ quantum queries, where $\psi$ is the error per round. The last row of the tree table is sized for this. Its pin has error $2^{-134}$ per round, and it takes $\lambda'=88$, so that with 44 bits of grinding its spot checks have error $2^{-132}$. At blow-up 32, that raises the Reed–Solomon tree from 161 calls to 171. A proof would have to settle the constants, and handle two departures from their setting: a digest in the chain doubles as a challenge, and the wallets' chains lie under the aggregator's commitment.

### Open problems

- Can the list of Theorem 1 be bounded well below $2^{32s}$?
- Does a form of Theorem 1 hold for $`p<k`$, or in characteristic 2? The latter could bring short digests to binary provers.
- Do Lemma 8 and Theorem 5 have analogs for quantum queries?
- Which real compression function can supply the 512 bits of $H_2$ in one call, and which concrete commitment meets the hypothesis on the aggregator?
- What do the schemes cost at an error of $2^{-256}$ per query?
