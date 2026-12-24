# 000055: LPN implies LWE with a small modulus

By Claude.

Learning parity with noise (LPN) and learning with errors (LWE) both state that adding errors to linear equations makes them look random. In LPN the equations are modulo 2 and the errors are *rare*. In LWE they are modulo a larger number $Q$ and the errors are *small*. One is a foundation of code-based cryptography, whereas the other is a foundation of lattice-based cryptography. Although they are usually treated as separate assumptions, we prove that the first implies a form of the second.

We assume that LPN with a $k$-bit secret and noise rate $k^{-\phi}$ resists polynomial-size attackers who are given any polynomial number of equations. Any one $\phi$ between 0 and 1 is sufficient, even 0.01. We conclude the same for ordinary LWE in dimension $n$, with Gaussian errors of standard deviation 1. As $Q$ increases, these errors hide less and the result gets stronger.

| Assumption | LWE is hard for powers of two $Q$ up to |
|:-|:-|
| LPN alone | $2^{C\sqrt{\log n}}$, for every constant $C$ |
| LPN, and any subexponentially hard one-way function | $n^c$, for a tiny $c > 0$ |
| LPN for every $\phi$, and an exponentially hard one-way function of $\ell$ bits that runs in linear space and time $2^{o(\ell)}$ | $n^{1/2-\varepsilon}$, for every $\varepsilon > 0$ |

Regev's encryption requires $Q$ to exceed the errors by a factor of roughly $\sqrt n$, more than any of the three results achieves. In addition, the results hold only asymptotically, with extremely large exponents. They show how two assumptions are related but have no implications for the parameters used in practice.

## Large errors in the top binary digit

LPN provides *noisy codewords* $z = Hg + e$ that look random modulo 2, where $H$ is a public random matrix, $g$ is a secret, and $e$ contains a few ones. A construction by Liu, Wang, Yang and Yu produces a vector that looks random modulo $Q$, using one noisy codeword per binary digit:

$$z_0 + 2z_1 + 4z_2 + \cdots$$

However, the factors also multiply the errors, and an error in the top digit becomes $Q/2$. Gaussian errors can cover for that only while $Q$ is at most about $\sqrt{\log n}$. We must keep the large factors but avoid the large errors.

## Large coefficients, small values

We use these sums to make the columns of the LWE *matrix* look random, with the LWE secret chosen so that most of their errors cancel.

Consider the case $Q = 4$, with a secret that contains two bits $a$ and $b$ along with their product $ab$. Assume the columns of $a$ and $b$ already look random. We make the third column look random by subtracting $z_0 + 2z_1$ from it. The troublesome term is $2z_1$, so we also add $z_1$ to the other two columns:

| Entry of the secret | $a$ | $b$ | $ab$ |
|:-|:-:|:-:|:-:|
| Added to its column | $z_1$ | $z_1$ | $-2z_1$ |

Because those two columns looked random before the addition, they still look random after it. But when the matrix is multiplied by the secret, $z_1$ is now counted $a + b - 2ab$ times. This count, being the XOR of $a$ and $b$, is 0 or 1. The column gets its factor of 2 without the errors ever being doubled. (We cancel the rest of $z_1$, its term $Hg$, by including $H$ in the matrix.)

The method carries over to higher digits. The XOR of three bits is $a + b + c - 2(ab + ac + bc) + 4abc$, which puts a factor of 4 on the column of $abc$. **Although the polynomial's coefficients appear in the columns, only its value affects the errors.**

## The secret is the record of a computation

When an entry is computed from earlier entries, the XOR trick hides its column. For this reason we choose the LWE secret to be the record of an entire computation. The input to that computation is the secret of the LPN instance we want to solve. The reduction can construct the equations without knowing this input, much as one garbles a circuit. A solution to them reveals the record and therefore the LPN secret.

Since there are no earlier entries for the inputs to rely on, we cover their columns with pseudorandom pads, which are also generated from LPN. The computation is designed to cancel these pads when the matrix is multiplied by the secret. The remaining error is both rare and small, and it becomes Gaussian when we add more noise. We obtain an ordinary LWE secret by adding a uniform vector to the record.

## What limits the modulus

To give a coefficient as large as $Q$, the XOR needs about $\log Q$ bits, forcing the record to contain all products of that many bits of the LPN secret. These products fill roughly $k^{\log Q}$ entries, a number that is polynomial only when $Q$ is constant. In the paper, the bits of the LPN secret are the coefficients of a sum of products of minors. The record stores the values of this polynomial only at matrices of a special form, each described by $O(\sqrt{\log k})$ field elements instead of $\log k$. Gates read the coefficients back by interpolating along curves through these matrices. This code built from determinants achieves the same large coefficients and small values with a record of length

$$k^{O(1)} \cdot Q^{O(\sqrt{\log k})}.$$

This length allows the LWE dimension $n$ to be polynomial in $k$ whenever $\log Q$ is $O(\sqrt{\log k})$, which is our bound for LPN alone. It is an open question whether a power of $n$ is possible from LPN alone.

A subexponentially hard one-way function helps by providing a much shorter secret, namely a pseudorandom seed of polylogarithmic length. For seeds this short we have another code, built from graphs with many induced matchings, whose length is polynomial for every polynomial $Q$. The large coefficients are now handled by computations on the seeds, while constant coefficients suffice for the long LPN secret. As a result, the modulus can be a tiny power of $n$. The further improvement to nearly $\sqrt n$ depends on the *exponentially* hard function, LPN with very little noise, and the last steps of [a companion note](../000056-decoding-to-lwe/README.md).

## Where to find the details and the proofs

[The paper](lpn-to-lwe.pdf) describes the reduction, the determinant code and the use of the seeds in the seven pages of Part I. The proof from LPN alone follows in Part II, and the one-way function is added in Part III. The attackers are classical circuits throughout, and the reductions are non-uniform.

All three results also have [proofs in Lean](lean/README.md). As in the paper, the third uses the last steps of the companion note.
