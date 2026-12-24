# Four bits in a byte

`RmfeEmbedding.lean` proves Lemma 2 of [A batch prover for Keccak that commits only to the inputs](../../../notes/short-proofs/batch-keccak-prover.md). The lemma embeds four bits in a byte, so that one product of bytes computes four ANDs. The file covers this algebra, and the page argues the soundness of the protocol on paper.

The byte field is modeled as any commutative ring of characteristic 2 with an element $x$ that satisfies $x^8+x^4+x^3+x+1=0$. All names are in the namespace `ByteFieldEmbed`.

- `RMFE` is the property of a reverse multiplication-friendly embedding $\phi(a)=\sum_ia_iv_i$. It says that the $v_i$ sum to 1, and that $\mathrm{Tr}(\theta_i\phi(a)\phi(b))=a_ib_i$ for all bit vectors $a$ and $b$ of length 4.
- `rmfe_eval_points` proves this property for the page's constants $v_i$ and $\theta_i$.
- `byte_field` shows that every field with 256 elements has such an $x$, so the property holds in the byte field itself.
- `chi_bit` shows that any embedding with the property computes Keccak's $\chi$: for bit vectors $a$, $b$ and $c$, $\mathrm{Tr}(\theta_i(\phi(a)+(1+\phi(b))\phi(c)))=a_i+(1+b_i)c_i$.

The proof works with bytes as natural numbers, which `ev` reads as polynomials in $x$. The functions `gm`, `gfr` and `gtr` compute their product, repeated square and trace, and `ev_gm`, `ev_gfr` and `ev_gtr` show that these match the ring's operations. Then `of_ok` reduces `RMFE` to the finite check `ok`, which Lean's kernel evaluates.
