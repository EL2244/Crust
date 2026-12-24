# Theorems of this folder

Design or topic: Theorems of the single files.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`clash`](TableClash.lean#L88) |  | After n calls of a uniform table into Y, two points with one value are named with chance at most (C(n, 2) + 1)/&#124;Y&#124;. | 39 |
| [`needed`](Witness/TableClash.lean#L20) | [`Needed`](Witness/TableClash.lean#L12) | With no call two points clash with chance 1/&#124;Y&#124;, which is the bound, two calls lift the chance from 1/2 to 3/4, and one call of another oracle gains nothing. | 56 |
| [`irreducible_m320`](Rabin.lean#L70) |  | X^320 + X^4 + X^3 + X + 1 is irreducible over F₂, by a test that the kernel runs. | 6 |
| [`irreducible_320`](Witness/Rabin.lean#L6) |  | X^320 + X^4 + X^3 + X + 1, written in Mathlib's terms, is irreducible over F₂. | 0 |
| [`field_320`](Witness/Rabin.lean#L10) |  | The quotient by X^320 + X^4 + X^3 + X + 1 is a field of 2^320 elements. | 1 |
| [`field_words`](Witness/Rabin.lean#L13) |  | Words of 128 bits are a field of characteristic 2, and on words of 8 bits 0x57·0x83 = 0xc1, as in FIPS 197. | 69 |
| [`nm_ne_zero`](Ring.lean#L297) |  | For d a power of two, multiplication by a nonzero element of Z[X]/(X^d + 1) has a nonzero determinant. | 24 |
