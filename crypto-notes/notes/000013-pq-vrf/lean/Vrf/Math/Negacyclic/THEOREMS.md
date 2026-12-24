# Theorems of this folder

Design or topic: Coefficients of a uniform matrix times a fixed vector.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`uniform`](Main.lean#L5) | [`Uniform`](Statement.lean#L26) | If windows of width w are onto, coefficients of A·x at places inside such windows, plus any offset, are uniform for a uniform matrix A, and lie in given sets with the product of their shares. | 35 |
| [`annihilator`](Main.lean#L6) | [`Annihilator`](Statement.lean#L34) | For d a power of two and a prime q, a nonzero integer element with (sum of squares)^(d/2) below q^(κ+1) has an annihilator of dimension at most κ modulo q. | 37 |
| [`short`](Main.lean#L7) | [`Short`](Statement.lean#L38) | One such entry makes any d - κ cyclically consecutive coefficients of a·x take all values. | 40 |
| [`scalar`](Main.lean#L8) | [`Scalar`](Statement.lean#L41) | An entry that is an integer prime to the modulus makes all coefficients of a·x take all values. | 37 |
| [`primes`](Main.lean#L9) | [`Primes`](Statement.lean#L46) | The moduli 2^48 - 5·2^27 + 1 and 2^52 - 15·2^29 + 1 are prime and are 1 modulo 4Δ. | 4 |
| [`widths`](Main.lean#L10) | [`Widths`](Statement.lean#L53) | A nonzero entry of size at most p serves for windows up to 113 at category 1 and 114 at categories 3 and 5, the most that the bound on the norm gives. | 44 |
| [`floors`](Main.lean#L11) | [`Floors`](Statement.lean#L59) | A uniform residue is a difference of two residues with equal floors with chance at most (2Δ - 1)/q, so at most 2/p, and with floors equal modulo 4 with chance at most (q + 1)/2q, below 0.51 for q above 50, when q is 1 modulo 4Δ. | 10 |
| [`agree`](Main.lean#L12) | [`Agree`](Statement.lean#L66) | Two families of residues that differ by A·x plus an offset have equal floors at n places in onto windows with chance at most (2/p)^n for p = ⌊(q - 1)/Δ⌋, and, for q above 50 and 1 modulo 4Δ, floors equal modulo 4 with chance at most 0.51^n. | 37 |
| [`scalars`](Main.lean#L13) | [`Scalars`](Statement.lean#L77) | For d a power of two, if some entry is not divisible by (1 + X)^(d - m + 1) modulo 2, any m cyclically consecutive coefficients of b·k take all values modulo 2^e. | 43 |
| [`dot`](Main.lean#L14) | [`Dot`](Statement.lean#L79) | Under the same condition, coefficients 0 to m - 1 of b·k are uniform modulo 2^e for uniform b. | 45 |
| [`exception`](Main.lean#L15) | [`Exception`](Statement.lean#L85) | For d a power of two, if coefficients are independent and no parity has chance above r, all n entries are so divisible with chance at most (2^(m-1)·r^d)^n. | 46 |
| [`ternary`](Main.lean#L16) | [`Ternary`](Statement.lean#L91) | For uniform ternary coefficients at d = 256 that chance is below 2^-5283, 2^-6852, 2^-8993 and 2^-6457 at the four sets, and below 2^-5000 for at least 36 entries and m at most 8. | 48 |
| [`oneScalar`](Main.lean#L17) | [`OneScalar`](Statement.lean#L95) | For x nonzero modulo 2^(i+1), one coefficient of a·x modulo 2^e reaches every multiple of 2^i, and its law for uniform a does not change under such a shift. | 41 |
| [`window_controls`](Witness/Controls.lean#L11) | [`Window`](Statement.lean#L16) | Control: a window may wrap round, and two places at distance 128 fit no window of width 128. | 3 |
| [`onto_controls`](Witness/Controls.lean#L19) | [`Deep`](Statement.lean#L75) | Control: the zero vector is an exception and reaches nothing, the vector of ones is no exception, and the ideal of 2 is not onto modulo 4. | 40 |
| [`short_sharp`](Witness/Pins.lean#L11) |  | Witness: X - 2 modulo 17 in degree 4 meets the premise on the norm at κ = 1 and not at κ = 0, has a nonzero annihilator, and makes windows of width 3 onto and not those of width 4. | 36 |
| [`onto_holds`](Witness/Pins.lean#L37) | [`Onto`](Statement.lean#L13) | Witness and control: short entries that are no units make the widths 113 and 114 onto at the two primes, and not the whole row; modulo 2^15 the entry (1 + X)^252 makes the width 4 onto and not the whole row, and the entry 3 makes the whole row onto. | 42 |
| [`window_rows`](Witness/Pins.lean#L50) | [`Window`](Statement.lean#L16) | Pin: each row has its own window, and a place cannot come twice. | 3 |
| [`pick_value`](Witness/Pins.lean#L54) |  | Pin: the picked coefficients of one matrix in degree 2 modulo 10. | 22 |
| [`floors_sharp`](Witness/Pins.lean#L57) | [`sameFloor`](Statement.lean#L57) | Pin: at q = 41 and Δ = 10 the two sets of differences are the centred residues up to 9 and up to 10, so both bounds are met with equality. | 3 |
| [`agree_at`](Witness/Pins.lean#L62) |  | Witness: at category 1 and for an entry that is no unit, A·x and 0 have equal floors at 64 places with chance at most 2^-1407, and floors equal modulo 4 with chance at most 0.51^64. | 42 |
| [`deep_edge`](Witness/Pins.lean#L73) | [`Deep`](Statement.lean#L75) | Pin: at d = 256 and m = 4, (1 + X)^253 is an exception and (1 + X)^252 is not. | 33 |
| [`ternary_pin`](Witness/Pins.lean#L77) |  | Witness and pin: ternary coefficients are -1, 0 and 1 with chance 1/3 each, no parity has chance above 2/3, and the exception has chance at least 3^(-256n). | 45 |
| [`oneScalar_met`](Witness/Pins.lean#L88) |  | Witness: the vector (2 + 2X) is nonzero modulo 4 and zero modulo 2, and the shift by 2 is not 0 modulo 2^15. | 33 |
