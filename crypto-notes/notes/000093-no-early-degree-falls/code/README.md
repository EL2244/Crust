# Programs

Each program is one file with no dependencies. The Rust programs need only a stable rustc, and the Python programs need only Python 3.

**`regularity.rs`** is the numerical step in the proof of the bound of 2<sup>214</sup> for MinRank (Theorem 9.2). It covers all bidegrees and all numbers of guessed variables by cases of Proposition 10.3, and checks slightly more cases than the proof needs. It works in floating point with a margin for rounding. The condition is only sufficient, so FAIL at a larger exponent does not indicate an attack.

    rustc --edition 2021 -O regularity.rs
    ./regularity 284 214 225        # r, the exponent of the cost, the exponent of the failure probability

**`both_kernels.rs`** is the experiment of Appendix A. On random matrices, it confirms by linear algebra that the cancellation in degree 6 between a left and a right kernel vector is a degree fall.

    rustc --edition 2021 -O both_kernels.rs
    ./both_kernels 9 13 8           # M, K, r

**`series.py`** computes the predicted and proved degrees for the quadratic examples of Section 1, the predictions for MinRank in Section 8, and the degree that the series allows in the experiment of Appendix A. Its output is in `series.txt`.

    python3 series.py

**`figures.py`** writes `../figures/threshold.svg` from the boundary curve of Theorem 1.2.

    python3 figures.py
