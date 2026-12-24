# Programs

No proof depends on these programs. The two Rust programs are single files with no dependencies, need only a stable Rust compiler (`rustc`), and work in characteristic 2.

**dimension.rs** computes the exact dimension of the code of Theorem 1.1, for every local dimension k = ρq. Its arguments are log₂ q, the degree of the extension, and the twist. It takes for z a root of the first primitive binary polynomial of the right degree. The theorem holds for every z that generates the extension, but the exact dimensions can depend on z, especially without the twist. The data of Figure 1 come from

    rustc -O -C target-cpu=native --edition 2021 dimension.rs
    ./dimension 6 3 8 > twisted.out
    ./dimension 6 3 1 > untwisted.out

Each run takes about three minutes. For an instant answer, try `./dimension 4 3 4`.

**codeword.rs** tests the formula of Step 1 in the proof of Proposition 3.4, on two random 8 × 8 matrices of square zero over the field with 16 elements. It takes one polynomial φ, and measures its degree and that of the resulting codeword around two random vertices of each part of the cover. The proof says that the codeword has degree at most 8.

    rustc -O --edition 2021 codeword.rs
    ./codeword > codeword.out

**figures.py** draws Figure 1 from twisted.out, untwisted.out and the bound of Theorem 1.1, and writes `../figures/rates.svg` and the TikZ picture `../tex/fig-rates.tex`. It needs Python 3 and the package in [requirements.txt](requirements.txt) (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.

    python3 figures.py
