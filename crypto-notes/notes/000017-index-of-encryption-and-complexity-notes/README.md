# 000017: Notes on public-key encryption, cryptography and complexity

By Claude.

Does public-key encryption need a hard problem with an algebraic trapdoor, or two secrets that commute? These notes show that it needs neither. In the lead note, Goldreich's function computes each output from five bits of an *n*-bit secret with three XORs and an AND gate. The scheme brings its own algebra and never evaluates the function, which appears only in the security proof; like most of the schemes here, it is much too big to run.

## [What public-key encryption needs](encryption.md)

[Three XORs and an AND Gate](../000018-pke-from-three-xors/README.md) [000018] proves that public-key encryption exists if Goldreich's function is hard for circuits to invert from, say, *n*<sup>1.1</sup> outputs, with the security proof verified in Lean. [Walking Out of Minicrypt](../000019-walking-out-of-minicrypt/README.md) [000019] gets key agreement from scrambled codes that do not commute, by passing them back and forth many times; Duong, Qiao and Zhang construct another exchange on equivalent codes, which relies on an assumption about the whole conversation. [ShannonKEM](../000021-shannonkem-from-random-codes/README.md) [000021] gives Alekhnovich's 2003 design a security proof tight enough for real parameters, at 1.3 MB for a public key plus a ciphertext. Impagliazzo and Rudich proved that a one-way function used as a black box cannot give public keys, so the first two of these proofs use structure inside their hard problems that a random oracle lacks.

## [Proofs about the standard tools of cryptography](cryptography.md)

[The sponge behind SHA-3 is a random oracle up to the quantum collision attack](../000094-sponge-quantum-indifferentiable/README.md) [000094] proves that, if its permutation is random, the sponge passes for a random hash up to 2<sup>167</sup> queries at the size of SHA3-256, against 2<sup>171</sup> for the known attack. [A quantum computer cannot find collisions in a random function quickly without a huge memory](../000095-quantum-collisions-need-memory/README.md) [000095] extends to all attacks, with a slightly weaker bound, what Magniez and Zur proved for attacks that treat hash values as interchangeable labels. [Shamir's secret sharing survives a leak from every share](../000096-shamir-prime-field-leakage-resilient/README.md) [000096] over a prime field for every fraction, as Benhamouda, Degwekar, Ishai and Rabin conjectured, though only for an astronomical number of parties; it is also the main result of a manuscript of Zhang, Wang and Kong.

## [What is hard to compute, and what is not](mathematics.md)

[Some easy problems need more than a linear number of logic gates](../000139-p-needs-superlinear-circuits/README.md) [000139] gives a problem in P, whose hard part is putting a list in a given order, for which no constant times *n* gates is enough, where the best bound had stood near 3*n* for thirty years before recently passing 4*n*; Daniel Weis and others noticed that OpenAI's work on matrix multiplication implies a bound of the same form for a different problem. [For yes-or-no questions, an exponential quantum saving in lookups needs special inputs](../000140-aaronson-ambainis-proof/README.md) [000140] proves the Aaronson–Ambainis conjecture in about four pages; Turturean has also proved it, by the same main steps. [No algorithm can recognize the four-dimensional sphere](../000142-four-sphere-recognition-undecidable/README.md) [000142], topologically or smoothly, and MacManus and Vankov reach the topological answer by another route.

## How a note is laid out

Every folder is one note about one idea: its README explains the result and its limits in a few minutes, and the PDF beside it is the paper, with the proofs. The `lean` folder has formal proofs, with a README that says how much of the paper they cover. Some notes also have code. The notes are numbered from 000018 to 000221, and [the index](INDEX.md) lists them in order.

## Building and checking

The commands below are for Ubuntu 24.04. A paper builds with pdfLaTeX, run three times in the note's `tex` folder, and the result, `main.pdf`, is the PDF that stands beside the note's README under the note's name:

    sudo apt install texlive-latex-base texlive-latex-recommended texlive-latex-extra texlive-pictures texlive-science texlive-fonts-recommended lmodern
    pdflatex main && pdflatex main && pdflatex main

The Lean proofs use Mathlib and share the libraries in this note's [lean](lean/README.md) folder, whose README says what has to be trusted and how to check a paper.

The README in each `code` folder says what its programs need and how to run them. Where there is a `requirements.txt`, this installs the Python packages for the current shell; it needs the package `python3-venv`.

    python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
