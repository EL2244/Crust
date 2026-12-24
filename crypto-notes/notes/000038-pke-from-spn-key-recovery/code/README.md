# Programs

Both folders need only Rust 1.84 or later. Run `sh run.sh` in either and compare the result with `output.txt`.

## admissible

Theorem 1.1 holds for every admissible pair of an S-box and an MDS matrix. `check.rs` is the test of Section 16 of the paper. A pair that passes is admissible, and one that does not pass may still be. The comment at the top of the file shows how to test your own.

`run.sh` checks the paper's two examples and then takes some minutes over the random samples. `sh optimal-sboxes.sh` tests one S-box from each of the 16 classes of optimal 4-bit S-boxes, and its output is in `optimal-sboxes.txt`.

## attack

These are the experiments of Section 6, on the network with 4-bit words, columns of three words, and the first of the paper's two admissible pairs (`cipher.rs`).

- `recover.rs` draws a wiring, constants and a key, and recovers the key from chosen plaintexts by an integral attack. It reports how many plaintexts of its fixed list it has used. Each run in `run.sh` takes about half a minute.
- `bias.rs` measures how often a word is unchanged by a difference that reaches it along a given number of paths, and prints beside it the value for independent paths.
