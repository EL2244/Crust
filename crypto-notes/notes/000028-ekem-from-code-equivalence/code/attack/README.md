# eKEM and its attacks at toy size

Each program runs as `python3 NAME.py`, and its output is in `NAME.out`. All but `estimates.py` need NumPy. The slowest takes a few minutes.

| Program | Section of the paper | What it does |
|-|-|-|
| `toy.py` | 3 | Encrypts and decrypts in the paper's small case, with 100 positions and blocks of 30. The overlap varies, and the four quarters always add up to 20 equations or more. |
| `overlap.py` | 2 and 5.1 | Runs one trial of the overlap attack on codes of length 400, and goes on from a true pair to the whole permutation. It solves none of 20 instances with 27% of the coordinates fixed, 9 with 31%, and all with 35%. |
| `ring.py` | 5.2 | Plants more and more true pairs in a space of 30 dimensions, and computes the ring modulo squares in degree 3. Its dimension is that for unrelated codes until 21 dimensions are true. |
| `leak.py` | 5.4 | Recovers the permutation from a receiver who reveals whether it found a candidate. It takes about as many ciphertexts as there are positions. |
| `estimates.py` | 5 | Evaluates the cost of each attack at full size. |

The toy scheme leaves out the hashing and the encodings, for which see [../implementation](../implementation).
