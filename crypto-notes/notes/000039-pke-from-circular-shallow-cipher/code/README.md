# Two small programs

Both need only Python 3.8 or later, and the output of each is beside it. Run each with `python3 NAME.py`.

**[gate.py](gate.py)** runs the reduction of Section 9 of the paper on a toy cipher with 64-bit blocks. From known plaintexts alone it evaluates the AND gates and makes encryptions of zero, under a key that contains the unknown *k*. The holder of that key then decrypts them. When *k*′ begins with enough zeros, nearly all of them decrypt correctly. For a typical *k*′ the halving overflows, and only about half do.

**[inversion.py](inversion.py)** is the attack with known plaintexts of Section 11. It recovers both keys of the mixed cipher when *P* is inversion in GF(2<sup>n</sup>), written in a self-dual basis.
