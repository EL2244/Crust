# Code

Both programs need only Python 3.

- `python3 protocol.py` runs one session of the protocol in Section 3 of the paper, with a salted SHAKE256 as the hash, and prints both keys and the number of queries that each party made. It is meant to be read. Its lists have 256 entries and its tree has 8 leaves, which is far too small for any security. It matches labels with a dictionary where the paper sorts.
- `python3 sizes.py` prints Table 1 of the paper and the smallest size at which the theorem forces 2<sup>128</sup> queries. Its output is in [sizes.out](sizes.out).
