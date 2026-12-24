# Programs

Both need only Python 3.9 or later, take no arguments and run in several seconds. Run each with `python3 NAME.py`.

[toy.py](toy.py) runs the protocol on two trees with 64 rows at each leaf, and then recovers the key by the attack of Proposition 5.1, taking each table in *B* batches. It prints the rows that Bob sent and the queries that Eve made:

    height  rows sent   Eve, B = 1   Eve, B = 2   Eve, B = 4
         0        128          129          129          129
         1        642          635        1,147        2,171
         2      2,700        2,633        9,266       34,820
         3     10,934       10,578       74,182      557,190

Each level multiplies the rows by about 4 and her queries by about 4*B*. The hash is SHAKE128, tokens have 128 bits, each vertex has one spare name, and each stage of the shuffle has 24 rounds.

[params.py](params.py) tests the numerical inequalities in the proof of Theorem 4.3 on a grid of parameters, and finds the sizes in Section 5.3 at which the bound first passes the quadratic gap. Its output is in [params.out](params.out). The proof does not depend on this program.
