# Checking the entropy proofs on small cases

Two proofs in the paper are sums of Shannon inequalities: the bound for points and lines, and the warm-up with a Latin square. For a given size, generate.py writes out every inequality of the sum. Then check.py, which builds the access structure for itself, adds them in integer arithmetic and confirms that everything cancels except the stated bound. Both need only Python 3.

    python3 generate.py grid 5 > grid.txt
    python3 generate.py latin 10 > latin.txt
    python3 check.py grid.txt latin.txt

The grid has 375 parties and 625 edges, so its shares total at least 625 times the length of the secret. The Latin square has 30 parties and a total of at least 100.

To see a wrong proof rejected, let each point meet its lines in the opposite order:

    python3 generate.py grid 3 reversed > wrong.txt
    python3 check.py wrong.txt

The superlinear bound also uses counting, so it has no check of this kind.
