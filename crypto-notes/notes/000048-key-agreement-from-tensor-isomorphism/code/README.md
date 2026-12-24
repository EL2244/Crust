# Code

These programs illustrate [the paper](../key-agreement-from-tensor-isomorphism.pdf) at small sizes. They need Python 3.8 or later and no libraries, and they work over prime fields. Run each with `python3 NAME.py`. The output of each is beside it, in a file ending in `.out`.

- [ladder.py](ladder.py) implements Drop, Row, Col and Cut, and prints the rank of Bob's matrix as he descends. It checks the counts of levels, children and formats in Section 8.2, checks by enumeration at tiny formats that the children are distributed as claimed, and computes the size of the session quoted in the introduction. It follows Bob's route only, and does not run a session.
- [determinant.py](determinant.py) builds the Koszul matrix of Section 5 and measures how often it is singular, at formats of the ladder and at the lopsided format that the ladder avoids.
- [dual.py](dual.py) computes the dual slices of Section 5, and uses them to find one of the three changes of basis.

[linear.py](linear.py) has the linear algebra that they share. The first program takes a second, and the other two take a minute or two each.
