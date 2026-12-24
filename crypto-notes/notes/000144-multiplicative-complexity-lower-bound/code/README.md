# The argument as a program

Both scripts need only Python 3.8 or later.

`two_inputs.py` follows the proof of Lemma 2.2 in [the paper](../multiplicative-complexity-lower-bound.pdf), on five random circuits with 13 inputs and 15 AND gates. It finds two inputs that leave the six late gates inactive, imposes one equation for each of the nine early gates, and confirms that the derivative is constant on the inputs that are left.

    $ python3 two_inputs.py
    13 inputs, 9 early and 6 late gates
    direction d    we fix                          inputs left  derivative on them
    0000001110001  u v u u+v v v u u+v u+v         16           always 1
    0000000000111  u+v u u u u u v u+v v           16           always 0
    ...

`python3 parameters.py` does the arithmetic for the bounds of 32 and 1312 gates in Section 3, and for the constant 1.065 and the example with 2<sup>20</sup> input bits in Section 5.
