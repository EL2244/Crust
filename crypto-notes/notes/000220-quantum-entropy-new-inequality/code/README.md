# Checking the finite steps

Run `python3 check.py`, which needs only the standard library. It verifies in exact arithmetic that

- the table of would-be entropies in Theorem 7.1 obeys the basic inequalities on 28 systems and violates that of Theorem 1.1;
- the five-system inequality of Lemma 2.1 is a sum of ten conditional mutual informations, and yields the Zhang–Yeung inequality;
- the 28 systems are arranged as Section 7.2 requires, and the errors there add up to less than the constant 10<sup>5</sup>.

The estimates on operators, which are the heart of the proof, are proved in the paper and are not checked by this program.
