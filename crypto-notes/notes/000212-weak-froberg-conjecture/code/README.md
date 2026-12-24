# The examples

    python3 examples.py

This recomputes, in exact arithmetic, the numbers that the note quotes for 20 quadrics in 14 variables and for 200 quadrics in 100 variables. It also checks the claim about five cubes in the paper's introduction, and both rows of the table in Example 7.4. It needs only Python 3.8 and takes a few seconds.

    python3 figures.py

This draws `figures/ratios.svg`. The ratios in the figure are imagined, and their weighted average is computed. The script also checks that the paper's version of the figure, in `tex/idea.tex`, has the same points. It needs only Python 3.8, and its output is stored in [figures.txt](figures.txt).
