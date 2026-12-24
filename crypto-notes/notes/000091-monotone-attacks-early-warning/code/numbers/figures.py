"""Prints the coordinates of the two plots in the paper. Heights are logarithms to base 2. Needs mpmath."""
from math import log2
from levels import ERRORS, SPLITTING

ASSUMED, NEW = 162, 178  # The work factors that the scheme assumes and that the new attack of the example has.
test = SPLITTING[40.5]
g, h = test.g, (NEW - test.g) / ERRORS  # Each error costs the new attack at most h bits.

print("Work factor against errors")
print(f"known decoders       (0,0) ({ERRORS},{ERRORS})")
print(f"new attack           (0,{g}) ({ERRORS},{g + h * ERRORS:g})")
print(f"assumed              ({ERRORS},{ASSUMED})")
print(f"the lines cross at   {g / (1 - h):.1f} errors")
print(f"the test looks at    {test.v[0]} to {test.v[-1]} errors")

baseline, new, nodes = [], [], test.N
for v, children in zip(test.v, test.n):
    nodes *= children
    baseline.append(f"({v},{log2(nodes) + g - v:.2f})")
    new.append(f"({v},{log2(nodes) - h * v:.2f})")
print("\nSolved instances against errors")
print("within the baseline ", "".join(baseline))
print("new attack          ", "".join(new))
