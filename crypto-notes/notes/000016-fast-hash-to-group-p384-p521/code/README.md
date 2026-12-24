# Code

| Path | Content |
|---|---|
| [reference](reference/) | the maps, their inverses and the baselines in plain Python |
| [c](c/) | the same maps in C, with their field arithmetic |
| [explore](explore/) | the programs behind the numbers in the write-up |
| [listing.sh](listing.sh) | a test on the object code of the C: no conditional jump in the maps, marks for landing pads on the assembly, and fences at the writes of MXCSR on x86-64 |

The tests of the field arithmetic draw their noise from Marsaglia's xorshift.
