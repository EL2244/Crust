# Programs

Four steps of the proof are finite computations, and each has a folder. They use integers and rationals only, with rounding in the safe direction. Each folder includes the expected output.

| Folder | What it verifies |
|:-|:-|
| [protocol](protocol) | The parameters are valid, give the stated sizes and meet the criterion for security. This folder also generates the parties' circuits and counts the cost of the attacks. |
| [collisions](collisions) | The code used at sizes below 2<sup>45</sup> loses at most 0.02 bits of each 201-bit block. |
| [subfunctions](subfunctions) | The last case in the proof that three gates hold at most two bits. |
| [monotone](monotone) | How many edges the random cut takes, and how much it fluctuates. |

They need Python 3.10 or later, with no other packages. `collisions` and `monotone` also need GCC or Clang.
