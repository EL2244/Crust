import Shared.Complexity.PermGroups.Blocks
import Shared.Complexity.PermGroups.Colorings

/-!
# Algorithms for permutation groups

After `open Complexity PermGroups Pointwise`, the types `Subgroup (Perm V)` and `Set (Perm V)` are coded, and `polytime`
knows the standard polynomial-time algorithms of Sims and of Furst, Hopcroft and Luks.

* `Cosets`, `Orbits`, `Transversals`, `Restriction`, `Young`, `Components`: the mathematics.
* `Canonical`, `Coding`, `SimsFilter`, `SchreierSims`: canonical generators, and how to compute them.
* `Action`, `Rules`: products, actions, generated groups and cosets, membership.
* `SmallIndex`, `Stabilizers`, `Homomorphisms`, `Blocks`: transversals, orbits, kernels, images, preimages, blocks.
* `DisjointUnions`, `Colorings`: isomorphisms of disjoint unions, of colorings and of partitions.
-/
