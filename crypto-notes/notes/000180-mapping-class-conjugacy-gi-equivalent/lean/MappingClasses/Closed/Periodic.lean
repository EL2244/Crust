import MappingClasses.Closed.Periodic.Main

/-!
# Periodic classes of closed surfaces (Section 8.4)

This folder recognizes a periodic class, computes its Nielsen invariants in polynomial time (Proposition 8.15), and
proves that they decide conjugacy (Fact 7.2). The invariants count centres of rotation. As in the paper, we find a curve
that crosses each of its images at most three times, and obtain from it either a curve along which we can cut, or the
rotations themselves. The paper does this with two loops in the quotient orbifold. We have no metric, and instead walk
along the lifted curves, by a rule that uses only the order of their ends. Such a walk soon goes around a centre, or
else runs beside a curve that crosses none of its images.

Read `Defs` for the language and `Main` for the algorithm. Then:

- **Tools.** `Sliding` and `Small` describe translations and rotations on the circle at infinity. `Orbit` treats the
  images of a curve, and `Calculus` computes on the circle.
- **Lemma 8.14** is in `FewCrossings`. `Bicorns` and `Intersections` supply its Step 1, and `Shorten` its Step 2.
- **The walk.** `Border` defines it, and `Boundary` finds the curve beside a walk that does not close up. `Walk`, the
  heart of the folder, shows that otherwise every rotation is found. `Search` and `Rotations` make this an algorithm.
- **Counting centres.** `Reducible`, with `Cut/`, counts them in the pieces. `SameCentre` counts them in a list of
  rotations.
- **The facts that the paper quotes.** `Branched/` studies the branched cover that realizes the class; begin with
  `Branched/Cover`. That it exists is proved in `Closed/Realization`, which uses the tools above. `Classification`
  deduces Fact 7.2, and `Order` a bound on the order, with which `Periodicity` recognizes periodic classes.
-/
