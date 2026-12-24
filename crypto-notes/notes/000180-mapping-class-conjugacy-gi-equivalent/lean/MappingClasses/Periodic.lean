import MappingClasses.Periodic.Algorithm
import MappingClasses.Periodic.Classification
import MappingClasses.Periodic.Identity

/-!
# Periodic classes of punctured surfaces (Section 7.1)

Nielsen's invariants decide whether two periodic classes are conjugate, with any admissible action on the punctures
(Lemma 7.3), and they can be computed in polynomial time (Lemma 7.4). The paper cites Nielsen's theorems on realization
and classification (Facts 6.4 and 7.2). Here we prove what we need of both, without a metric. Everything is said about
the group of all lifts of the powers of the class, which is the fundamental group of the quotient orbifold.

1. **The invariants.** `Defs` reads them off the circle at infinity, `Order` introduces the group and its monodromy, and
   `Invariance` shows that conjugators preserve the invariants.
2. **Realization.** The short arcs for an invariant length cut the surface into polygons (`Darts`, `Realization`). In
   the universal cover these form a tree, so each rotation preserves exactly one polygon or edge (`Sides`, `Polygons`).
   This gives the cone points of the quotient (`Orbifold`, `ConePoints`).
3. **Lemma 7.3.** The invariants determine the monodromies of the cone points and punctures, and the rank of the deck
   group (`Centres`, `Punctures`, `Rank`). Dehn twists of the quotient change everything else at will. That is pure
   group theory, which `Moves/Main` outlines. `Classification` puts the proof together, and `Identity` deduces the
   classification of surfaces.
4. **Lemma 7.4.** Where the paper cuts the surface into polygons, we count the centres of rotation by a Lefschetz
   formula, and evaluate it on compressed words. In the folder `Counting`, read `Sides`, `Flow`, `Goals` and `Formula`
   for the formula, and then `Angle`, `Paths` and `Centres` for the computation. `Algorithm` states the result.

For a short tour, read `Defs`, `Realization`, `Moves/Monodromy`, `Classification` and `Algorithm`.
-/
