import MappingClasses.Gluing.Main
import MappingClasses.Gluing.Recognize

/-!
# Gluing conjugators together (Section 7.3)

This folder proves Lemma 7.7: two classes are conjugate exactly if the ends of their pieces can be matched. Given a
matching, we choose a conjugator on one piece in each orbit, carry it around the orbit, and glue. The result conjugates
the classes up to twisting about the curves, and since the screw numbers agree, a change in the gluing removes that.

The argument is made once, inside a fundamental group, so that `Closed/Pieces` can use it for closed surfaces too.

1. `Atlas`: a surface in pieces, as a graph of groups.
2. `Seams`: a class is determined by lifts of its restrictions, one at each end. This replaces Fact 7.6.
3. `Screws`: how twisting changes the screw numbers (Lemma 6.6).
4. `Orbits` and `Criterion`: the proof of Lemma 7.7. A reader in a hurry can begin with `Criterion`.

Then it is applied to punctured surfaces.

5. `Charts` and `Glue`: a curve system gives such a graph of groups, and classes of its pieces can be glued.
6. `Coefficient` and `Turning`: the paper's twist coefficients, and how they are seen from the pieces.
7. `Betti` and `Dissects`: the dissection of a class, whose graph has first Betti number at most the genus.
8. `Main`: the lemma itself, `exists_conjugates_iff_matches`.

Two files stand apart. `Twists` constructs multitwists, and `Recognize` tells a Dehn twist by its action on generators.
-/
