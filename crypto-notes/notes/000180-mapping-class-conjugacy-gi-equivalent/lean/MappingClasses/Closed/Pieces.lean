import MappingClasses.Closed.Pieces.Main

/-!
# Cutting a class of a closed surface into pieces

Given a class of infinite order and one curve with a finite orbit, we find the canonical reduction system (the end of
the proof of Theorem 4.1(a)), compute the pieces, the restrictions and the screw numbers (Lemma 8.5(d)), and show that
these decide conjugacy (Lemma 7.7). The result is `canFind_closedDissections`.

The idea is the paper's: put the puncture on a curve of the system. The two curves beside it then cut off a pair of
pants, and the other pieces of the punctured surface are exactly those of the closed one. To restrict a class, the paper
moves the puncture from curve to curve. Our algorithm leaves it in one place, and recognizes the image of a piece by its
boundary lines.

The language is that of `Closed/Pushing/Defs`. A *push* is a point-pushing map, which is a deck transformation of the
closed surface, and a *wall* is an oriented lift of a curve to its universal cover. Read the files in this order.

1. `Systems`: a curve system has a preferred preimage in the punctured surface, by (8.1).
2. `Canonical`, `Periods`, `FindCanonical`: the canonical system is that of a lift that fixes an arc, apart from the
   curves beside the arc. A small power has such a lift, so we can find it.
3. `Rims`, `Cut`, `Existence`: the pair of pants, and the other pieces as a graph of groups.
4. `Action`, `Restrict`, `Glue`, `Criterion`: classes can be restricted to the pieces and glued from them, so Lemma 7.7
   holds.
5. `FindRestriction`, `Dissect`, `Main`: the algorithm of Lemma 8.5(d).
-/
