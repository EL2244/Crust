import MappingClasses.Growth.Coordinates

/-!
# From one arc to a triangulation

For classes of punctured surfaces, we find a reducing curve if there is one and the order is infinite, and we list the
conjugators between two pseudo-Anosov classes. These are Lemma 16.2 and Theorem 8.10(c) of note 000179 on braids.

Given a class and one simple arc, we add disjoint arcs one at a time, by a rule that involves no choice. Either the
growth is stopped by a reducing curve, or it ends in a triangulation. A conjugator takes the triangulation of an arc to
that of its image, so it is determined by the image of one arc. `Leaf` supplies a short list of arcs from which to
start. The note on braids instead matches filling lists of curves (its Theorem 8.10(b)), which we do not need.

* `Sprout` states the rule, and shows that it commutes with conjugation. Usually it just cuts off a corner.
* `Monogon` treats the remaining case, a boundary circle with only one side. Here the rule uses the class.
* `Bounds`: a new arc is not much longer than the old ones, and crosses no curve that they and their images miss.
* `Grown` iterates the rule, and proves that one arc and its image determine a conjugator.
* `Search` and `Algorithm` carry out the growth in polynomial time.
* `Main` has the two algorithms, and `Coordinates` restates the second for classes that are given by their coordinates.
-/
