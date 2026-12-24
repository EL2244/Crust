import MappingClasses.Returns.Algorithms
import MappingClasses.Returns.Ostrowski

/-!
# Closest returns of one arc to another

This folder is a theory of continued fractions for two simple arcs `r` and `s` that leave the same puncture. It has no
counterpart in the paper. `Leaf` uses it where note 000179 on braids uses towers (Section 13.2 there).

Follow `r`, and note each crossing that is nearer to the start of `s` than all before. These *closest returns* are
exactly the crossings at which going out along `r` and back along `s` gives a simple arc. There can be exponentially
many, but they come in *spirals*, runs of equal steps that correspond to the partial quotients. A spiral can end only
where the cutting sequence of one of the arcs does something new, and a compressed word seldom does.

* `Defs` explains the language. It rests on `Layers`, which orders and numbers the crossings along a chord.
* `Crossings`, `FirstCrossing` and `Chain`: the two descriptions of closest returns agree.
* `Spirals`: a spiral goes on as long as both arcs repeat themselves.
* `Lowest` and `FirstOccurrences` are about compressed words alone. They find the minimum of a running sum, and the
  places at which a new factor can occur.
* `Positions` and `LastShared`: if `s` is an edge, the returns can be read off the cutting sequence of `r`.
* `Algorithms` has what `Leaf` calls. One can find the first return, a return that is common to two pairs of arcs, and
  the ends of all spirals.
* `Bridges` and `Ostrowski` are needed only for point pushing on closed surfaces. They write a final part of a simple
  loop as a short product of powers of simple loops.
-/
