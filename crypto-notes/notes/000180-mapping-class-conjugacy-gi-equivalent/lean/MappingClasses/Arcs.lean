import MappingClasses.Arcs.Coordinates
import MappingClasses.Arcs.Frames

/-!
# Arcs on a punctured surface

This folder proves the textbook facts about arcs that Sections 6.1 and 6.2 take for granted. An arc is represented by a
chord between two cusps, and two arcs cross if they have lifts whose ends alternate. So arcs are always in minimal
position, and no isotopy is ever needed. There are no algorithms here; those are in the folders `Tracing` and `Frames`.

In the order of reading:

* `Defs`, `Basic`: simple arcs, arc systems, and the set of all lifts of a system.
* `Crossings`: intersection numbers are finite and symmetric, and classes preserve them.
* `Systems`: an arc system has no more arcs than a triangulation.
* `Surgery`: two ways to add an arc to a system. One gives the unicorn arcs in the proof of Lemma 8.3.
* `Frames`: every arc system is part of a triangulation. Another triangulation of the same surface is called a *frame*
  throughout the project. One step uses `Curves/Axes`.
* `Coordinates`: a simple arc and a class are determined by their coordinates (Definition 6.2). This rests on the
  numbering of the crossings along an edge, in `Tracing/Positions`.
-/
