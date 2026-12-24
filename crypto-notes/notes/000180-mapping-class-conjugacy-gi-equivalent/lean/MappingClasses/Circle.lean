import MappingClasses.Circle.Rotation
import MappingClasses.Circle.Translation

/-!
# Points on a circle

The paper argues with curves that are drawn on a surface. We argue on the circle at infinity, where nearly every such
picture becomes a statement about the cyclic order of a few points. This folder has what is true of any circle, before a
surface appears. A *circle* is a linearly ordered set that is closed up; it need not be complete, and ours are
countable.

In the order of reading:

* `Defs`: maps that keep the cyclic order, translation numbers and rotations.
* `Tactic`: `by_picture`, which proves a statement about a few points by trying all their positions. It is used
  throughout the project. Its opening comment is all that one needs to read.
* `Order`: chords, their left sides, and what it means that one chord lies *beyond* another.
* `Translation`: the rules for the translation numbers of Section 6.3, with which we measure turning.
* `Rotation`: maps of finite order, which stand for the centres of rotation of periodic classes.
-/
