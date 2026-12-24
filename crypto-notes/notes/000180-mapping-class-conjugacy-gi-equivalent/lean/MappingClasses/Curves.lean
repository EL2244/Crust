import MappingClasses.Curves.Length
import MappingClasses.Curves.Punctured

/-!
# Curves on a punctured surface

This folder proves the textbook facts about curves that Sections 6.1 and 6.2 take for granted. A lift of a closed
geodesic is represented by the deck transformation `γ` that translates along it, and is called its *axis*. The ends of
an axis are not cusps, so we work with the set `leftOf γ` of the cusps on its left. Disjoint curves then become nested
sets. Questions of finiteness are reduced to arcs, since the chords between `…, γ⁻¹ x, x, γ x, …` follow the axis.

In the order of reading:

* `Defs`: finite orbits, pseudo-Anosov classes and the canonical reduction system, on a punctured surface.
* `Ladder`, `Axes`: the two sides of an axis are intervals, and are shifted along themselves.
* `Stabilizer`: the lifts of a curve are locally finite, and each has a cyclic stabilizer.
* `Systems`, `Finite`: curve systems. They have at most as many curves as a triangulation has edges.
* `Regions`: the lifts of the pieces of a system are the vertices of a tree.
* `PushOff`, `Beside`: the curves `Γ(a)` beside an arc `a`. Every curve arises in this way.
* `Orbits`: a class is periodic if all curves have finite orbits, and a pseudo-Anosov class fixes no simple arc.
* `Punctured`: the notions of `Defs` agree with those of `Definitions`.
* `Length`: bounds for the normal coordinates of a curve and of its images.
-/
