import MappingClasses.Leaf.Landmarks

/-!
# Arcs from the attracting leaf

The paper takes its algorithms for punctured surfaces from Theorem 8.10 of note 000179 on braids. This folder and `Growth`
prove what is needed of it, with that note's outline but without laminations. Here we compute from a class a short list
of arcs, its *landmarks*, such that a conjugator between pseudo-Anosov classes takes some landmark to a landmark, up to
a power of the class. On the way we compute the angle by which a class turns about a puncture, for Lemma 7.5.

The arcs from one cusp form an ordered line. If a lift fixes the cusp and does not turn about it, then the iterates of
an arc run from a repelling leaf to an attracting leaf, and sweep out an interval, its *basin*. The closest returns of
the attracting leaf to the repelling one (see `Returns`) are simple arcs that do not depend on any coordinates. The main
point is that quadratically many iterations reveal one of them, because a surface holds only a few disjoint arcs.

* `Basins` explains the language.
* `Wide` and `Axis` prove the main point, with a counting argument from `Stretches`.
* `NextBasin`: from an arc in one basin we get an arc in the next.
* `Steady` and `Turning`: a small power of any class does not turn, so the angle is rational and can be computed.
* `Walk` and `Survey`: by going once around the puncture we find an arc in every basin, or a fixed arc.
* `Marks` selects polynomially many of the returns, and `Reducing` shows that they cross no curve with a finite orbit.
* `Landmarks` puts the list together, and proves the two theorems that `Growth` uses.
-/
