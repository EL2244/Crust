import MappingClasses.Closed.Realization.Main

/-!
# Nielsen realization for a periodic class of a closed surface

The paper cites this theorem (Fact 6.4 and Section 7.1), so nothing in this folder has a counterpart there. The result
is `ClosedPeriodic.nonempty_cover` in `Main`: a periodic class is the deck transformation of a cyclic branched covering.
A reader who grants it can skip the folder.

We use the language of `Closed/Pushing/Defs`. A *lift* is a permutation of the circle `T.Circle` of the closed surface,
and a *wall* is an axis that covers a simple curve. The lifts of the powers of `f` form the group `T.extended f`, which
is the paper's `Ĝ`. The idea is to show that this group has the presentation of an orbifold group, by finding a place to
puncture or to cut, after which the realization on punctured surfaces applies (`Periodic/Realization`).

1. **Presentations** of orbifolds and of punctured surfaces: `Defs`, `Presentations`, `Folded`, `Standard`.
2. **Maps of orbifolds come from punctured surfaces:** the folder `Pictures`, and `Kneser`. The theorem of Dehn and
   Nielsen for closed surfaces follows (`Mirror`, `FillIn`).
3. **A presentation is enough.** The fundamental group of the surface defines a cover of the orbifold, and by that
   theorem the cover is the surface: `Model`, `RegularCovers`, `Covering`.
4. **If some lift is a rotation,** we divide by it and puncture the quotient at its cone points. The class descends to a
   periodic class there, by the theorem of Birman and Hilden: `Descent` and its folder.
5. **If none is,** a shortest lift has a simple axis (the folder `Systole`, and `SimpleAxis`). We cut along it, and glue
   the presentations of the pieces: `Amalgam` and its folder.
-/
