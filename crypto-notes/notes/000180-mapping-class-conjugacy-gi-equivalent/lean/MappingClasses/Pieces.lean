import MappingClasses.Pieces.Canonical
import MappingClasses.Pieces.Iterate

/-!
# The pieces of a class

We cut a punctured surface along a curve system, restrict classes to the pieces, and prove what the paper quotes about
the canonical reduction system (Fact 6.3(b) and (c)). The algorithms for all this are in `Cutting`.

On the circle at infinity, cutting is collapsing. The lifts of the curves divide the universal cover into regions. If
everything beyond each boundary line of a region is collapsed to a point, what remains is the circle of cusps of a
piece. So a piece is a map `c` from cusps to cusps, and `g` is a restriction of `φ` if `c ∘ φ = g ∘ c`.

* `Defs` has the definitions, and is the place to start.
* `Collapse`, `Region` and `Basic`: a lift that takes one region to another restricts to a class between the pieces.
* `Tight`: in the natural triangulation of a piece, restriction does not increase the norm.
* `Existence`: every region covers a piece. `Cut` lists all the pieces, and `Restrict` restricts a class to them.
* `Curves` and `ReturnMaps`: the curves of a piece, and the maps by which powers of a class act on it.
* `Untwisted` and `Canonical` prove Fact 6.3. Cut along as many curves of finite orbit as possible. If one of them is
  not canonical, then a power of the class is the identity on both its sides and does not twist, so it can be erased.
* `Dissection` and `Iterate` can be read on their own. They define the finite record of pieces, ends and screw numbers
  that Lemma 7.7 compares, and through which the rest of the proof sees a class.
-/
