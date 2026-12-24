import MappingClasses.Examples.Tubes
import MappingClasses.Examples.TwoGluings

/-!
# The two pictures

The main theorems do not use this folder. It derives the paper's two examples from the general theory. Their statements
speak of pieces, so they use definitions from the proof (`ClosedCut`, `Dissection.ClosedDissects`) as well as those of
`Definitions`.

* `Tubes` (Section 2): twisting once about every tube of a surface made of tori encodes the graph of the tubes.
  `Multitwists` shows that the product of the twists determines its curves.
* `TwoGluings` (Example 3.1): two classes with the same labelled graph that are not conjugate. `Sphere` and `Stretch`
  describe their pieces, `FourTubes` their surface, and `RigidPieces` their canonical reduction system.
* `Ends` serves both. It recognizes a piece by its Euler characteristic and its ends.
-/
