import MappingClasses.Arcs
import MappingClasses.Circle
import MappingClasses.Closed.Periodic
import MappingClasses.Closed.Pieces
import MappingClasses.Closed.Pushing
import MappingClasses.Closed.Realization
import MappingClasses.Closed.Singular
import MappingClasses.Closed.Words
import MappingClasses.Compute
import MappingClasses.Cover
import MappingClasses.Curves
import MappingClasses.Cutting
import MappingClasses.Examples
import MappingClasses.Frames
import MappingClasses.Gluing
import MappingClasses.Graphs
import MappingClasses.Groups
import MappingClasses.Growth
import MappingClasses.Hardness
import MappingClasses.Leaf
import MappingClasses.Main
import MappingClasses.Periodic
import MappingClasses.Pieces
import MappingClasses.Returns
import MappingClasses.Sanity
import MappingClasses.Tracing
import MappingClasses.Trees
import MappingClasses.Words

/-!
# A map of the proof

`Main` and `Comparison` put the theorems together. Each folder below has a guide of its own, in the file of the same
name.

**The paper's argument.**
* `Pieces`, `Cutting`: a class falls into periodic and pseudo-Anosov pieces, which can be found, with the screw numbers.
* `Periodic`: a periodic piece allows every permutation of its ends that it could (Lemmas 7.3 and 7.4).
* `Gluing`: two classes are conjugate exactly if the ends of their pieces can be matched (Lemma 7.7).
* `Graphs`: matching the ends is a question about two graphs, because cyclic groups are 2-closed (Section 7.4).
* `Trees`: in bounded genus the graph is nearly a tree (Proposition 7.8).
* `Hardness`: a graph is encoded by twists.

**Closed surfaces (Section 8).**
* `Closed/Pushing`, `Closed/Words`: moving the puncture, in theory and in polynomial time.
* `Closed/Singular`: putting it on an invariant curve or at a singular point.
* `Closed/Pieces`: from an invariant curve to the pieces.
* `Closed/Periodic`, `Closed/Realization`: centres of rotation, and Nielsen's realization theorem.

**What the paper takes from note 000179 on braids (Section 6.4).**
* `Returns`, `Leaf`, `Growth`: reducing curves, and conjugators between pseudo-Anosov classes, on punctured surfaces.
* `Words`, `Compute`, `Tracing`, `Frames`: computing with exponentially long curves.

**What it takes for granted.**
* `Circle`, `Cover`, `Groups`, `Arcs`, `Curves`: the topology of surfaces, told through the cyclic order of the cusps.

`Sanity` tests the definitions, and `Examples` proves the paper's two examples.
-/
