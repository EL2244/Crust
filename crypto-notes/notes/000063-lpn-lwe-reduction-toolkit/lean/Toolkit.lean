import Toolkit.Reductions
import Toolkit.StandardForms
import Toolkit.HintsAndSecrets
import Toolkit.ErrorDistributions
import Toolkit.HiddenStructure
import Toolkit.VisibleStructure
import Toolkit.CompressionLimits
import Toolkit.Example
import Toolkit.ModelTests
import Toolkit.Sanity
/-!
# A Toolkit of Reductions from LPN and LWE

A uniform matrix is a one-time pad. A reduction can rewrite its equations to suit itself, and as long as the effect on the
matrix is to add something independent of it, the solver sees nothing unusual. In the proofs this step is
`ex_unif_add_left`, or `ex_unif_onto` for a surjective linear map (`Background/Probability/Uniform.lean`).

The imports above are the sections of the paper, in order. They are followed by the example of its introduction, and by
tests of the model of programs and of the other definitions.
-/
