import OneWayActions.Sanity.Machines
import OneWayActions.Sanity.Circuits
import OneWayActions.Sanity.Actions
import OneWayActions.Sanity.Inverters
import OneWayActions.Sanity.Protocols
import OneWayActions.Sanity.SomeOracle
import OneWayActions.Sanity.BlackBoxes
import OneWayActions.Sanity.Reduction
import OneWayActions.Sanity.Structures

/-!
# Tests of the definitions

The main theorems do not use these files. They show that the definitions mean what they are meant to.

* `Sanity/Machines`: the machines are those of the shared library, and a language in our NP is in its NP relative to the same
  oracle. For an oracle that is itself easy, languages in our NP and SZK are in its NP and SZK.
* `Sanity/Circuits`: the paper's randomized circuits are covered, and circuits simulate machines, so a problem that a machine
  solves is not hard.
* `Sanity/Actions`: small actions that meet or fail each notion of hardness, and subgroups that are easy or not.
* `Sanity/Inverters`: an action that a machine inverts is not one-way, so no transporter algorithm covers the whole group.
* `Sanity/Protocols`: small protocols run as expected. For an oracle that is itself easy, the usual key agreement and
  encryption imply the weak forms that are ruled out.
* `Sanity/SomeOracle`: relative to some oracle there is key agreement, so not every oracle breaks every protocol.
* `Sanity/BlackBoxes`: a black-box construction can run its primitive, and a reduction can run the eavesdropper.
* `Sanity/Reduction`: the definition of a black-box construction can be met.
* `Sanity/Structures`: samplers, proof systems and Eve's plans exist.
-/
