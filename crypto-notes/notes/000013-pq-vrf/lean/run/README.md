# Runs of the models

Each script NAME.sh runs definitions of `Vrf` on test vectors. Its head tells what it plays. `../check.sh --vectors` runs them all. The note's programs supply all the values.

Compiled code calls faster forms of SHAKE and SHA-256, each proved equal to its definition ([Words](../Vrf/Lattice/Exec/Proof/Words.lean), and the modules `Fast` of note 000014).
