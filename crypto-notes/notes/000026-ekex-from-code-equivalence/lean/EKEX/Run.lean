import EKEX.Run.OneRun
import EKEX.Run.PlanCircuits
import EKEX.Run.Numbers

/-! # From the protocol to the four things that a mask hides

This folder is the part of the proof that looks inside the protocol. It has two results.

**A batch is made of runs that can be studied alone** (`Valid.model`). Each move is rewritten by what it does to the code and, separately,
to the opening (`Moves`, `Answer`, `Ending`). Whether a run is kept is then settled by a plan that is drawn in advance (`Plans`, `Verdicts`).
Only Alice's polynomials tie the runs together, and they have room for a few more prescribed values (`Interpolation`, `Assembly`).

**One run hides its bit** (`Valid.one_run`), given the four facts of `EKEX.Hiding`.

1. The numbers in the boxes do not depend on the story (`Values`, `Stories`).
2. Every code of a run is uniform, and a move can be run backwards (`Lengthening`, `Chart`, `Wide`). So an observer who is given the code
   before and after a mask can write down the rest of the round herself (`Shown`).
3. Hence the rounds show nothing but the numbers (`RoundHybrids`), and neither does the final phase (`FinalHybrids`).

The files whose names end in Circuits or Simulations count the gates that this takes. -/
