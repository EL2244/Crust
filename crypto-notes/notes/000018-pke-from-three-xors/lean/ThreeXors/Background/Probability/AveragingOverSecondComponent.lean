import ThreeXors.Background.Library
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! A probability over a uniform pair can be computed by fixing the second component first. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace KeySearch
open Pke Finset Classical

/-- A probability over a uniform pair is the average, over the second component, of the probability over the first. -/
theorem pr_pair_eq_ex_snd {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (E : X × Y → Prop) :
    (unif (X × Y)).pr E = (unif Y).ex fun y => (unif X).pr fun x => E (x, y) := by
  rw [← pr_unif_prod (fun p : Y × X => E (p.2, p.1))]
  exact (congrArg (·.pr E) (law_bijective (Equiv.prodComm Y X).bijective)).symm

end KeySearch
