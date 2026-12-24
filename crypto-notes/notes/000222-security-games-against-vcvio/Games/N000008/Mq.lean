import Selection.Spec.Mqom.Uniform
import Games.N000008.Cipher
import Games.N000008.Selection
/-! Note 000008: the assumption on systems of quadratic equations. -/
open Sylvanite Faest Selection Selection.Mqom Games.N000006
namespace Games.N000008
variable {P : Mqom.Params}

/-- `advMqUniform` is the standard game for the relation between a uniform system with a value and its solutions. -/
theorem advMqUniform_eq (H : Mqom.Hashes P) (B : System P → Point P → Prog (HashSig P) (Option (Point P))) :
    (advMqUniform H B : ℝ) = (hardRelation (X := System P × Point P)
      ((law point).bind fun x => (law system).map fun s => ((s, s.eval x), some x)) (fun y x' => x'.map y.1.eval == some y.2)
      (fun y => (dice (B y.1 y.2)).eval fun q : (HashSig P).Q => H q.1 q.2) true).toReal := by
  rw [advMqUniform, prob_eq]
  simp only [hardRelation, bind, pure, law_bind, withFns, law_fixed, law_pure, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rfl

end Games.N000008
