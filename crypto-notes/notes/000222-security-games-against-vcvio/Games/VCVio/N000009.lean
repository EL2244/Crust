import Games.N000009.Full
import Games.VCVio.Dice
/-! Note 000009 in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle OneRound Classical
namespace Games.VCVio.N000009
variable {X α : Type} {Y : X → Type}

def ofAlg : Alg Y α → OracleComp (hs Y) α
  | .ret a => pure a
  | .ask x k => OracleComp.queryBind (spec := hs Y) x fun y => ofAlg (k y)

/-- Algorithms are VCVio's programs over the oracle alone. -/
theorem ofAlg_bijective : Function.Bijective (ofAlg : Alg Y α → _) :=
  Function.bijective_iff_has_inverse.2 ⟨OracleComp.construct (C := fun _ => Alg Y α) .ret fun x _ k => .ask x k,
    fun A => by
      induction A with
      | ret a => rfl
      | ask x k ih => exact congrArg (Alg.ask x) (funext ih),
    fun oa => by
      induction oa using OracleComp.recOn with
      | pure a => rfl
      | queryBind x k ih => exact congrArg (OracleComp.queryBind x) (funext ih)⟩

/-- `run` is VCVio's evaluation against a function. -/
theorem run_eq (O : ∀ x, Y x) (A : Alg Y α) : A.run O = evalWithAnswerFn (spec := hs Y) O (ofAlg A) := by
  induction A with
  | ret a => rfl
  | ask x k ih => exact ih _

/-- `Queries` is VCVio's bound on all queries. -/
theorem queries_iff (A : Alg Y α) (n : ℕ) : A.Queries n ↔ (ofAlg A).IsTotalQueryBound n := by
  induction A generalizing n with
  | ret a => exact .rfl
  | ask x k ih =>
    refine .trans ?_ (isTotalQueryBound_query_bind_iff (spec := hs Y) (t := x) (mx := fun y => ofAlg (k y)) (n := n)).symm
    cases n <;> simp [Alg.Queries, ih]

/-- The chance over the note's uniform oracle is the chance under VCVio's random oracle. -/
theorem oracle_eq [DecidableEq X] [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [∀ t : (hs Y).Domain, SampleableType ((hs Y).Range t)]
    (A : Alg Y Bool) : OneRound.Pr (fun O : Oracle Y => A.run O = true) =
      ((stateful (hs Y).randomOracle ∅).evalDist (ofDice (N000009.up A)) {true}).toReal := by
  rw [Games.N000009.oracle_eq, runs_rom, ← dice_toDice, toDice_ofDice]

end Games.VCVio.N000009
