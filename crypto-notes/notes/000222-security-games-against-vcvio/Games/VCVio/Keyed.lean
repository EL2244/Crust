import Games.Layer.Keyed
import Games.VCVio.Dice
import References.Prf
import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
import VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance
/-! The assumptions of `Games/Layer/Keyed.lean` are VCVio's experiments; VCVio has no game for a random permutation or an ideal cipher. -/
open OracleComp OracleSpec Sylvanite References.Oracle PRFScheme
namespace Games.VCVio
variable {K D A X W : Type}

/-- `prfReal` is VCVio's real experiment for a PRF. -/
theorem prfReal_eq (F : PRFScheme K D A) (B : PRFAdversary D A) :
    lawOf (F.prfRealExp B) = prfReal (lawOf F.keygen) F.eval (dice (toDice (R := fun _ => A) B)) := by
  rw [dice_toDice, comp_fair, prfRealExp, lawOf, liftM_bind]
  exact congrArg _ (funext fun k => References.Prf.real_eq F k B)

/-- `prfIdeal` is its ideal experiment. -/
theorem prfIdeal_eq [DecidableEq D] [Fintype A] [Nonempty A] [SampleableType A] (B : PRFAdversary D A) :
    lawOf (prfIdealExp B) = prfIdeal (dice (toDice (R := fun _ => A) B)) := by
  erw [dice_toDice, comp_fair, prfIdealExp, StateT.run'_eq, law_map, ro_agrees (R := fun _ => A) _ [], PMF.map_comp]; rfl

/-- `hardRelation` is VCVio's experiment for a hard relation. -/
theorem hardRelation_eq {r : X → W → Bool} (G : GenerableRelation X W r) (I : X → ProbComp W) :
    lawOf (hardRelationExp G I) = hardRelation (lawOf G.gen) r fun x => lawOf (I x) := by
  simp only [hardRelationExp, hardRelation, lawOf, liftM_bind, liftM_pure]; rfl

/-- `collision` is VCVio's experiment for collision resistance. -/
theorem collision_eq [DecidableEq X] [DecidableEq A] (f : X → A) (B : ProbComp (X × X)) :
    lawOf (CollisionResistance.crExp f B) = collision f (lawOf B) := by
  simp only [CollisionResistance.crExp, collision, lawOf, liftM_bind, liftM_pure]; rfl

/-- A program with dice and no oracle as a program of VCVio. -/
def ofCoins {α} : Faest.Prog Faest.Sig.empty α → ProbComp α
  | .pure a => pure a
  | .unif n k => OracleComp.queryBind (spec := unifSpec) n fun i => ofCoins (k i)
  | .query q _ => nomatch q

theorem law_ofCoins {α} (p : Faest.Prog Faest.Sig.empty α) : lawOf (ofCoins p) = (dice p).eval fun e => nomatch e := by
  induction p with
  | pure a => simp [ofCoins, dice, Comp.eval]
  | query q => exact nomatch q
  | unif n k ih =>
    refine (liftM_bind (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) fun i => ofCoins (k i)).trans (congrArg₂ PMF.bind ?_ (funext ih))
    ext u; rw [← pr_law]; simp

theorem comp_ofDice {Q α} {R : Q → Type} (p : Dice Q R α) : comp fair (ofDice p) = dice p := by rw [← dice_toDice, toDice_ofDice]

end Games.VCVio
