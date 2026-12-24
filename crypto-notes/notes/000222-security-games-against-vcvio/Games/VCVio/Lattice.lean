import Games.Layer.Lattice
import Games.VCVio.Dice
import VCVio.CryptoFoundations.HardnessAssumptions.NoisyLearning
import LatticeCrypto.HardnessAssumptions.ShortIntegerSolution
/-! The games of `Games/Layer/Lattice.lean` are VCVio's. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.VCVio
variable {A S T H O Z : Type}

/-- Noisy learning. -/
theorem lwe_eq [Add T] (P : NoisyLearning.Problem A S T) (B : NoisyLearning.Adversary P) :
    NoisyLearning.advantage P B = (adv (lweReal (lawOf P.sampleChallenge) (lawOf P.sampleSecret) (lawOf P.sampleError) P.noiseless fun x => lawOf (B x))
      (lweIdeal (lawOf P.sampleChallenge) (lawOf P.sampleUniform) fun x => lawOf (B x))).toReal := by
  have e : NoisyLearning.advantage P B = (NoisyLearning.game0 P B).boolDistAdvantage (NoisyLearning.game1 P B) := by
    rw [← ProbComp.boolBiasAdvantage_eq_boolDistAdvantage_uniformBool_branch, NoisyLearning.advantage]
    congr 1
    simp only [NoisyLearning.experiment, NoisyLearning.game0, NoisyLearning.game1]
    congr 1; funext b; cases b <;> simp
  refine e.trans ((adv_eq _ _ _ _ (pr_law _ _) (pr_law _ _)).symm.trans ?_)
  congr 2 <;> simp [NoisyLearning.game0, NoisyLearning.game1, NoisyLearning.distr, NoisyLearning.uniformDistr, lawOf, lweReal, lweIdeal]

/-- Short integer solutions. -/
theorem sis_eq (P : SIS.Problem A S) (B : SIS.Adversary P) :
    SIS.advantage P B = sis (lawOf P.sampleChallenge) P.isValid (fun a => lawOf (B a)) true := by
  rw [SIS.advantage, evalDist_apply_singleton, pr_law]
  congr 1; simp [SIS.experiment, lawOf, sis, PMF.monad_map_eq_map]

/-- SelfTargetMSIS. -/
theorem selfTarget_eq [DecidableEq H] [Fintype O] [Nonempty O] [SampleableType O] (P : SelfTargetMSIS.Problem A Z T H O)
    (B : SelfTargetMSIS.Adversary P) : SelfTargetMSIS.advantage B =
      selfTarget (lawOf P.sampleParams) (PMF.uniformOfFintype O) P.isValid (fun a => dice (toDice (R := fun _ => O) (B.run a))) true := by
  rw [SelfTargetMSIS.advantage, evalDist_apply_singleton, pr_law, SelfTargetMSIS.experiment, lawOf, liftM_bind, selfTarget]
  refine congrArg (· true) (congrArg (PMF.bind _) (funext fun a => ?_))
  rw [liftM_bind, dice_toDice, comp_fair]
  refine (congrArg (PMF.bind · _) (ro_agrees (R := fun _ => O) (B.run a) [])).trans ((PMF.bind_map ..).trans ?_)
  refine congrArg (PMF.bind _) (funext fun o => ?_)
  dsimp only [Function.comp]
  cases o.2.get o.1.1 <;> simp

end Games.VCVio
