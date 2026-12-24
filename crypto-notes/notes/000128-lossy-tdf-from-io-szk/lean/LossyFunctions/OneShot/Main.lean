import LossyFunctions.OneShot.LongMessages
import LossyFunctions.OneShot.Necessity
import LossyFunctions.OneShot.OneBit
import LossyFunctions.OneShot.OneWay.Generator
import LossyFunctions.Permutable.Quantum

/-!
# One-shot signatures

The scheme is a variant of Shmueli and Zhandry's. Its reference string is in `Programs` and `Scheme`, its quantum
circuits are in `Signing`, and the reason why no key signs twice is in `Security`.
-/

noncomputable section
namespace LossyFunctions

theorem one_shot_signatures : OneShotSignatures := by
  rintro M ⟨⟨O, hO⟩, oneWay⟩ hard l hl
  have generator : M.GeneratorExists := oneWay.generatorExists
  obtain ⟨P, hP⟩ := generator.permutableFamily
  obtain ⟨E, oneBit⟩ := OneShot.exists_one_bit hO hP generator hard
  exact ⟨_, oneBit.bitwise hl⟩

theorem any_lossy_function_suffices : AnyLossyFunctionSuffices := fun M assumption lossy =>
  one_shot_signatures M assumption lossy.szkHard

end LossyFunctions
