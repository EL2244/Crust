import ConstantNoise.Definitions.Machine

/-! # Oracles with a state -/

noncomputable section
namespace ConstantNoise

/-- Run a strategy against an oracle that has a state, and return the final state. -/
def Strategy.runWith {Q σ : Type} (handle : σ → Q → Law (σ × Tape)) : Strategy Q → σ → Law σ
  | .output _, s => .pure s
  | .draw l next, s => (unif (Str l)).bind fun x => (next x).runWith handle s
  | .ask q next, s => (handle s q).bind fun r => (next r.2).runWith handle r.1

end ConstantNoise
