import Vrf.Vole.Padded.Main
import Vrf.Vole.Padded.Statement.Counts
namespace Vrf.Vole
open Classical Common Nizk Prog
theorem leakingFits : LeakingFits := fun _ _ _ _ _ _ _ _ _ _ _ U _ => ⟨fun _ _ => leaking_fits U, fun o _ h => by
  refine calls_via_one (fun c => ?_) h
  cases c <;> dsimp only <;> (try split_ifs) <;> simp [Law.Calls, call, sample, Bind.bind, Prog.bind, Pure.pure]⟩
end Vrf.Vole
